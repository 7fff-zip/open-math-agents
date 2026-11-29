import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT61103F.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,61,103,137,257,547}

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
  no127 : 127∉P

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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠73 ∧ q≠127)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n127 : p≠127 := fun eq => C.no127 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n73,n127]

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

def initial : State := ⟨3,[37,61,103],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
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

end OMA.SuppliersT61103F.Search

namespace OMA.SuppliersT61103F.Search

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

end OMA.SuppliersT61103F.Search


namespace OMA.SuppliersT61103F.Search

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

end OMA.SuppliersT61103F.Search


namespace OMA.SuppliersT61103F.Search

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

end OMA.SuppliersT61103F.Search

namespace OMA.SuppliersT61103F.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23] else [317,281,1175857]) else (if r < 3 then [31,1453,17] else (if r < 4 then [827,19,29,89,331] else [991,53,131]))) else (if r < 7 then (if r < 6 then [229,31,17] else [103,37]) else (if r < 8 then [17,31] else (if r < 9 then [19,151] else [59,23])))) else (if r < 15 then (if r < 12 then (if r < 11 then [31,23,19,37] else [23,53281,2087]) else (if r < 13 then [606041] else (if r < 14 then [41,27583,401,83] else [19,2423]))) else (if r < 17 then (if r < 16 then [41,53,103] else [17,3089,139,10267,211,19]) else (if r < 18 then [37,353,59,29,43] else (if r < 19 then [31,2659,2143] else [79,373])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [17,59] else [83]) else (if r < 23 then [223,61,2719,80849,2837,281,137,97,4127] else (if r < 24 then [47] else [113,23,1487]))) else (if r < 27 then (if r < 26 then [70901,127] else [17,41]) else (if r < 28 then [31,61,2539,4432591] else (if r < 29 then [37] else [43,37])))) else (if r < 35 then (if r < 32 then (if r < 31 then [41,53,103,29] else [157]) else (if r < 33 then [3833,137,7591] else (if r < 34 then [23,83,17] else [107,743]))) else (if r < 37 then (if r < 36 then [139] else [1123,1231,2297,1960901,277919]) else (if r < 38 then [31,67,911,110269] else (if r < 39 then [] else [])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [41,43,109] else [79,49697]) else (if r < 43 then [19] else (if r < 44 then [1699] else [107,149,47]))) else (if r < 47 then (if r < 46 then [29,17] else [19,13367]) else (if r < 48 then [23,17,53] else (if r < 49 then [137,23,853,47,31,17,43] else [229,1483,17,307])))) else (if r < 55 then (if r < 52 then (if r < 51 then [19,59,79,181] else []) else (if r < 53 then [23] else (if r < 54 then [71,7193] else [227,83,859,1531,47,19267,1567,1483]))) else (if r < 57 then (if r < 56 then [17,223] else [101,337,53,73,61,47]) else (if r < 58 then [163,241,31] else (if r < 59 then [47,19,491,41,61] else [53,373,67])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [59,67801,19] else [223,67]) else (if r < 63 then [149,16067] else (if r < 64 then [163,367] else [383]))) else (if r < 67 then (if r < 66 then [1019] else [197]) else (if r < 68 then [73,15149,19,74381,8713] else (if r < 69 then [23,1423,97,17] else [17,28409])))) else (if r < 75 then (if r < 72 then (if r < 71 then [67,1447] else [157]) else (if r < 73 then [29,245899,1063] else (if r < 74 then [467] else [107,73,163,17]))) else (if r < 77 then (if r < 76 then [41] else [79,53,28627]) else (if r < 78 then [29,19] else (if r < 79 then [41,173,179] else [17,23])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [53,47] else [29,31,43,14303,4133]) else (if r < 83 then [373,17,1873,4421] else (if r < 84 then [131] else [61,79,37,43]))) else (if r < 87 then (if r < 86 then [67,2539,367,53] else [719,1049,97,193,23,137]) else (if r < 88 then [223,229] else (if r < 89 then [29,61,79,389,41] else [181,691,9403])))) else (if r < 95 then (if r < 92 then (if r < 91 then [29,73] else [53,269,37,19,173,89]) else (if r < 93 then [23,857,9227,67931,283] else (if r < 94 then [19,43,29] else [3617]))) else (if r < 97 then (if r < 96 then [151,41,23] else [971,227,101]) else (if r < 98 then [17] else (if r < 99 then [157,29] else [19,1301,25097,2237])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [263,17,52069,19] else [17,761,29]) else (if r < 103 then [17,761,71,59,37,47] else (if r < 104 then [] else [19,113,2477,131,23]))) else (if r < 107 then (if r < 106 then [193,593,3499,29,19] else [83,59]) else (if r < 108 then [233,107,19] else (if r < 109 then [199,79,31] else [79,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [19,41,23,929,71] else [757,57557,1394633,211]) else (if r < 113 then [41,17,15241,257] else (if r < 114 then [1847,19,23,73,131,173] else []))) else (if r < 117 then (if r < 116 then [61,17,457] else [41,23]) else (if r < 118 then [31,55163,7817] else (if r < 119 then [19,61,41,89,31] else [103,41])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [4099,19,211] else [2221,127]) else (if r < 123 then [41,1427] else (if r < 124 then [29,37,18911,31] else [17]))) else (if r < 127 then (if r < 126 then [17,79,37,73] else [59,53,79,61,168043]) else (if r < 128 then [71,9013,17] else (if r < 129 then [79,19,191,37273,271] else [26111,3527,336653])))) else (if r < 135 then (if r < 132 then (if r < 131 then [49207,17,79] else [19]) else (if r < 133 then [23,17,43,59] else (if r < 134 then [421,1009,31,23] else [181,3371,523,2371,257]))) else (if r < 137 then (if r < 136 then [17,163,308813,251] else [1033,1289]) else (if r < 138 then [19,89,107] else (if r < 139 then [3257,97,431] else [41,2531,31])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [43,2213,47,457,31] else [263,19]) else (if r < 143 then [61] else (if r < 144 then [47] else [43,19,367,89,29,569,1742249]))) else (if r < 147 then (if r < 146 then [3719,29] else [89,449,43]) else (if r < 148 then [37,19,173,181] else (if r < 149 then [1873,19,17,751] else [239,29,43])))) else (if r < 155 then (if r < 152 then (if r < 151 then [349,29,197,151] else [619,31,29]) else (if r < 153 then [71,19,97,101] else (if r < 154 then [541,23] else [929,23,47]))) else (if r < 157 then (if r < 156 then [211,827] else [17]) else (if r < 158 then [109,22643,19] else (if r < 159 then [2113,283,23,31,157,41] else [])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,43,29,31] else [41,21323,15683,223]) else (if r < 163 then [233] else (if r < 164 then [7247,1667,127] else [1201,3079]))) else (if r < 167 then (if r < 166 then [71] else [71,67,23]) else (if r < 168 then [1873,8941,23] else (if r < 169 then [2633,193,1511,938279] else [31,43,119653])))) else (if r < 175 then (if r < 172 then (if r < 171 then [59,242161,103] else [157]) else (if r < 173 then [37,257707] else (if r < 174 then [26731,53,1487,17] else [31]))) else (if r < 177 then (if r < 176 then [659,757487] else [59,137,23]) else (if r < 178 then [] else (if r < 179 then [89] else [19,41,17,1187])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [3929,113,137] else [4391,617]) else (if r < 183 then [19] else (if r < 184 then [] else [23,37,14891,19]))) else (if r < 187 then (if r < 186 then [17,181,23] else [31,167,5051,619,23]) else (if r < 188 then [659,401,29,89,557,431] else (if r < 189 then [17,23197] else [317,347,23])))) else (if r < 195 then (if r < 192 then (if r < 191 then [19] else [31,19]) else (if r < 193 then [23,31,37,149,93893] else (if r < 194 then [397,197] else [3433,42017,2333,4996553]))) else (if r < 197 then (if r < 196 then [73,1931,19] else [233,43,1201]) else (if r < 198 then [79,761,1153] else (if r < 199 then [31,3109] else [137,109])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [19,6563,41,137] else [4993]) else (if r < 203 then [19] else (if r < 204 then [23,37,19,3691] else [463,79,19]))) else (if r < 207 then (if r < 206 then [191,17] else [17,37]) else (if r < 208 then [29] else (if r < 209 then [209717] else [17,349,103,41])))) else (if r < 215 then (if r < 212 then (if r < 211 then [29,14771,73,2157709] else [17123]) else (if r < 213 then [] else (if r < 214 then [2243,23,13567,61] else [293,47]))) else (if r < 217 then (if r < 216 then [191,23] else [139,367,43]) else (if r < 218 then [131,41,307,5843] else (if r < 219 then [17,157] else [19,31,83,41,16451])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [269,1471,5197,19] else [1429,17,67]) else (if r < 223 then [17,47,59] else (if r < 224 then [151,1063,17,47] else [97,19]))) else (if r < 227 then (if r < 226 then [643,641,431,709] else [821]) else (if r < 228 then [71,265819] else (if r < 229 then [97,7547,122693,677] else [29,41,67,409])))) else (if r < 235 then (if r < 232 then (if r < 231 then [89,137,421] else [17,103,10289]) else (if r < 233 then [61] else (if r < 234 then [107,5821,29,261823] else [97,23,307,47,19,17]))) else (if r < 237 then (if r < 236 then [29,31] else [23,290441,1103]) else (if r < 238 then [23] else (if r < 239 then [1783,19] else [73,17,29,151,17659,4027])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [89,53171,39359] else [127,29,373]) else (if r < 243 then [31,23] else (if r < 244 then [17,29] else [17,43]))) else (if r < 247 then (if r < 246 then [23,18719,29] else [17,1237,163]) else (if r < 248 then [31] else (if r < 249 then [47,9403,26387,19,48121,31] else [137,19,79])))) else (if r < 255 then (if r < 252 then (if r < 251 then [30431,1031] else [229,1823,367,823]) else (if r < 253 then [29,37] else (if r < 254 then [151,541,61] else [53]))) else (if r < 257 then (if r < 256 then [23,107] else [19,15131,281]) else (if r < 258 then [23,269,193] else (if r < 259 then [19,7069,109,54493] else [])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [10223,31,13553] else [47,29,53]) else (if r < 263 then [31,73,16561,149] else (if r < 264 then [2027,79,17] else [41,25703]))) else (if r < 267 then (if r < 266 then [853,19,175811] else [23]) else (if r < 268 then [17] else (if r < 269 then [41,19,37,47] else [19,1109])))) else (if r < 275 then (if r < 272 then (if r < 271 then [653,419,17,23] else [19,17,83,1091]) else (if r < 273 then [23] else (if r < 274 then [167,19,53,73] else [353]))) else (if r < 277 then (if r < 276 then [181,19,23,12161] else [631,1487]) else (if r < 278 then [157,17,101,31643,41,127] else (if r < 279 then [19,17,71,59] else [17,29,7229,2617,4133,1249])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [19,283,31,347] else [19,101,113,13477]) else (if r < 283 then [103,1571] else (if r < 284 then [47,59,8167,17] else [47]))) else (if r < 287 then (if r < 286 then [19] else [151,23]) else (if r < 288 then [47,23,29,43,151] else (if r < 289 then [47,1321] else [157,2267,1373,8537,103,281])))) else (if r < 295 then (if r < 292 then (if r < 291 then [17,1319,23] else [503,29,13789,2309,971]) else (if r < 293 then [2531,19,43] else (if r < 294 then [1423,1627] else [4451,1223,31]))) else (if r < 297 then (if r < 296 then [43,421,379,37,53] else [29,349,71,53,47]) else (if r < 298 then [] else (if r < 299 then [53] else [71,43])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [43,19,47,2797,21407,67] else [103,31,17,29]) else (if r < 303 then [43] else (if r < 304 then [2687] else [17,607,10667,89]))) else (if r < 307 then (if r < 306 then [241,571,31] else [2551,4679,59,1061]) else (if r < 308 then [41,53,79] else (if r < 309 then [227,19,17] else [29,103,149,17])))) else (if r < 315 then (if r < 312 then (if r < 311 then [9199,67,31,1439,97] else [23]) else (if r < 313 then [113,131,101] else (if r < 314 then [59,2707,23,43] else [839,17,37]))) else (if r < 317 then (if r < 316 then [167,373,19,99233] else [31,127]) else (if r < 318 then [73,659] else (if r < 319 then [95723] else [29,1777])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [31,47,74887] else [2803,773]) else (if r < 323 then [23] else (if r < 324 then [89,61,47] else [31,144899,127]))) else (if r < 327 then (if r < 326 then [17,97] else [17,23,124471,127]) else (if r < 328 then [2953,17] else (if r < 329 then [2351,139,79] else [47,6761,79,1609])))) else (if r < 335 then (if r < 332 then (if r < 331 then [23,379,17,59,20897,43] else [103,37]) else (if r < 333 then [17,479,31] else (if r < 334 then [23,149,101,199,197,31] else [53]))) else (if r < 337 then (if r < 336 then [198571] else [17,787,19,33601,467]) else (if r < 338 then [37,19,123803] else (if r < 339 then [47,1667,179,113,4793] else [47,71,84067,19])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [53] else [557,7603]) else (if r < 343 then [46271,5209,97] else (if r < 344 then [59,5521,31] else [29,9007,17]))) else (if r < 347 then (if r < 346 then [151,127] else [29,3637,1523,31,151,23]) else (if r < 348 then [37,8219,41,129229,31] else (if r < 349 then [23,883,8803] else [179,83])))) else (if r < 355 then (if r < 352 then (if r < 351 then [127,37,181,277] else [563,113]) else (if r < 353 then [743,9241,227] else (if r < 354 then [167,23] else [71,19]))) else (if r < 357 then (if r < 356 then [] else [59,19,67,73061]) else (if r < 358 then [229,15641] else (if r < 359 then [61,317,25469] else [71,149,19])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [19,17] else [17,239,677]) else (if r < 363 then [43,71,79] else (if r < 364 then [547,2423,59,23,47293] else []))) else (if r < 367 then (if r < 366 then [13007,61,257] else [1459,4507,1501961]) else (if r < 368 then [17,809,8329] else (if r < 369 then [53,61967,719,29] else [839,19,1249,17,29])))) else (if r < 375 then (if r < 372 then (if r < 371 then [19,23,113,53,17,1021] else [23,19,9013]) else (if r < 373 then [353] else (if r < 374 then [17,6947,43] else [8389,71,7589]))) else (if r < 377 then (if r < 376 then [6113,19,53,887,521] else [29,37061]) else (if r < 378 then [267913,37,175129] else (if r < 379 then [47,17,1571] else [257,5059,94781])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [37,41,29,227] else [113,17]) else (if r < 383 then [23,2339] else (if r < 384 then [61,1171] else [167]))) else (if r < 387 then (if r < 386 then [431,31,19,233] else [9209]) else (if r < 388 then [71,3917,59,149,163,359] else (if r < 389 then [31,457] else [2683])))) else (if r < 395 then (if r < 392 then (if r < 391 then [239,23,107449] else [23,37,1381]) else (if r < 393 then [41,43,31,677] else (if r < 394 then [] else [23,163,17,73]))) else (if r < 397 then (if r < 396 then [19,149] else [19,97,13103]) else (if r < 398 then [6733] else (if r < 399 then [37,907] else [17,47,31,23,1153,653])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [131,29] else [53,17]) else (if r < 403 then [23,43,601,47,18013,4451] else (if r < 404 then [19,17,3863] else [3847,311,193,401,61]))) else (if r < 407 then (if r < 406 then [29,1201,11471,31,151,19,79] else [1279,317]) else (if r < 408 then [47,17,33773] else (if r < 409 then [] else [2083,733,1151])))) else (if r < 415 then (if r < 412 then (if r < 411 then [19,17,5233,16787] else [1663,5507,19,23,53]) else (if r < 413 then [811,41] else (if r < 414 then [43,71,17,127] else [59,61,33857,103]))) else (if r < 417 then (if r < 416 then [271,5521] else [1759,139,577]) else (if r < 418 then [31] else (if r < 419 then [29] else [23,29,17,41])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [43] else [3529,31,40699]) else (if r < 423 then [367,17,167,53] else (if r < 424 then [37,439,773,43] else [19,59]))) else (if r < 427 then (if r < 426 then [1483,3461,953] else [223,109,1777]) else (if r < 428 then [109,17,23,29] else (if r < 429 then [139,61] else [17,29,43,587,223])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,761,31,47,184553] else [19,53,109]) else (if r < 433 then [4241,19] else (if r < 434 then [19,139,3499,34123,133187,3137] else [43]))) else (if r < 437 then (if r < 436 then [2591,127] else [41,28477]) else (if r < 438 then [6581] else (if r < 439 then [83,19] else [2707])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [59,1607,317,41351] else [17,131,137,89]) else (if r < 443 then [101,61,3037] else (if r < 444 then [157] else [43,71,31,271,401,2333,127]))) else (if r < 447 then (if r < 446 then [151,233,29] else [19,10837,3833]) else (if r < 448 then [71,61,31] else (if r < 449 then [23,6661,863] else [691,601,17,71])))) else (if r < 455 then (if r < 452 then (if r < 451 then [67] else [17,7237]) else (if r < 453 then [2683,11971,19,587] else (if r < 454 then [17,5003,2389] else [73,31,173219]))) else (if r < 457 then (if r < 456 then [23,967,337,73,491,89,18583] else [17,43,479,491,593,21269,26627]) else (if r < 458 then [] else (if r < 459 then [467,103] else [193])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [107] else [67,251,79,41]) else (if r < 463 then [1129,179,2351] else (if r < 464 then [29,563] else [107,19,937,23]))) else (if r < 467 then (if r < 466 then [41,4289,19,8039] else [23,757,41,15583,17]) else (if r < 468 then [1447,1319,31] else (if r < 469 then [3259,5563,311] else [179,7681,29])))) else (if r < 475 then (if r < 472 then (if r < 471 then [197] else [23]) else (if r < 473 then [31,17,1217,37] else (if r < 474 then [79,8017,17,127] else [19]))) else (if r < 477 then (if r < 476 then [29,19] else [41,67,2731]) else (if r < 478 then [59,1097,17] else (if r < 479 then [19] else [67,5639,613,139,353])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [229] else [23,59]) else (if r < 483 then [17,22699,146647,19] else (if r < 484 then [113] else [19,23,37]))) else (if r < 487 then (if r < 486 then [61,15601,23,263] else [67,53,223]) else (if r < 488 then [97] else (if r < 489 then [353,911,19] else [877])))) else (if r < 495 then (if r < 492 then (if r < 491 then [37,761,31,47] else [103,337]) else (if r < 493 then [4289,17,157,19] else (if r < 494 then [47,79] else [9463,503]))) else (if r < 497 then (if r < 496 then [821,5821,29,17] else [1553,83063,31,1109]) else (if r < 498 then [29,53,229,36947,23] else (if r < 499 then [521,347,37] else [37,971])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [19] else [373,1237,29]) else (if r < 503 then [41,15187,7351] else [1021,3499,41,31,4409,599])) else (if r < 506 then (if r < 505 then [881,17,2063,41,25147] else [47]) else (if r < 507 then [41,23,149,347] else (if r < 508 then [29,53,23,17,4019] else []))))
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
    (done : smartWalk witness pick (fun t => front.contains t) 26 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 26 s done C ha Q fit

private def state0 : State := follow initial [823,4937,8191,131071,262111,524287]
private def pick0 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=145 then (quote s 5055487 4 0 2 6 [(37,14),(61,55),(4937,7),(262111,11),(524287,26),(4194271,13)]) else 
  if tag=3226 then (quote s 0 2 0 2 0 [(37,6),(61,26),(262111,6),(524287,13)]) else 
  if tag=12246 then (quote s 7995391 2 0 2 0 [(37,8),(61,10),(262111,8),(524287,19),(4194271,10)]) else none
private def state1 : State := follow initial [823,4937,8191,131071,315967,499711]
private def state2 : State := follow initial [823,4937,8191,131071,315967,524287,1048447,2096893,10110943,67108351]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2834 then (quote s 1023408223 2 2147483646 16 33 [(37,33),(61,91),(524287,33),(10110943,143)]) else 
  if tag=421 then (quote s 2046820351 2 2147483646 2 6 [(37,6),(524287,6),(2096893,5),(10110943,6)]) else 
  if tag=3421 then (quote s 0 2 2147483646 256 845 [(37,790),(524287,734),(2096893,623),(10110943,790)]) else none
private def state3 : State := follow initial [823,4937,8191,131071,315967,524287,1048447,4194271,7995391]
private def state4 : State := follow initial [823,4937,8191,131071,315967,524287,1048447]
private def state5 : State := follow initial [823,4937,8191,131071,315967,524287]
private def pick5 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3269 then (quote s 6291437 4 0 256 708 [(37,708),(61,7723),(8191,708),(131071,921),(315967,6107)]) else none
private def state6 : State := follow initial [823,4937,8191,131071,499711,524287,1048447]
private def pick6 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1295 then (quote s 46763263 4 0 2 14 [(37,12),(4937,5),(499711,73),(1048573,8),(33554167,10)]) else none
private def state7 : State := follow initial [823,4937,8191,131071]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3261 then (quote s 1048573 2 0 2 7 [(61,6),(4937,9),(131071,10),(524287,7),(1048447,19)]) else 
  if tag=481 then (quote s 1048573 4 0 4 0 [(61,29),(4937,46),(131071,56),(524287,14),(1048447,111)]) else 
  if tag=2028 then (quote s 1806941 4 0 2 12 [(37,5),(61,14),(4937,21),(131071,25),(1048447,49),(1048573,9)]) else 
  if tag=3055 then (quote s 0 2 0 4 0 [(37,17),(4937,16),(499711,24),(1048447,10),(4194271,45)]) else 
  if tag=3448 then (quote s 0 2 2147483646 16 0 [(37,57),(786431,42),(5055487,47),(33554167,145),(63963007,76)]) else 
  if tag=3782 then (quote s 310377607 12 2147483646 2 0 [(37,55),(786431,25),(1048573,54),(5055487,22),(33554167,107),(63963007,56)]) else none
private def state8 : State := follow initial [823,4937,8191,262111]
private def state9 : State := follow initial [823,4937]
private def state10 : State := follow initial [823,6143,8191,19751,524287]
private def state11 : State := follow initial [823,6143,8191,24571,131071,196583]
private def state12 : State := follow initial [823,6143,8191,24571,131071,262111,786271,1685503]
private def state13 : State := follow initial [823,6143,8191,24571,131071,262111,786271]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1255 then (quote s 10113023 2 0 2 6 [(37,11),(61,13),(262111,11),(786271,6),(4194271,12)]) else none
private def state14 : State := follow initial [823,6143,8191,24571,131071,262111,974431,1948861,4194271]
private def pick14 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=221 then (quote s 47962591 2 0 2 10 [(24571,5),(262111,7),(1948861,23)]) else none
private def state15 : State := follow initial [823,6143,8191,24571,131071,262111,974431]
private def state16 : State := follow initial [823,6143,8191,24571,131071,374783,524287]
private def state17 : State := follow initial [823,6143,8191,24571,131071,374783,786271,1048447]
private def state18 : State := follow initial [823,6143,8191,24571,131071,374783]
private def pick18 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=507 then (quote s 1048447 12 0 2 0 [(131071,81),(374783,57),(974431,174)]) else none
private def state19 : State := follow initial [823,6143,8191,24571,131071,499711,524287,786271]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1135 then (quote s 16777183 2 0 2 10 [(37,6),(8191,6),(499711,10),(786271,9),(4194271,19)]) else 
  if tag=3410 then (quote s 51539607551 2 0 2 6 [(8191,5),(786271,21),(4194271,15),(124727263,8)]) else none
private def state20 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048447,1685503]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2114 then (quote s 16777183 4 0 2 0 [(37,18),(131071,36),(499711,37),(1048447,13),(1685503,10)]) else 
  if tag=2899 then (quote s 40452067 2 0 2 0 [(37,8),(131071,17),(499711,18),(1048447,8)]) else 
  if tag=1557 then (quote s 0 2 0 2 7 [(37,7),(131071,15),(499711,15),(1048447,7),(1685503,6),(16777183,5)]) else 
  if tag=1849 then (quote s 0 4 0 2 0 [(37,18),(131071,42),(499711,44),(1048447,18)]) else none
private def state21 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048447,2096893,3897727]
private def state22 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048447,2096893,4194271,16777183,33554167,63963007]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15055 then (quote s 15530444543 4 0 4 91 [(37,75),(823,31),(24571,13),(2096893,25),(16777183,52),(63963007,31)]) else 
  if tag=10338 then (quote s 56799150203 2 0 2 11 [(823,9),(24571,12),(2096893,9),(2147483647,6),(4733262517,16)]) else none
private def state23 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048447,2096893]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=230 then (quote s 0 2 0 4 17 [(37,11),(24571,13),(499711,66),(524287,10),(33554167,10)]) else none
private def state24 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048447]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3593 then (quote s 16777183 12 0 2 0 [(499711,106),(3897727,54),(4194271,201)]) else none
private def state25 : State := follow initial [823,6143,8191,24571,131071,499711,524287,1048573]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1032 then (quote s 0 2 0 2 0 [(37,5),(131071,18),(499711,19),(1685503,5)]) else 
  if tag=300 then (quote s 40452067 2 0 2 0 [(131071,17),(499711,18)]) else 
  if tag=3725 then (quote s 0 12 0 2 0 [(499711,106),(3897727,54),(4194271,201)]) else 
  if tag=1983 then (quote s 0 2 0 4 0 [(37,9),(8191,9),(131071,42),(499711,44)]) else none
private def state26 : State := follow initial [823,6143,8191,24571,131071,499711,524287]
private def pick26 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1432 then (quote s 3145721 4 0 2 23 [(37,22),(823,25),(24571,17),(131071,43),(524287,11)]) else 
  if tag=3595 then (quote s 16777183 4 0 2 0 [(131071,30),(499711,31),(1948861,32)]) else 
  if tag=2429 then (quote s 0 2 0 2 5 [(131071,13),(499711,13),(1948861,14),(16777183,5)]) else none
private def state27 : State := follow initial [823,6143,8191,24571,131071,499711,786271,1048447,1685503,2096893]
private def pick27 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2812 then (quote s 33554167 2 0 2 14 [(499711,16),(786271,12),(1685503,7)]) else 
  if tag=1246 then (quote s 0 12 0 2 115 [(37,36),(499711,115),(786271,80),(1685503,41),(33554167,14)]) else none
private def state28 : State := follow initial [823,6143,8191,24571,131071,499711,974431,1048447,1948861,2096893,3897721]
private def pick28 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3863 then (quote s 33554167 4 0 4 20 [(24571,20),(499711,91),(7795441,93)]) else 
  if tag=2556 then (quote s 15590881 4 0 2 0 [(131071,29),(499711,31),(7795441,32)]) else none
private def state29 : State := follow initial [823,6143,8191,24571,131071,499711]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=512 then (quote s 1048447 2 0 4 11 [(24571,11),(131071,23),(974431,50)]) else 
  if tag=2838 then (quote s 1685503 4 0 2 14 [(37,13),(823,15),(24571,9),(131071,26),(1048447,51)]) else 
  if tag=3247 then (quote s 4194271 4 0 4 71 [(24571,46),(131071,9),(499711,9),(1048447,34),(3897721,71)]) else 
  if tag=321 then (quote s 0 12 0 2 0 [(499711,32),(3897721,262),(4194271,61)]) else 
  if tag=2021 then (quote s 15590881 2 0 2 7 [(499711,9),(786271,7),(4194271,16),(7795441,9)]) else none
private def state30 : State := follow initial [823,6143,8191,24571,131071,524287,730823]
private def pick30 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3248 then (quote s 0 4 0 2 0 [(61,44),(524287,21),(730823,30),(4194271,11)]) else none
private def state31 : State := follow initial [823,6143,8191,24571,131071,524287,786271,786431,1048447]
private def state32 : State := follow initial [823,6143,8191,24571,131071,524287,786271,786431,1048573]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1267 then (quote s 310377607 4 2147483646 2 0 [(37,8),(61,30),(786271,19),(786431,9),(1048573,29),(33554167,28)]) else 
  if tag=3471 then (quote s 0 4 2147483646 2 0 [(61,19),(8191,5),(786271,24),(786431,6),(33554167,36)]) else 
  if tag=3601 then (quote s 0 12 2147483646 2 0 [(61,75),(8191,19),(786271,95),(786431,18),(1048573,72)]) else none
private def state33 : State := follow initial [823,6143,8191,24571,131071,524287,786271,786431]
private def state34 : State := follow initial [823,6143,8191,24571,131071,524287,786271,974431,1048447,4194271,7995391,15990781,16777183]
private def state35 : State := follow initial [823,6143,8191,24571,131071,524287,786271,974431,1048447]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8102 then (quote s 6290681 4 0 2 8 [(61,69),(131071,9),(524287,33),(786271,8)]) else none
private def state36 : State := follow initial [823,6143,8191,24571,131071,524287,786271,974431,1048573,1948861]
private def state37 : State := follow initial [823,6143,8191,24571,131071,524287,786271,974431,1948861,3897721,4194271,7795441]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2558 then (quote s 15590881 12 0 2 34 [(61,80),(524287,151),(786271,34),(4194271,76),(7795441,41)]) else none
private def state38 : State := follow initial [823,6143,8191,24571,131071,524287,786271,974431,1948861]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=725 then (quote s 7995391 2 0 2 5 [(61,10),(524287,19),(786271,5),(4194271,10)]) else 
  if tag=782 then (quote s 7995391 2 0 2 0 [(61,8),(524287,15),(7795441,16)]) else 
  if tag=2299 then (quote s 0 4 2147483646 4 0 [(786271,12),(3145721,95),(3897721,39),(7995391,75)]) else none
private def state39 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1048573,1685503,402650111]
private def state40 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1048573,1685503]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2289 then (quote s 0 2 0 2 18 [(37,10),(61,8),(131071,7),(1048447,9),(1048573,8),(1685503,12)]) else none
private def state41 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1048573,2096893]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2659 then (quote s 1496727403 4 2147483646 2 0 [(37,5),(61,24),(786271,30),(1048573,23)]) else none
private def state42 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1048573]
private def state43 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1685503,2096893,3145721,7995391,67108351,124727221]
private def state44 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1685503,2096893,4194271,7995391,16777183,33554167]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3182 then (quote s 150964031 4 2147483646 16 290 [(37,202),(786271,59),(7995391,366),(33554167,176)]) else 
  if tag=4070 then (quote s 0 4 2147483646 2 0 [(786271,12),(7995391,76),(33554167,18)]) else 
  if tag=3223 then (quote s 201325001 2 0 2 0 [(786271,5),(7995391,30),(33554167,7),(124727221,8)]) else none
private def state45 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1685503,2096893,4194271,7995391]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3351 then (quote s 80904143 4 0 2 38 [(37,27),(786271,15),(1685503,19),(7995391,22),(16777183,19)]) else none
private def state46 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447,1685503,2096893]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2687 then (quote s 201326143 2 0 2 0 [(37,7),(3145721,7),(7995391,26),(67108351,12)]) else 
  if tag=565 then (quote s 0 4 2147483646 2 0 [(786271,11),(7995391,65),(67108351,31)]) else none
private def state47 : State := follow initial [823,6143,8191,24571,131071,524287,786271,1048447]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=3282 then (quote s 3897727 4 0 2 21 [(37,5),(61,26),(823,11),(131071,50),(524287,13),(1048447,14)]) else 
  if tag=23511 then (quote s 4194271 4 0 2 33 [(61,42),(131071,5),(524287,20),(786271,5),(1048447,21),(1685503,17)]) else 
  if tag=29719 then (quote s 4194271 2 0 2 11 [(37,7),(61,19),(823,9),(524287,9),(2096893,6)]) else 
  if tag=28064 then (quote s 4194271 2 0 2 8 [(61,23),(524287,11),(2096893,8)]) else 
  if tag=1308 then (quote s 5846591 4 0 2 25 [(61,48),(823,14),(524287,23),(786271,6),(2096893,15),(4194271,12)]) else 
  if tag=9452 then (quote s 0 4 0 2 0 [(61,65),(524287,31),(4194271,16)]) else 
  if tag=16024 then (quote s 0 4 0 16 226 [(524287,258),(786271,58),(1685503,201),(4194271,129),(7995391,270)]) else none
private def state48 : State := follow initial [823,6143,8191,24571,131071,524287,786271]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=675 then (quote s 1685503 2 0 2 11 [(37,9),(61,8),(823,9),(131071,16),(524287,11)]) else 
  if tag=657 then (quote s 3897727 2 0 16 71 [(61,104),(823,41),(131071,197),(1048573,62)]) else none
private def state49 : State := follow initial [823,6143,8191,24571,131071,524287,786431,974431]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2435 then (quote s 4194271 12 0 2 0 [(61,153),(24571,13),(131071,19),(524287,73),(3897721,157)]) else 
  if tag=1621 then (quote s 15590881 4 0 2 0 [(61,27),(24571,9),(524287,51),(4194271,26),(7795441,14)]) else none
private def state50 : State := follow initial [823,6143,8191,24571,131071,524287,786431,1048447,1048573]
private def state51 : State := follow initial [823,6143,8191,24571,131071,524287,786431]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2076 then (quote s 0 4 0 2 0 [(61,63),(24571,6),(524287,30),(4194271,15)]) else 
  if tag=1852 then (quote s 0 2 0 2 0 [(7995391,29),(33554167,7),(124727221,8)]) else none
private def state52 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1048573,1948861,4194271,31981567,33554167]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3506 then (quote s 0 2 2147483646 16 54 [(24571,47),(1048573,113),(31981567,40)]) else none
private def state53 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1048573,1948861,6291437,7995391,62363551]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2883 then (quote s 0 2 0 2 0 [(24571,11),(1048447,16),(511705021,8),(31930137853,9)]) else none
private def state54 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1048573,1948861]
private def pick54 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2354 then (quote s 7995391 4 0 2 0 [(61,48),(24571,16),(131071,23),(1948861,25)]) else none
private def state55 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1048573,2096893]
private def state56 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1948861,2096893,3897721,4194271,7795441,7995391,33554167,62363527]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=80 then (quote s 1023410041 2 2147483646 2 5 [(24571,5),(33554167,23)]) else none
private def state57 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1948861,2096893,3897721,4194271,7795441]
private def state58 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1948861,2096893,3897721]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1596 then (quote s 12581357 4 0 2 0 [(61,22),(24571,8),(131071,11),(524287,41),(7795441,44)]) else 
  if tag=1482 then (quote s 0 2 0 2 7 [(61,18),(24571,6),(3897721,7),(4194271,18)]) else 
  if tag=123 then (quote s 0 4 2147483646 2 0 [(3897721,26),(7995391,50),(9435263,21)]) else 
  if tag=1408 then (quote s 0 4 2147483646 4 0 [(3897721,79),(33554167,37),(255852511,77)]) else none
private def state59 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1948861,2096893]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2654 then (quote s 4717631 4 0 2 25 [(61,45),(24571,14),(131071,6),(524287,22),(1948861,6),(2096893,15)]) else none
private def state60 : State := follow initial [823,6143,8191,24571,131071,524287,974431,1048447,1948861]
private def pick60 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=357 then (quote s 6290681 4 0 2 15 [(61,36),(24571,15),(131071,5),(524287,17),(3897721,36)]) else 
  if tag=3848 then (quote s 4717631 2 0 16 101 [(61,138),(24571,59),(524287,66),(1048447,75),(4194271,33)]) else 
  if tag=1429 then (quote s 4194271 4 0 2 0 [(61,46),(131071,6),(3897721,47)]) else 
  if tag=2534 then (quote s 0 4 0 2 0 [(61,40),(131071,5),(524287,19),(3897721,41)]) else 
  if tag=1319 then (quote s 0 4 0 2 0 [(61,37),(131071,5),(524287,18),(3897721,38)]) else 
  if tag=3702 then (quote s 7995391 4 0 2 23 [(61,14),(24571,24),(524287,27),(4194271,14),(7795441,29)]) else 
  if tag=2682 then (quote s 7995391 4 0 2 0 [(61,18),(524287,35),(4194271,18),(7795441,37)]) else 
  if tag=3428 then (quote s 7995391 2 0 4 0 [(61,16),(524287,31),(4194271,16),(7795441,33)]) else 
  if tag=2775 then (quote s 9435263 4 0 2 0 [(524287,33),(4194271,17),(7795441,35),(7995391,34)]) else none
private def state61 : State := follow initial [823,6143,8191,24571,131071,524287,974431]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3935 then (quote s 1048573 12 0 2 58 [(61,40),(24571,34),(131071,75),(524287,43),(974431,162)]) else 
  if tag=1363 then (quote s 3145721 2 0 4 20 [(61,21),(24571,15),(131071,39),(524287,10),(1048447,13)]) else 
  if tag=1920 then (quote s 1948861 2 0 2 10 [(61,11),(24571,8),(131071,20),(1048573,7)]) else 
  if tag=1638 then (quote s 4717631 12 0 2 88 [(61,106),(24571,45),(131071,13),(1048573,47),(3897721,108)]) else 
  if tag=3241 then (quote s 0 4 0 2 32 [(61,34),(24571,25),(524287,16),(2096893,11),(4194271,8)]) else 
  if tag=896 then (quote s 0 12 0 2 0 [(61,153),(24571,13),(3897721,157),(4194271,37)]) else none
private def state62 : State := follow initial [823,6143,8191,24571,131071,786271,786431,974431,1048447,1948861]
private def state63 : State := follow initial [823,6143,8191,24571,131071]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4050 then (quote s 786431 4 0 2 6 [(37,15),(61,7),(823,38),(8191,49),(24571,6),(131071,13)]) else 
  if tag=1349 then (quote s 1685503 4 0 2 19 [(37,19),(61,20),(823,22),(24571,14),(131071,37)]) else 
  if tag=3996 then (quote s 1048573 2 0 2 7 [(37,6),(61,6),(823,26),(24571,5),(131071,11),(524287,7)]) else 
  if tag=2620 then (quote s 974431 12 0 4 32 [(37,45),(61,55),(823,239),(8191,374),(131071,94)]) else 
  if tag=3926 then (quote s 974431 12 0 2 0 [(37,26),(61,25),(823,117),(8191,187),(131071,47)]) else 
  if tag=3505 then (quote s 2096893 2 0 2 11 [(37,8),(61,8),(823,8),(24571,6),(131071,14),(524287,8),(1048447,5)]) else 
  if tag=3562 then (quote s 0 12 0 2 48 [(37,43),(61,43),(823,202),(24571,25),(131071,82),(1048573,18)]) else 
  if tag=410 then (quote s 2096893 12 0 2 78 [(37,64),(61,65),(823,69),(24571,32),(131071,123),(1048447,15),(1048573,26)]) else 
  if tag=112 then (quote s 1048447 4 0 2 0 [(61,16),(131071,29),(974431,63)]) else 
  if tag=3256 then (quote s 2096893 2 0 2 14 [(61,9),(24571,7),(131071,18),(524287,10),(1048447,6)]) else 
  if tag=2236 then (quote s 0 4 0 2 27 [(37,17),(61,18),(823,19),(24571,13),(131071,33),(524287,18),(2096893,6)]) else 
  if tag=3459 then (quote s 0 4 0 2 34 [(37,11),(61,35),(24571,26),(262111,8),(1685503,13),(4194271,9)]) else 
  if tag=2296 then (quote s 4194271 2 0 16 140 [(61,126),(24571,73),(1048447,49),(1048573,65),(1685503,50)]) else 
  if tag=3759 then (quote s 4194271 2 0 2 15 [(61,15),(823,6),(24571,10),(1048573,8),(2096893,5)]) else 
  if tag=1074 then (quote s 2096893 2 0 256 679 [(61,1069),(131071,2037),(1048447,679),(1948861,2192)]) else 
  if tag=847 then (quote s 2096893 2 0 2 0 [(61,9),(131071,16),(1948861,18)]) else 
  if tag=3517 then (quote s 3145721 2 0 16 83 [(37,35),(61,94),(24571,76),(131071,175),(524287,44),(1685503,37)]) else 
  if tag=1404 then (quote s 6291437 4 0 2 31 [(37,9),(61,51),(24571,12),(131071,6),(1685503,12),(2096893,16)]) else 
  if tag=1067 then (quote s 0 12 0 2 0 [(61,67),(24571,6),(131071,128),(1948861,137)]) else 
  if tag=3072 then (quote s 4717631 4 0 2 39 [(37,10),(61,39),(24571,13),(1048447,11),(1048573,17),(1685503,13),(4194271,10)]) else 
  if tag=38 then (quote s 4717631 2 0 2 14 [(37,5),(61,18),(823,7),(24571,6),(1048573,9),(2096893,6),(4194271,5)]) else 
  if tag=1850 then (quote s 7995391 4 0 2 45 [(37,11),(61,18),(24571,17),(1685503,16),(2096893,23),(4194271,18)]) else 
  if tag=1248 then (quote s 4194271 2 0 2 5 [(61,14),(2096893,5),(3897721,14)]) else 
  if tag=2554 then (quote s 0 2 0 2 6 [(61,17),(2096893,6),(3897721,18),(4194271,5)]) else none
private def state64 : State := follow initial [823,6143,8191,24571,262111,499711]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1090 then (quote s 524287 12 0 2 131 [(37,29),(823,77),(24571,131)]) else 
  if tag=4077 then (quote s 786431 4 0 2 9 [(37,15),(823,39),(24571,6),(524287,50)]) else 
  if tag=3079 then (quote s 0 12 0 2 0 [(37,57),(823,149),(262111,6),(524287,191)]) else 
  if tag=3933 then (quote s 1048573 2 0 2 9 [(24571,6),(524287,8),(974431,25)]) else 
  if tag=390 then (quote s 0 12 0 2 59 [(24571,37),(499711,8),(974431,232),(1048573,26)]) else 
  if tag=3553 then (quote s 3145721 4 0 2 0 [(499711,5),(524287,18),(1948861,76)]) else none
private def state65 : State := follow initial [823,6143,8191,24571,262111]
private def pick65 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=527 then (quote s 786271 12 0 2 145 [(37,32),(61,15),(823,86),(24571,11),(524287,109)]) else 
  if tag=2926 then (quote s 786271 4 0 16 0 [(37,117),(823,311),(374783,70),(524287,397)]) else 
  if tag=3339 then (quote s 786431 4 0 2 9 [(37,15),(61,7),(823,38),(24571,6),(524287,49)]) else 
  if tag=1776 then (quote s 786431 2 0 2 0 [(37,7),(823,17),(524287,22)]) else 
  if tag=2251 then (quote s 974431 4 0 256 1329 [(37,1073),(61,1046),(823,4959),(524287,7971)]) else 
  if tag=1733 then (quote s 0 2 0 2 5 [(61,7),(974431,28),(1048573,5)]) else none
private def state66 : State := follow initial [823,6143,8191,24571]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1766 then (quote s 524287 2 0 2 13 [(37,5),(823,6),(8191,10),(24571,13)]) else 
  if tag=1989 then (quote s 524287 2 0 4 29 [(37,9),(823,15),(8191,22),(24571,29)]) else 
  if tag=1033 then (quote s 786271 2 0 4 33 [(37,10),(823,17),(8191,25),(524287,25)]) else 
  if tag=137 then (quote s 786271 2 0 4 0 [(37,13),(823,29),(196583,13),(524287,39)]) else 
  if tag=2343 then (quote s 0 4 0 2 0 [(8191,30),(24571,40),(524287,30)]) else 
  if tag=2155 then (quote s 786271 2 0 2 0 [(37,6),(823,10),(8191,14),(524287,14)]) else 
  if tag=489 then (quote s 786271 12 0 2 117 [(37,26),(823,69),(8191,88),(24571,10),(524287,88)]) else 
  if tag=3023 then (quote s 0 4 0 2 37 [(37,9),(823,22),(8191,28),(524287,28)]) else 
  if tag=3646 then (quote s 0 12 0 2 0 [(37,43),(61,20),(823,114),(196583,49),(524287,146)]) else 
  if tag=2051 then (quote s 0 4 0 2 0 [(37,10),(823,26),(8191,33),(374783,6),(524287,33)]) else 
  if tag=2378 then (quote s 786431 2 0 256 0 [(37,747),(823,1580),(8191,2162),(524287,2162)]) else 
  if tag=288 then (quote s 0 4 0 16 0 [(37,95),(823,251),(8191,321),(524287,321)]) else none
private def state67 : State := follow initial [823,6143,8191,31231,60901]
private def pick67 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3446 then (quote s 786431 4 0 2 16 [(6143,26),(8191,39),(60901,13)]) else none
private def state68 : State := follow initial [823,6143,8191,31231,131071]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2939 then (quote s 524287 2 0 2 18 [(37,5),(823,10),(6143,9)]) else 
  if tag=3733 then (quote s 0 2 0 4 33 [(37,10),(823,17),(6143,17),(8191,25),(524287,25)]) else 
  if tag=2183 then (quote s 0 4 0 2 0 [(37,11),(823,30),(6143,25),(131071,10),(196583,13),(524287,38)]) else 
  if tag=2552 then (quote s 524287 2 0 2 22 [(37,6),(823,12),(6143,11)]) else 
  if tag=62 then (quote s 0 12 0 2 143 [(37,31),(823,84),(6143,71),(31231,6),(131071,27),(524287,106)]) else 
  if tag=1961 then (quote s 0 2 0 2 0 [(6143,10),(8191,15),(524287,15)]) else 
  if tag=4092 then (quote s 0 2 0 2 0 [(37,6),(823,10),(6143,10),(8191,15),(524287,15)]) else 
  if tag=3934 then (quote s 0 12 0 2 0 [(37,41),(823,108),(6143,93),(131071,35),(524287,138)]) else 
  if tag=3282 then (quote s 786431 12 0 2 40 [(37,40),(823,107),(6143,91),(31231,6),(131071,35),(524287,136)]) else 
  if tag=708 then (quote s 974431 12 0 2 0 [(37,21),(823,95),(6143,102),(131071,39),(524287,153)]) else 
  if tag=277 then (quote s 974431 12 0 2 0 [(37,23),(823,105),(6143,112),(131071,42),(524287,168)]) else 
  if tag=2503 then (quote s 1048573 12 0 2 0 [(6143,161),(131071,61),(524287,16),(974431,130)]) else 
  if tag=409 then (quote s 1048573 2 0 2 0 [(6143,21),(131071,8),(974431,17)]) else 
  if tag=3364 then (quote s 1572607 4 0 2 0 [(6143,5),(131071,30),(974431,64)]) else 
  if tag=2147 then (quote s 0 4 0 2 0 [(6143,48),(131071,18),(974431,39)]) else 
  if tag=1817 then (quote s 0 4 0 2 0 [(6143,53),(131071,20),(974431,43)]) else none
private def state69 : State := follow initial [823,6143,8191,36857,60901]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=776 then (quote s 0 4 0 2 0 [(8191,25),(36857,45),(524287,25)]) else 
  if tag=1248 then (quote s 0 4 0 2 0 [(60901,45),(589711,19),(7995391,22),(67108351,11)]) else none
private def state70 : State := follow initial [823,6143,8191,36857,72223,131071]
private def state71 : State := follow initial [823,6143,8191]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=513 then (quote s 131071 2 524286 4 0 [(61,17),(8191,32),(36857,15)]) else 
  if tag=3712 then (quote s 499711 2 524286 2 0 [(8191,7),(36857,12)]) else 
  if tag=1634 then (quote s 0 2 524286 2 6 [(61,9),(8191,17)]) else 
  if tag=3133 then (quote s 374771 4 524286 2 18 [(37,6),(823,10),(6143,9),(262111,27)]) else 
  if tag=1651 then (quote s 0 2 524286 2 7 [(823,6),(8191,16),(72223,5)]) else 
  if tag=816 then (quote s 524221 4 524286 2 0 [(37,6),(823,12),(36857,29)]) else 
  if tag=2793 then (quote s 0 2 0 2 0 [(823,6),(8191,10),(36857,18),(524287,10)]) else 
  if tag=97 then (quote s 0 4 524286 2 0 [(37,6),(823,11),(8191,15),(36857,26)]) else 
  if tag=2043 then (quote s 0 12 0 2 0 [(823,55),(36857,156),(524287,88)]) else 
  if tag=810 then (quote s 0 2 0 2 0 [(37,5),(823,9),(36857,22),(524287,12)]) else 
  if tag=311 then (quote s 0 2 0 2 0 [(37,5),(823,9),(36857,22),(524287,12)]) else 
  if tag=3004 then (quote s 0 4 0 2 0 [(37,9),(823,23),(36857,51),(131071,8),(524287,29)]) else none
private def state72 : State := follow initial [823,7103,8191,16381,131071]
private def state73 : State := follow initial [823,7103,8191,16381]
private def state74 : State := follow initial [823,7103,8191,19751,113647,131071]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3402 then (quote s 0 4 0 2 0 [(61,5),(8191,35),(19751,29),(131071,9),(524287,35)]) else none
private def state75 : State := follow initial [823,7103,8191,28411,31231,262111]
private def state76 : State := follow initial [823,7103,8191,28411,31231]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1685 then (quote s 524287 4 0 256 4147 [(823,1935),(8191,3111),(28411,3587)]) else 
  if tag=2754 then (quote s 909151 12 0 2 48 [(823,67),(8191,107),(28411,35),(31231,5),(524287,107)]) else 
  if tag=2360 then (quote s 909151 12 0 2 0 [(823,72),(8191,116),(524287,116)]) else 
  if tag=3652 then (quote s 909151 12 0 2 0 [(823,82),(8191,131),(524287,131)]) else 
  if tag=3243 then (quote s 0 12 0 2 21 [(823,79),(8191,127),(31231,6),(524287,127)]) else none
private def state77 : State := follow initial [823,7103,8191,28411,39503,131071]
private def state78 : State := follow initial [823,7103,8191,28411,56821,131071]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3271 then (quote s 0 2 0 2 16 [(823,8),(8191,12),(524287,12)]) else none
private def state79 : State := follow initial [823,7103,8191]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2640 then (quote s 0 2 524286 2 8 [(61,8),(823,6),(8191,15),(28411,6)]) else 
  if tag=2605 then (quote s 0 2 524286 16 72 [(823,47),(8191,142),(31231,42)]) else none
private def state80 : State := follow initial [823,8191]
private def state81 : State := follow initial [823]
private def state82 : State := follow initial [887,3547,8191,79103,131071]
private def state83 : State := follow initial [887,3547,8191,131071,210943,262111,524221,524287]
private def state84 : State := follow initial [887,3547,8191,131071,210943,262111]
private def state85 : State := follow initial [887,3547,8191,131071]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1219 then (quote s 0 4 0 2 0 [(3547,20),(8191,34),(131071,9),(524287,34)]) else 
  if tag=226 then (quote s 524287 4 0 2 41 [(3547,18),(8191,31),(131071,8),(210943,13)]) else 
  if tag=282 then (quote s 786431 4 0 2 15 [(61,5),(3547,20),(8191,34),(131071,9),(210943,14),(524287,34)]) else 
  if tag=3377 then (quote s 0 2 0 2 17 [(3547,8),(8191,13),(524287,13)]) else 
  if tag=2523 then (quote s 0 4 0 2 0 [(61,6),(3547,23),(8191,40),(131071,10),(524287,40)]) else none
private def state86 : State := follow initial [887,3547,8191]
private def state87 : State := follow initial [887,4943,8191,16381,56767,79087,131071,524287]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1139 then (quote s 7995391 4 0 2 0 [(61,30),(16381,29),(56767,33),(131071,15)]) else 
  if tag=3526 then (quote s 7995391 2 0 2 0 [(61,10),(16381,9),(524287,18),(4194271,9)]) else 
  if tag=2215 then (quote s 0 12 0 2 0 [(61,163),(16381,39),(56767,45),(524287,78),(2530783,5),(4194271,39)]) else none
private def state88 : State := follow initial [887,6143,8191,13183,24571,56767]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3055 then (quote s 786271 12 0 2 0 [(61,18),(8191,134),(13183,5),(56767,77),(524287,134)]) else none
private def state89 : State := follow initial [887,6143,8191,13183,31231]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1025 then (quote s 0 4 0 2 0 [(6143,40),(56767,35),(131071,15),(1048447,30)]) else none
private def state90 : State := follow initial [887,6143,8191,13183]
private def pick90 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3760 then (quote s 131071 4 524286 16 0 [(61,144),(887,79),(8191,274),(24571,92)]) else 
  if tag=1109 then (quote s 499711 4 524286 2 0 [(887,17),(8191,15),(24571,19)]) else 
  if tag=3671 then (quote s 0 12 524286 2 0 [(887,55),(8191,48),(24571,64),(131071,12)]) else none
private def state91 : State := follow initial [887,6143,8191,16381,24571]
private def state92 : State := follow initial [887]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2496 then (quote s 4513 2 8190 16 95 [(37,41),(103,44)]) else 
  if tag=3119 then (quote s 7103 2 8190 4 0 [(37,10),(103,19),(1951,14)]) else 
  if tag=3420 then (quote s 0 2 0 2 6 [(37,6),(103,13),(1951,11),(6143,7),(8191,11)]) else 
  if tag=305 then (quote s 0 4 0 2 0 [(103,28),(1951,24),(6143,15),(7103,13),(8191,23)]) else 
  if tag=3689 then (quote s 0 2 0 2 0 [(1951,12),(6143,8),(7621,12),(8191,11)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state47,state79,state65,state18,state13,state15,state68,state70] := by
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state14] ⟨checked14,True.intro⟩ (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro (fun _ => none) state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16,state17] ⟨checked16,checked17,True.intro⟩ pick18 state18 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro (fun _ => none) state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state39] ⟨checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state40,state41] ⟨checked40,checked41,True.intro⟩ (fun _ => none) state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state44] ⟨checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state43,state45] ⟨checked43,checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state42,state46] ⟨checked42,checked46,True.intro⟩ pick47 state47 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [state64] ⟨checked64,True.intro⟩ pick65 state65 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro pick68 state68 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro (fun _ => none) state70 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state72] ⟨checked72,True.intro⟩ (fun _ => none) state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro (fun _ => none) state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state75] ⟨checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state73,state74,state76,state77,state78] ⟨checked73,checked74,checked76,checked77,checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  exact ⟨checked47,checked79,checked65,checked18,checked13,checked15,checked68,checked70,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state92,state29,state51,state35,state69,state10,state62,state80] := by
  have checked10 : impossible state10 := replay [] True.intro (fun _ => none) state10 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro (fun _ => none) state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state21,state22] ⟨checked21,checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state20,state23] ⟨checked20,checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state19,state24,state25] ⟨checked19,checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state26,state27,state28] ⟨checked26,checked27,checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state34] ⟨checked34,True.intro⟩ pick35 state35 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro (fun _ => none) state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state49,state50] ⟨checked49,checked50,True.intro⟩ pick51 state51 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro (fun _ => none) state62 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro pick69 state69 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro (fun _ => none) state80 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state83] ⟨checked83,True.intro⟩ (fun _ => none) state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state84] ⟨checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state82,state85] ⟨checked82,checked85,True.intro⟩ (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state88,state89] ⟨checked88,checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state86,state87,state90,state91] ⟨checked86,checked87,checked90,checked91,True.intro⟩ (fun _ => none) state92 (by decide +kernel)
  exact ⟨checked92,checked29,checked51,checked35,checked69,checked10,checked62,checked80,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state9,state61,state33,state38,state30,state67,state36,state11] := by
  have checked0 : impossible state0 := replay [] True.intro pick0 state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state2,state3] ⟨checked2,checked3,True.intro⟩ (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state4] ⟨checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state0,state1,state5,state6] ⟨checked0,checked1,checked5,checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state7,state8] ⟨checked7,checked8,True.intro⟩ (fun _ => none) state9 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro (fun _ => none) state11 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state31,state32] ⟨checked31,checked32,True.intro⟩ (fun _ => none) state33 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro (fun _ => none) state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state52,state53] ⟨checked52,checked53,True.intro⟩ pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro (fun _ => none) state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state56] ⟨checked56,True.intro⟩ (fun _ => none) state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state57] ⟨checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state59] ⟨checked59,True.intro⟩ pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state54,state55,state60] ⟨checked54,checked55,checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro pick67 state67 (by decide +kernel)
  exact ⟨checked9,checked61,checked33,checked38,checked30,checked67,checked36,checked11,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked47 : impossible state47 := @group0.1
  have checked79 : impossible state79 := @group0.2.1
  have checked65 : impossible state65 := @group0.2.2.1
  have checked18 : impossible state18 := @group0.2.2.2.1
  have checked13 : impossible state13 := @group0.2.2.2.2.1
  have checked15 : impossible state15 := @group0.2.2.2.2.2.1
  have checked68 : impossible state68 := @group0.2.2.2.2.2.2.1
  have checked70 : impossible state70 := @group0.2.2.2.2.2.2.2.1
  have checked92 : impossible state92 := @group1.1
  have checked29 : impossible state29 := @group1.2.1
  have checked51 : impossible state51 := @group1.2.2.1
  have checked35 : impossible state35 := @group1.2.2.2.1
  have checked69 : impossible state69 := @group1.2.2.2.2.1
  have checked10 : impossible state10 := @group1.2.2.2.2.2.1
  have checked62 : impossible state62 := @group1.2.2.2.2.2.2.1
  have checked80 : impossible state80 := @group1.2.2.2.2.2.2.2.1
  have checked9 : impossible state9 := @group2.1
  have checked61 : impossible state61 := @group2.2.1
  have checked33 : impossible state33 := @group2.2.2.1
  have checked38 : impossible state38 := @group2.2.2.2.1
  have checked30 : impossible state30 := @group2.2.2.2.2.1
  have checked67 : impossible state67 := @group2.2.2.2.2.2.1
  have checked36 : impossible state36 := @group2.2.2.2.2.2.2.1
  have checked11 : impossible state11 := @group2.2.2.2.2.2.2.2.1
  have checked48 : impossible state48 := replay [state33,state35,state36,state38,state47] ⟨checked33,checked35,checked36,checked38,checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked63 : impossible state63 := replay [state11,state13,state15,state18,state29,state30,state48,state51,state61,state62] ⟨checked11,checked13,checked15,checked18,checked29,checked30,checked48,checked51,checked61,checked62,True.intro⟩ pick63 state63 (by decide +kernel)
  have checked66 : impossible state66 := replay [state63,state65] ⟨checked63,checked65,True.intro⟩ pick66 state66 (by decide +kernel)
  have checked71 : impossible state71 := replay [state10,state66,state67,state68,state69,state70] ⟨checked10,checked66,checked67,checked68,checked69,checked70,True.intro⟩ pick71 state71 (by decide +kernel)
  have checked81 : impossible state81 := replay [state9,state71,state79,state80] ⟨checked9,checked71,checked79,checked80,True.intro⟩ (fun _ => none) state81 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state81,state92] ⟨checked81,checked92,True.intro⟩ pick93 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT61103F.Search

namespace OMA.SuppliersT61103F.Search
/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,61,103,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n73 : 73∉P) (n127 : 127∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n73,n127⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT61103F.Search


/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT73103F.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,37,43,73,103,137,257,547}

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
  no127 : 127∉P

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
  (decide (547<q) || decide (q∉core ∧ q≠47 ∧ q≠61 ∧ q≠127)) && decide (¬9∣q+1) && !(properFactor q (factor q))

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
  have n127 : p≠127 := fun eq => C.no127 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,n61,n127]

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

def initial : State := ⟨3,[31,73,103],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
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

end OMA.SuppliersT73103F.Search

namespace OMA.SuppliersT73103F.Search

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

end OMA.SuppliersT73103F.Search


namespace OMA.SuppliersT73103F.Search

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

end OMA.SuppliersT73103F.Search


namespace OMA.SuppliersT73103F.Search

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

end OMA.SuppliersT73103F.Search

namespace OMA.SuppliersT73103F.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [89,29,509] else [23,2551,20411,263]) else (if r < 3 then [41,29021,809] else (if r < 4 then [31,2609,271] else [19,101,61,541,31,29,389,229,3187,59,263,131]))) else (if r < 7 then (if r < 6 then [283,17,23] else [461,41,9011,20873,23,8011,4517]) else (if r < 8 then [5923,4987,653,311,19,41281,2351,17] else (if r < 9 then [101,113,41,983,151] else [41,79,19,479,64763])))) else (if r < 15 then (if r < 12 then (if r < 11 then [31,17,131,19,839] else [23,19,1171,71]) else (if r < 13 then [137,71,1381,43,199,31,173,73] else (if r < 14 then [41,23,103,3803,241] else [587,1549,31,23,10883,911,5779,59,29]))) else (if r < 17 then (if r < 16 then [631,71,283,17] else [463,1913,3089,97,211,203821]) else (if r < 18 then [17,37,67,29] else (if r < 19 then [113,31,41,17,4721,4324081] else [6427,109,2543,59,163,449,4733,121421])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [661,17,137,283,53,17989] else [211,607,17]) else (if r < 23 then [23,149,37,2837,137,313,4127] else (if r < 24 then [17,73,3209,199] else [29,23,1193,1607,193,1487,1117]))) else (if r < 27 then (if r < 26 then [17,193,43,53,7727,2971,941] else [17,59,9043,421]) else (if r < 28 then [17,433,191,7019,347,59,61] else (if r < 29 then [37,1319,17,491,29] else [71,1213,52561,19,17])))) else (if r < 35 then (if r < 32 then (if r < 31 then [107,233,29,10093,1033] else [37,109,47,30097]) else (if r < 33 then [19,397,167] else (if r < 34 then [17,107] else [277,31,89,251,67,1423,514561,113]))) else (if r < 37 then (if r < 36 then [19,23,64811] else [37,1741,19,20509,2297]) else (if r < 38 then [61,14723,53,1823,59] else (if r < 39 then [37,379,89,113,31,79,283,19] else [19,31,71,73,1193,691,29,23])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [41,19,71,269,43,31,109,37,70223] else [17,107,131,4021,7549,19,6271,41411,1993]) else (if r < 43 then [5779,2153,1559,19,37] else (if r < 44 then [41,114329,23] else [17,881,107,127,19,29,41,821,907]))) else (if r < 47 then (if r < 46 then [1291,191,199,43,6131,17,1511,29,213881,47] else [29,991,1223,149257,17,13367,43]) else (if r < 48 then [17,107,19] else (if r < 49 then [23,17,89,31,587,53,29,47,1430089] else [19,23,43,337,1483,5167,17,47,67])))) else (if r < 55 then (if r < 52 then (if r < 51 then [163,89,1619,41,113] else [61,17,31,229]) else (if r < 53 then [] else (if r < 54 then [41,71,571,53,7193,131,73613] else [41,227,1531,47,19,23]))) else (if r < 57 then (if r < 56 then [47,3491,2477,97,199] else [53,8089]) else (if r < 58 then [449,19,23] else (if r < 59 then [79,127,23,47,37,17,181] else [31,367,67,17,23,1237])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [53,16763,43,223211,109] else [79,59,223,571,17]) else (if r < 63 then [457,31,6151,149,113,23,17,863,55381,5563,47,400199] else (if r < 64 then [1103,95929] else [19,107,185723,3163,97,29]))) else (if r < 67 then (if r < 66 then [167,1019,31,317,81049,17,577007] else [197,47,17]) else (if r < 68 then [29,1613,3931,47,2273,101,8713] else (if r < 69 then [61,3463,14449,83,179209,47] else [31,13291,19])))) else (if r < 75 then (if r < 72 then (if r < 71 then [67,19,83,1447,293,271,113,37,8039] else [19,1553,137]) else (if r < 73 then [19,29,23,211,80909,1063,31] else (if r < 74 then [43,39443,383,29] else [83,223,41,46337,353,61,677,17,43]))) else (if r < 77 then (if r < 76 then [17,439,107,97] else [53,28627,2459]) else (if r < 78 then [29,17,23,257,48859] else (if r < 79 then [263,41,31,47,12799,2707,337,67,617,23,73,179] else [127,43,41,571,359,4271,61,15973])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [19,53,47,17,45119,9613] else [43,29,137,79,17,139,101,193789,19,18947]) else (if r < 83 then [37,137,4421] else (if r < 84 then [23,401,19,4073,2081,421,6073] else [83,127,313,37]))) else (if r < 87 then (if r < 86 then [103,139,131,367,50321,90599,29,3259] else [17,43,719,19,367,41,97,709]) else (if r < 88 then [281,1201] else (if r < 89 then [211,29,61,79,23,109,293,557,8527,18041] else [199])))) else (if r < 95 then (if r < 92 then (if r < 91 then [19,1009,619,113,59,23,101] else [373,3581,59,79]) else (if r < 93 then [59,23,311,347] else (if r < 94 then [23,19,97,41,71,9283] else [4027,6037,67,41,37,13159,43991]))) else (if r < 97 then (if r < 96 then [1409,31,5897] else [191,1699,971,227,167]) else (if r < 98 then [17,43] else (if r < 99 then [1997,163,17,47] else [1871,449,1301,2719,25097,113,2237])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [263,17,1117,293,71,47,191] else [547,17,19,113,109,199]) else (if r < 103 then [47,761,17,421,49409,131,433,43,22159,491,19] else (if r < 104 then [23,1061,31,523,53] else [19,2711,113,53,809,67,131,23]))) else (if r < 107 then (if r < 106 then [29,593,3967,877,17,499,191] else [59,283,29,157]) else (if r < 108 then [2789,137,233,263,41] else (if r < 109 then [199,109,19,311,461,31] else [89519,397,127,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [23,2837,17,29311,725723] else [1867,211,29,757,57557]) else (if r < 113 then [41,359] else (if r < 114 then [19,1847,103,43] else [229,233,41,7069,7417,19]))) else (if r < 117 then (if r < 116 then [29,17,613,277,71] else [17,41,211,137,859,10691]) else (if r < 118 then [19,23,113,2963,43,55163,37,7817,53881,6521] else (if r < 119 then [41,463,67,37,17257,89,17,23,19] else [15287,83,24923])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [23,17,53,4099,211,313,19] else [67,17,23,281767,2927]) else (if r < 123 then [23,389,1663,89,37] else (if r < 124 then [47,31,17] else [19,3359,17,281]))) else (if r < 127 then (if r < 126 then [41,29,149,17] else [61,109,431,131]) else (if r < 128 then [37,359,272359,199] else (if r < 129 then [157,23,37,2617,283,37273,59,271,67] else [467,3527,73351,61])))) else (if r < 135 then (if r < 132 then (if r < 131 then [17,397,1949,5279,43] else [19]) else (if r < 133 then [41,17,23,101,59] else (if r < 134 then [421,1483,31,5527,251,137] else [139,41,827,79]))) else (if r < 137 then (if r < 136 then [23,17,19,719,151,83,199931,61,308813] else [19,73,1289,23,17,29,1613,9439]) else (if r < 138 then [41,28933,677] else (if r < 139 then [823,3257,37,9007,431,7823,79,895861,73] else [41,29,197,31,71,53777])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [2213,79,1531,59,31] else [6091,101,30307,17,331691]) else (if r < 143 then [59,23,47,61,17,67,277] else (if r < 144 then [19,727,1951] else [43,19,173,29,97,41]))) else (if r < 147 then (if r < 146 then [97,463,1301,379,17,53] else [17,181,239,23,31,173,449,20341,379]) else (if r < 148 then [31,193,29,17,145589,67,421] else (if r < 149 then [547,17047,13183,683,41,107,17,19,1583,3571,751] else [4339,6719,29,79,599,19,163,31])))) else (if r < 155 then (if r < 152 then (if r < 151 then [53,197,37,1237,193,73,19] else [31,37,19,5281]) else (if r < 153 then [293,101,47,7949,233,5987] else (if r < 154 then [59,19,23,4643,7859191] else [19,29,61,2311]))) else (if r < 157 then (if r < 156 then [313,211,1993] else [17,3373,829,19,131,41,221453]) else (if r < 158 then [23,313,263,19] else (if r < 159 then [17,23] else [17,43,61,101,107])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [67,359,127,17] else [41,15683,1237,2383,61,223,229153,101]) else (if r < 163 then [23,233,181,67,97973,4733,443,17,1277] else (if r < 164 then [23,37,7247,19,1667,167] else [19,1051,17,1201,59]))) else (if r < 167 then (if r < 166 then [23,181,5407,43,37,2663] else [683,23,67,211,52153,47]) else (if r < 168 then [1873,719,8941,37,53] else (if r < 169 then [101,2633,449,1511,113] else [53,19,281,23,119653,193])))) else (if r < 175 then (if r < 172 then (if r < 171 then [193,109,37,1283,1249,43,17] else [71,173,17,23,105277,1672963]) else (if r < 173 then [29,709,23,793901] else (if r < 174 then [19,41,31,18013,53,7019,1621,17] else [3187,37,113,89,17,3461,31]))) else (if r < 177 then (if r < 176 then [5923,47,19,23,67,757487,29] else [17,311,79,389,137,44699,1429,1259,83]) else (if r < 178 then [23,467,8111,4201,17,31,37] else (if r < 179 then [17,37967,191] else [29,191,223,211,2243,4457,306167,97,11243,6197,15643])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [19,3929,6199,8209,113,17] else [29,367,1607,41,137,131,149,59359,19,401]) else (if r < 183 then [113,479,4327,23,2887,19] else (if r < 184 then [67,29,14447,197,269,71,19,59] else [109,14891,8273,19,1471,593,188677]))) else (if r < 187 then (if r < 186 then [181,47,521,17,2239,23,89] else [73,157,43,83,1039,29,5051,619,23,23789]) else (if r < 188 then [29,31,40343,557,431] else (if r < 189 then [293,587,79,89,17,132103,877,157,10799,37] else [313,347,27617,163,23,277])))) else (if r < 195 then (if r < 192 then (if r < 191 then [3691,761,43013,29,63667,47,31,23] else [43,113,3457,68699,419,12457]) else (if r < 193 then [29,31,97,37,619,101,93893,71] else (if r < 194 then [61,397,337,587,197,41,17] else [29,59,31,853,1103]))) else (if r < 197 then (if r < 196 then [23,167,19,149,83,101,137,36469,31] else [233,31,113,23,3061,73]) else (if r < 198 then [79,89,29,761,54167] else (if r < 199 then [61,3109,37,223,23] else [173,181,23,109])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [6563,89,829,41] else [113,19,31,4993,563,1777,59,53,131]) else (if r < 203 then [19,1999,6011,863,29,37,107] else (if r < 204 then [23,2971,43,53,1129,76379,37,19,1151,3691] else [31,17,113,127,181,229,19]))) else (if r < 207 then (if r < 206 then [17,4909,45341,17417] else [19,137,8117,29,43,1217,23,4110269]) else (if r < 208 then [67] else (if r < 209 then [19,209717] else [17,73,2269,31,109,139,131,97,41,79])))) else (if r < 215 then (if r < 212 then (if r < 211 then [31,29,787,37,30427,53] else [241,23,1733,397,59,229]) else (if r < 213 then [19,47,157,2341] else (if r < 214 then [19,271,761,61,349] else [271,47,23,257]))) else (if r < 217 then (if r < 216 then [47,13877,71,251,70717,17] else [17,181,29,236507,43]) else (if r < 218 then [79,83,41,523,109873,5843,37] else (if r < 219 then [19,47,1483,59,29,3067,157] else [17,19,303469,37])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [661,5197,107,19,1447] else [19,191]) else (if r < 223 then [251,19,431,17,89,109,1381] else (if r < 224 then [821,739,51769,4481,257] else [17,199,3307,313,191,29,503,1987,97]))) else (if r < 227 then (if r < 226 then [643,641,17,23] else [149,19,18671,29959,47387]) else (if r < 228 then [71,139,53,26597,8053,19] else (if r < 229 then [131,11071,29,151] else [17,67])))) else (if r < 235 then (if r < 232 then (if r < 231 then [457,83,1933,17,5701,421] else [4903,193]) else (if r < 233 then [61,101,191,17] else (if r < 234 then [23,19,5821,373,1019,31,29] else [67,71,41,23,1103,59497,137,349313,59,613009,131,947,19]))) else (if r < 237 then (if r < 236 then [29,31,43,19571,139,1759] else [23,10463,43,31]) else (if r < 238 then [97,6599,3463] else (if r < 239 then [23,271,5399,79,37,19] else [1361,37,6709,95467,107])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [89,19753,3457,79,43,166259] else [19,127,29,3889,32839,23,67]) else (if r < 243 then [4643,31,19,23,41,29] else (if r < 244 then [19,67,443] else [12007,1237,389,19]))) else (if r < 247 then (if r < 246 then [3583,191,6599,2141,107,18719,29] else [61,17,41,769,811,113,109,53]) else (if r < 248 then [29,41,31] else (if r < 249 then [9403,17,19,79] else [17,137,61,499])))) else (if r < 255 then (if r < 252 then (if r < 251 then [23,30431,1031,29] else [19,541,3221,1823,37,32423,23,67]) else (if r < 253 then [29,191,1811,53] else (if r < 254 then [19,17,83,47,53] else [139,31,673,113]))) else (if r < 257 then (if r < 256 then [19,1567] else [43,53,31,17]) else (if r < 258 then [47,1187,193,23] else (if r < 259 then [461,23,43] else [23,43,20399,29741,31,277])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [151,53,227,467,17,23,31,13553] else [173,181,17,3137,1777]) else (if r < 263 then [331,74713,73,149] else (if r < 264 then [17,2027,2999] else [17,41,37,73,29,53,19,373]))) else (if r < 267 then (if r < 266 then [17,41,61,107] else [181,167,19,17,23,31,4153]) else (if r < 268 then [5857,2347,37] else (if r < 269 then [349,29,239,53] else [1109,59])))) else (if r < 275 then (if r < 272 then (if r < 271 then [19,16189] else [373,251,19,61]) else (if r < 273 then [41,6203,688573] else (if r < 274 then [19,149,17,73,61,142949] else [47,11311,653,79,461,41,150889,431]))) else (if r < 277 then (if r < 276 then [71,1031,43,23,541,149531] else [17,53,71,73,67,29]) else (if r < 278 then [17,157,19,101,31,37,773713] else (if r < 279 then [19,151,79,114769,103,223051,43] else [17,29,127,20201,79,479,73])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [19,23,347,41] else [101,499,61,97,19,691,17,23]) else (if r < 283 then [223,43,17,89] else (if r < 284 then [577,373,71,52747,29,19,227] else [3727]))) else (if r < 287 then (if r < 286 then [17,857,71,46457] else [19,23,2927,593,397]) else (if r < 288 then [23,47,4357,17,149,151] else (if r < 289 then [43,31,1321,17] else [281,79,157,359,167,103,1889,613])))) else (if r < 295 then (if r < 292 then (if r < 291 then [107,23,97] else [89,179,37,13789,73,491]) else (if r < 293 then [227,2531,523] else (if r < 294 then [9689,23,227,19,1627,61] else [31,4451,1223,23,157,251,61,46141,2399]))) else (if r < 297 then (if r < 296 then [379,3343,37,17,53,59] else [47,349,59,29]) else (if r < 298 then [79,17,59,1031,103,47,246073,109,23,5503,359,31] else (if r < 299 then [17,9697,23,239,2445721] else [1307,41,79,11243,23,101])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [1009,37,21407,97,307,563,733] else [8123,43,103,19,647,191,17,83,29]) else (if r < 303 then [349,16097,43,41,29] else (if r < 304 then [19,6151,59,17,23] else [43,1321,17,139,6983,10667,31039,739,31]))) else (if r < 307 then (if r < 306 then [521,19,88591,17,983] else [439,67,1777,2551,59,211]) else (if r < 308 then [17,19,67,79] else (if r < 309 then [227,331,797,29761] else [29,149,113,2137,23609,599,17])))) else (if r < 315 then (if r < 312 then (if r < 311 then [37,83,97,43] else [41,37,383]) else (if r < 313 then [113,43,29,29851,83,199,6967] else (if r < 314 then [139,2707,19,2293,43,17,71] else [23,839,17,919,179,37,61]))) else (if r < 317 then (if r < 316 then [19,113,17,109,449,373,67,89] else [499,109]) else (if r < 318 then [29,19] else (if r < 319 then [229,2683,17,47,67559,2861,95723] else [839,23,1069,277,149,8609,37])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [23,67,1223,83,17,503,15263,44819,43,74887] else [197,31,34171,77617]) else (if r < 323 then [23,577,17,3541,31,769,809] else (if r < 324 then [89,271,19,113,2129,691] else [59,827,43,17,144899,127,46810721]))) else (if r < 327 then (if r < 326 then [97,887,71,55243] else [17,37,31,127]) else (if r < 328 then [17,281,2333,71,23,83,19] else (if r < 329 then [487,71,31,23,353,43,79,4903] else [137,6761,1777,17,3769,19])))) else (if r < 335 then (if r < 332 then (if r < 331 then [431,359,19,347,59,269,29,20897,109,43] else [17,37,797,23,73,47,1723,1663,31]) else (if r < 333 then [43,23,11827,31] else (if r < 334 then [23,14533,19,17,71,31,23497] else [53,29,29959,59219,653]))) else (if r < 337 then (if r < 336 then [83,67,5179,69257,59,71] else [787,61,79,33601,467]) else (if r < 338 then [17,19,9811] else (if r < 339 then [97,19,17,263,113,61,47,43] else [27917,32569,84067,2437,56687])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [17,53,69427,211,151] else [14633,29,3793,42293,19]) else (if r < 343 then [2593,107,97] else (if r < 344 then [19,1019,9661,13789,941,31,167,311,53,326023] else [29,193,79]))) else (if r < 347 then (if r < 346 then [241,31,3863,225263] else [31,17,2789,151,1789]) else (if r < 348 then [1373,41,23,89,29] else (if r < 349 then [19,277] else [1571,37,53,883,397,61])))) else (if r < 355 then (if r < 352 then (if r < 351 then [71,181,829,17,23,170503,150979] else [15017,17]) else (if r < 353 then [17,23,29,887,9241,19,3511] else (if r < 354 then [23,37,181,2441] else [19,41,71,2677,251]))) else (if r < 357 then (if r < 356 then [223,53] else [17,151,317,73061,20333,29]) else (if r < 358 then [17,541,827,31,41,101,19759,47] else (if r < 359 then [61,29,593,127,1117,3767,31,317] else [17,71,59,23,19,83,31793])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [47,2767,19,31] else [331,17,3203,19,202613]) else (if r < 363 then [71,46141] else (if r < 364 then [17,73,1693,4229,29,59,137,113717,19,7793,47293,79,23] else [23,61,97,43,157]))) else (if r < 367 then (if r < 366 then [19,257,5059,41,17] else [1367,53,17,23,1217,350459,4507,523]) else (if r < 368 then [109,19,367,9661,37,8329] else (if r < 369 then [17] else [17,19,1447,67,3671,29,43,181])))) else (if r < 375 then (if r < 372 then (if r < 371 then [23,41,83,1747,17,593,5927,47] else [37,19,41]) else (if r < 373 then [27791,22147,41] else (if r < 374 then [359,31,41,139,6947] else [73,71,313,154619]))) else (if r < 377 then (if r < 376 then [19,677,23,17,53] else [919,19,149,73,197,17]) else (if r < 378 then [37,41,2467,79,16903,29,109,503] else (if r < 379 then [677,17,1087,11093,89,23,37] else [83,29,19,17,23,2003,10459,5059,167,3919])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [19,47,17891,113,61] else [3271,37,677]) else (if r < 383 then [23,1993,107,19,317,29,28229,67] else (if r < 384 then [61,53,827,823,17,31,1171] else [269,94219,52057,29,17,289897]))) else (if r < 387 then (if r < 386 then [37,88747,233] else [31,241,233,5821,751,37,19]) else (if r < 388 then [71,863,193,163,47,533711,292661] else (if r < 389 then [23,577,139,137,293,659,131,653] else [23,523])))) else (if r < 395 then (if r < 392 then (if r < 391 then [17,89,421,107,53,23,1627,347,145063] else [151,37,1381,53549,23,3697]) else (if r < 393 then [463,131,31,41,23,229] else (if r < 394 then [67,1567,1823,139,47,557,97,401] else [23,2113,79,173]))) else (if r < 397 then (if r < 396 then [211,811,852191] else [17,71,89,397,107]) else (if r < 398 then [23,149,751,53,19,1235327] else (if r < 399 then [443,139,37,67,263,17] else [19,31,569,71,43,23,1997,5119,89])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [131,997,31] else [29,53,149,37,1657]) else (if r < 403 then [47,26261,167,66499] else (if r < 404 then [19,257,29,9437,127] else [3847,311,193,401,20219,31]))) else (if r < 407 then (if r < 406 then [17,1201,101,19,577,7351,23] else [23,337,37]) else (if r < 408 then [47,37,349,97,71,33773,317] else (if r < 409 then [2879,19,317,211] else [17,661,47,1151])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,19,1699,857,16787,251,140449,113] else [5881,149,23,397,67,53,48751]) else (if r < 413 then [157,31,6491,1559,71,23,59,11003,17] else (if r < 414 then [17,281,53,43,1373,787,379] else [37,1103,277,17,479,211943]))) else (if r < 417 then (if r < 416 then [157,31,37,17] else [179,139,419,257,47,229,577]) else (if r < 418 then [1289,19,37,2131] else (if r < 419 then [17,8297,569] else [17,29,22469,23,32803,13451,227,2687,31,41])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [67,163,29,167,23,283,43,127669,271] else [257,17,76541]) else (if r < 423 then [43,37,269,47,107] else (if r < 424 then [97,439,29,2833,15551] else [17,541,29]))) else (if r < 427 then (if r < 426 then [41,109,23,953,151,73] else [1033,21227,29]) else (if r < 428 then [67,167] else (if r < 429 then [47,71,43,41,17] else [17,41,29,191,43,383,223])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,17,2027,59,31,91493,23,5519,101] else [19,71,43,419,17]) else (if r < 433 then [1163,4241,29] else (if r < 434 then [173,19,31,133187,1457891] else [23,71,83,31,41,19,33359]))) else (if r < 437 then (if r < 436 then [41,127,3259,191] else [41,42227,17,79]) else (if r < 438 then [19,113,541,2999,6581,17] else (if r < 439 then [2063,17,1229,1873] else [17,19,311,31,45491,409,211,37,23])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [73,39983,67,853] else [17,499,271,73]) else (if r < 443 then [269,3037,31,29,17,97,23,107] else (if r < 444 then [59,277,37,19] else [23,163,5807,37,91823]))) else (if r < 447 then (if r < 446 then [97,1117,10499,37,29,33629,211,17] else [47,163,431,246121,67,41,359,3833]) else (if r < 448 then [71,53,137,43,67,433,83] else (if r < 449 then [151,47,41,31,116167,4217] else [31,691,23,139,70249,62603,47,21503])))) else (if r < 455 then (if r < 452 then (if r < 451 then [107,3221,79,67,764629,752299] else [29,17,19]) else (if r < 453 then [73,1511,2683,367,401,23,587] else (if r < 454 then [61,5003,317,10321,19] else [50047,44497,19,277,103]))) else (if r < 457 then (if r < 456 then [23,67,967,73,337,233,16603,193,17,4817,18583] else [29,887,17,541,19,26627]) else (if r < 458 then [101,683,24109,631,211,83] else (if r < 459 then [103,29,25463,821] else [23,461,11813,17,47,43,31,19,857])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [17] else [4643,89,17,97]) else (if r < 463 then [53,3067,41,55823,23,599,2351] else (if r < 464 then [31,2539,6343,3089] else [23,2081,131,41,2287]))) else (if r < 467 then (if r < 466 then [139,137,23,6529,19,443,8039,17] else [569,41,751,330887]) else (if r < 468 then [19,1447,1319,457,83,113] else (if r < 469 then [17,4639,137,6361,3259,311,827,51151] else [7681,61,907,523])))) else (if r < 475 then (if r < 472 then (if r < 471 then [59,17,61,107,47,23] else [29,19,53,787,23,347,283,8443,67,8539,2837]) else (if r < 473 then [37,307,100151,69383,9419,2003] else (if r < 474 then [257,201401,31,559201] else [17,31,23,2715617]))) else (if r < 477 then (if r < 476 then [29,17,3037,107,109,809,59] else [547,31,1361,41]) else (if r < 478 then [17,229,2659,31,829,1061,19,29] else (if r < 479 then [307,1459,83,863,73,25013,41,36943] else [61,5639,53,62983,101,79])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [229,1009,367,5171] else [23,8069,239]) else (if r < 483 then [2953,23,146647,19,83] else (if r < 484 then [17,29,113,47,53] else [19,337,9209,67]))) else (if r < 487 then (if r < 486 then [19,193,101,23] else [19,101,17,23,10301,103]) else (if r < 488 then [67,29] else (if r < 489 then [19,53,8543,463,32491] else [43,103,19])))) else (if r < 495 then (if r < 492 then (if r < 491 then [31,761,23,167] else [5323,101,41]) else (if r < 493 then [29,83,3449,101,171427,19,49171,23] else (if r < 494 then [59,449,293,61,67,149,1949,43,805061] else [17,443,107,43,95189,29,503]))) else (if r < 497 then (if r < 496 then [109,23,96557] else [5693,1109,304961,101]) else (if r < 498 then [29,229,467,19,50459,66733] else (if r < 499 then [47,113,19,1877,277,17,1097] else [3061,103,211,173,1283,17,859,23])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [29,19,43,89] else [5303,199,43,17,29,7741,547]) else (if r < 503 then [907,127,53,139,31] else [53,2861,19,23,31,17])) else (if r < 506 then (if r < 505 then [233,71,101,41,1663] else [2113,17,773]) else (if r < 507 then [349,2027,193,37,8933,347,213449,1279] else (if r < 508 then [4027,67,47,53,233] else []))))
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

private def state0 : State := follow initial [383,743,8191,9343,98047,131071,190207,524287]
private def state1 : State := follow initial [383,743,8191,9343,98047]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1744 then (quote s 524287 4 0 256 0 [(103,797),(8191,9425),(9343,642),(131071,2356),(190207,1624)]) else 
  if tag=2260 then (quote s 2147483647 2 0 2 0 [(743,30),(1048447,11)]) else 
  if tag=221 then (quote s 2147483647 12 0 2 0 [(743,257),(9343,26),(210943,26),(1048447,94)]) else 
  if tag=2205 then (quote s 0 12 0 2 0 [(743,286),(9343,29),(210943,29),(1048447,104)]) else none
private def state2 : State := follow initial [383,743,8191,9343,131071]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2203 then (quote s 262111 12 524286 2 0 [(383,60),(743,37),(8191,53),(131071,14)]) else 
  if tag=2185 then (quote s 0 4 0 2 0 [(383,27),(8191,40),(131071,10),(190207,7),(524287,40)]) else none
private def state3 : State := follow initial [383,743,8191,11887,23773]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=722 then (quote s 524287 2 0 4 0 [(73,17),(103,17),(383,20),(8191,30),(23773,11)]) else none
private def state4 : State := follow initial [383,743,8191]
private def pick4 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3849 then (quote s 98047 4 131070 2 0 [(73,21),(103,15),(743,17)]) else 
  if tag=2285 then (quote s 149503 2 524286 2 0 [(73,7),(103,15),(8191,12),(11887,9)]) else 
  if tag=2996 then (quote s 0 4 524286 2 0 [(383,11),(743,8),(8191,40)]) else 
  if tag=2947 then (quote s 210943 4 524286 2 0 [(73,17),(103,17),(8191,32),(11887,22)]) else 
  if tag=3732 then (quote s 0 4 524286 16 0 [(103,263),(8191,211),(11887,146)]) else 
  if tag=296 then (quote s 0 4 524286 2 0 [(103,35),(383,5),(8191,28),(11887,20)]) else 
  if tag=2542 then (quote s 210943 4 524286 2 0 [(8191,40),(11887,28)]) else 
  if tag=88 then (quote s 0 4 524286 2 0 [(8191,37),(11887,26)]) else none
private def state5 : State := follow initial [383,823,3967,7933,131071]
private def state6 : State := follow initial [383,823,3967,7933]
private def state7 : State := follow initial [383,823,3967,8191,98047]
private def state8 : State := follow initial [383,823,3967,8191,120157,524287,1048447]
private def pick8 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15953 then (quote s 12581357 4 0 2 16 [(383,27),(3967,14),(120157,14),(524287,41)]) else 
  if tag=9532 then (quote s 0 12 0 2 37 [(383,101),(120157,74),(524287,151)]) else none
private def state9 : State := follow initial [383,823,3967,8191,120157]
private def state10 : State := follow initial [383,823,3967,8191,126943,524287,786431]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1092 then (quote s 16248703 2 0 2 0 [(73,10),(383,15),(524287,22)]) else 
  if tag=3004 then (quote s 0 4 0 2 0 [(73,23),(383,35),(524287,52)]) else none
private def state11 : State := follow initial [383,823,3967,8191,126943,524287,1048447,1568767]
private def state12 : State := follow initial [383,823,3967,8191,126943,524287,1048447,1685503,2096893]
private def pick12 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3738 then (quote s 16777183 4 0 2 15 [(73,33),(383,50),(126943,12),(1685503,8)]) else none
private def state13 : State := follow initial [383,823,3967,8191,126943,524287,1048447]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1347 then (quote s 10113023 4 0 2 12 [(73,22),(383,33),(823,8),(126943,51)]) else 
  if tag=3769 then (quote s 7157503 2 0 4 21 [(73,11),(383,17),(126943,25),(524287,25),(1685503,21)]) else 
  if tag=2714 then (quote s 7157503 2 0 2 11 [(73,5),(383,7),(823,8),(126943,11),(524287,11),(2096893,7)]) else none
private def state14 : State := follow initial [383,823,3967,8191,126943,524287]
private def state15 : State := follow initial [383,823,3967,8191,126943]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3823 then (quote s 10113023 4 0 2 11 [(73,20),(383,30),(823,7),(126943,46)]) else none
private def state16 : State := follow initial [383,823,3967,8191,131071,262111,1685503,519962623]
private def state17 : State := follow initial [383,823,3967,8191,131071,262111,2031103,16248823]
private def state18 : State := follow initial [383,823,3967,8191,131071,262111]
private def pick18 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=355 then (quote s 10113023 2 0 16 68 [(73,84),(383,129),(823,36),(3967,65),(4194271,96)]) else 
  if tag=1424 then (quote s 0 4 0 2 0 [(73,26),(383,40),(4194271,30)]) else none
private def state19 : State := follow initial [383,823,3967,8191,131071,524287,720947]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3847 then (quote s 4194271 4 0 2 0 [(383,17),(131071,7),(524287,25),(720947,36),(2031103,26)]) else 
  if tag=3943 then (quote s 16777183 4 0 2 0 [(383,34),(4194271,26),(11535151,37)]) else 
  if tag=1080 then (quote s 0 4 0 2 0 [(383,32),(524287,47),(4194271,24)]) else none
private def state20 : State := follow initial [383,823,3967,8191,131071,524287,786431,1048447,4194271]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=270 then (quote s 38553993343 2 0 2 0 [(823,7),(786431,7),(1048447,15),(4194271,15),(74135293,14)]) else none
private def state21 : State := follow initial [383,823,3967,8191,131071,524287,786431,1048573,4194271,33554167,200777791]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3914 then (quote s 1073733343 2 2147483646 2 0 [(1048573,11),(200777791,15)]) else 
  if tag=2910 then (quote s 0 4 2147483646 16 0 [(73,75),(823,75),(3967,75),(1048573,199),(200777791,266)]) else none
private def state22 : State := follow initial [383,823,3967,8191,131071,524287,786431,1048573,4194271,33554167,229637851]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2678 then (quote s 1073733343 2 2147483646 16 0 [(383,38),(8191,38),(1048573,112),(459275701,66)]) else 
  if tag=2689 then (quote s 2147483647 2 0 2 0 [(383,10),(8191,10),(459275701,17),(519962623,15)]) else none
private def state23 : State := follow initial [383,823,3967,8191,131071,524287,786431,1048573,4194271]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1039 then (quote s 519962623 2 2147483646 2 0 [(1048573,8),(33554167,15),(492167167,16)]) else 
  if tag=2445 then (quote s 0 4 2147483646 2 0 [(383,8),(8191,8),(1048573,22),(33554167,43),(519962623,11)]) else none
private def state24 : State := follow initial [383,823,3967,8191,131071,524287,786431,1568767,2031103]
private def state25 : State := follow initial [383,823,3967,8191,131071,524287,786431,1685503,2031103,16248823]
private def state26 : State := follow initial [383,823,3967,8191,131071,524287,786431]
private def pick26 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3897 then (quote s 16777183 2 0 2 0 [(73,15),(383,23),(131071,9)]) else 
  if tag=3916 then (quote s 7157503 2 0 2 0 [(73,15),(383,23),(131071,9)]) else 
  if tag=3545 then (quote s 6529681 4 0 2 0 [(73,24),(524287,54),(1568767,18),(4194271,27)]) else 
  if tag=3112 then (quote s 7157503 4 0 2 0 [(73,21),(383,32),(524287,48),(4194271,24)]) else 
  if tag=376 then (quote s 7157503 4 0 2 0 [(73,17),(383,26),(524287,38),(2031103,40),(4194271,19)]) else 
  if tag=611 then (quote s 0 4 0 2 0 [(73,39),(383,58),(131071,22)]) else none
private def state27 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,1685503,519962623,612366631]
private def state28 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,1685503,519962623,984333751]
private def pick28 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2514 then (quote s 4159700983 2 0 2 12 [(383,7),(131071,6),(1048447,16),(1048573,9),(984333751,6)]) else 
  if tag=3956 then (quote s 6442432511 12 0 2 92 [(383,69),(131071,58),(1048447,180),(1048573,16),(984333751,46)]) else 
  if tag=510 then (quote s 25699532863 2 0 2 22 [(383,6),(131071,15),(1048447,8)]) else none
private def state29 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,1685503]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1953 then (quote s 2147483647 4 0 2 33 [(73,5),(383,14),(131071,6),(1048447,18),(1048573,11),(1685503,27),(519962623,37)]) else 
  if tag=2290 then (quote s 3873285893 2 0 2 6 [(73,6),(383,7),(1048447,12),(1685503,5),(519962623,24)]) else 
  if tag=846 then (quote s 3873285893 2 0 16 72 [(73,34),(383,52),(131071,34),(1048447,101),(1048573,64),(1685503,41),(519962623,207)]) else 
  if tag=3991 then (quote s 4159700983 2 0 2 9 [(73,7),(383,13),(131071,6),(1048447,18),(1685503,7)]) else none
private def state30 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,2031103,16248823,25100287]
private def state31 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,2031103,16248823,38273023,67108351,536866807]
private def state32 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,2031103,16248823]
private def state33 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,2031103,25100287]
private def state34 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,2096893]
private def pick34 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2700 then (quote s 39178091 2 0 16 96 [(73,62),(383,53),(823,74),(3967,67),(131071,159)]) else 
  if tag=1946 then (quote s 1204813751 2 2147483646 2 7 [(823,6),(1048573,13),(2096893,5),(50200573,5)]) else none
private def state35 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573,4194271]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1185 then (quote s 10113023 4 0 2 21 [(73,24),(383,36),(823,11),(3967,16),(4194271,27)]) else 
  if tag=3665 then (quote s 10113023 4 0 256 3517 [(823,1388),(3967,3385),(4194271,5013),(7157503,3070)]) else 
  if tag=718 then (quote s 0 4 0 2 0 [(73,29),(383,45),(4194271,34)]) else 
  if tag=1054 then (quote s 33554167 2 0 2 0 [(73,24),(25100287,18)]) else 
  if tag=634 then (quote s 33554167 2 0 2 0 [(73,24),(25100287,18)]) else none
private def state36 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1048573]
private def state37 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,1685503,4194271,16777183,50200543]
private def state38 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,1685503,4194271,33554167]
private def state39 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,1685503]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=468 then (quote s 16777183 2 0 2 11 [(73,14),(3967,11),(131071,8),(1568767,10)]) else 
  if tag=1110 then (quote s 16777183 4 0 2 0 [(73,47),(131071,27),(1568767,36)]) else 
  if tag=522 then (quote s 16777183 4 0 2 0 [(73,34),(131071,20),(1568767,26),(10113017,33)]) else 
  if tag=1047 then (quote s 0 4 0 2 28 [(73,33),(3967,23),(131071,19),(1568767,25),(1685503,7),(16777183,7)]) else none
private def state40 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,2031103,4194271,16248823,16777183]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3311 then (quote s 402603647 2 2147483646 2 6 [(73,14),(823,14),(33554167,13),(50200543,6)]) else none
private def state41 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,2031103]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2391 then (quote s 0 2 0 2 0 [(73,12),(131071,7),(524287,27),(1568767,9)]) else 
  if tag=1428 then (quote s 0 12 0 2 0 [(73,87),(131071,50),(524287,198),(1568767,66)]) else none
private def state42 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767,2096893,4194271]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2532 then (quote s 33554167 2 0 4 16 [(73,43),(823,14),(3967,13),(1568767,33)]) else 
  if tag=825 then (quote s 0 4 0 2 20 [(73,50),(823,15),(3967,15),(1568767,38),(33554167,5)]) else 
  if tag=1191 then (quote s 602406527 2 2147483646 2 8 [(73,9),(524287,10),(1568767,7),(33554167,13)]) else none
private def state43 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1568767]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3811 then (quote s 12581357 2 0 2 8 [(73,10),(3967,8),(131071,6),(524287,22),(1568767,8)]) else 
  if tag=1077 then (quote s 12581357 4 0 16 0 [(73,213),(131071,122),(524287,485),(1568767,162),(6529681,39)]) else 
  if tag=3031 then (quote s 0 2 0 4 0 [(73,23),(131071,13),(524287,51),(1568767,17)]) else none
private def state44 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1685503,2031103,4194271,16248823]
private def state45 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1685503,2031103,4194271]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1957 then (quote s 16777183 12 0 16 215 [(73,885),(383,1349),(1048447,43),(1685503,205),(4194271,1009)]) else none
private def state46 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1685503,2031103]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3264 then (quote s 10113017 4 0 16 34 [(73,144),(383,220),(131071,82),(524287,328),(1685503,34),(2031103,339)]) else 
  if tag=2704 then (quote s 16248823 12 0 2 0 [(73,74),(383,113),(131071,43),(524287,169)]) else 
  if tag=807 then (quote s 16248823 12 0 2 0 [(73,62),(383,94),(131071,36),(524287,141),(10113017,59)]) else 
  if tag=1360 then (quote s 16777183 2 0 4 0 [(73,31),(383,47),(131071,18)]) else 
  if tag=2852 then (quote s 16777183 2 0 2 0 [(73,13),(383,19),(131071,8),(10113017,12)]) else 
  if tag=104 then (quote s 0 12 0 2 0 [(73,122),(383,186),(131071,70)]) else 
  if tag=1133 then (quote s 0 4 0 256 0 [(73,3927),(383,5987),(131071,2240),(10113017,3715)]) else none
private def state47 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1685503,2096893,4194271]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3726 then (quote s 24373247 12 0 16 306 [(73,828),(383,1263),(3967,171),(1685503,196),(4194271,945)]) else 
  if tag=622 then (quote s 25100287 4 0 2 17 [(73,46),(383,5),(3967,8),(1685503,9),(4194271,53),(16777183,9)]) else 
  if tag=3493 then (quote s 0 4 0 4 40 [(1685503,23),(16777183,25),(25100287,99),(37067647,68)]) else none
private def state48 : State := follow initial [383,823,3967,8191,131071,524287,1048447,1685503]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3872 then (quote s 12581357 2 0 2 7 [(73,9),(383,14),(3967,7),(131071,5),(524287,20)]) else 
  if tag=1800 then (quote s 0 4 0 2 0 [(73,20),(383,31),(131071,12),(524287,45),(10113017,19)]) else 
  if tag=1421 then (quote s 0 2 0 4 0 [(73,19),(383,29),(131071,11),(524287,43)]) else none
private def state49 : State := follow initial [383,823,3967,8191,131071,524287,1048447,2031103,2096893,4194271]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3491 then (quote s 16777183 2 0 2 6 [(73,13),(383,19),(823,6),(4194271,14)]) else 
  if tag=2958 then (quote s 16777183 4 0 2 0 [(73,31),(383,47),(4194271,36)]) else 
  if tag=889 then (quote s 16777183 4 0 2 0 [(73,29),(383,44),(4194271,33)]) else 
  if tag=3766 then (quote s 16777183 4 0 2 14 [(73,30),(383,46),(823,14),(4194271,34)]) else 
  if tag=2169 then (quote s 0 4 0 2 15 [(73,30),(383,45),(823,13),(4194271,34),(16777183,6)]) else 
  if tag=3222 then (quote s 0 12 0 2 0 [(73,111),(383,169),(823,5),(4194271,127)]) else 
  if tag=3755 then (quote s 30260063 2 0 2 6 [(73,19),(823,6),(4194271,22)]) else none
private def state50 : State := follow initial [383,823,3967,8191,131071,524287,1048447,2031103]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12335 then (quote s 4194271 4 0 2 30 [(73,20),(383,24),(823,15),(131071,5),(524287,19),(1048447,19),(2031103,19)]) else 
  if tag=2061 then (quote s 12581357 2 0 2 0 [(73,8),(383,11),(131071,5),(524287,17),(2031103,17)]) else 
  if tag=1718 then (quote s 0 4 0 2 0 [(73,16),(383,24),(131071,9),(524287,36),(2031103,37)]) else 
  if tag=3875 then (quote s 0 4 0 2 0 [(73,15),(383,23),(131071,9),(524287,35),(2031103,36)]) else 
  if tag=5651 then (quote s 0 4 0 2 0 [(73,28),(383,34),(524287,26),(2031103,27),(4194271,13)]) else 
  if tag=5864 then (quote s 0 4 0 4 0 [(73,75),(383,114),(131071,43),(3145721,15)]) else none
private def state51 : State := follow initial [383,823,3967,8191,131071,524287,1048573,1568767,1685503,4194271,33554167,38273023,50200543]
private def state52 : State := follow initial [383,823,3967,8191,131071,524287,1048573,1568767,1685503,4194271]
private def state53 : State := follow initial [383,823,3967,8191,131071,524287,1048573,1568767,2031103]
private def state54 : State := follow initial [383,823,3967,8191,131071,524287,1048573,1685503,2031103,4194271,10113017]
private def pick54 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2531 then (quote s 1073733343 4 2147483646 2 0 [(1048573,21),(10113017,18),(200777791,28)]) else 
  if tag=1781 then (quote s 612366631 4 2147483646 2 0 [(73,8),(1048573,17),(16248823,8),(33554167,34),(200777791,23)]) else none
private def state55 : State := follow initial [383,823,3967,8191,131071,524287,1048573,1685503,2031103,4194271]
private def pick55 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=734 then (quote s 0 12 0 2 32 [(73,134),(1048573,5),(1685503,32),(4194271,153),(25100287,103)]) else none
private def state56 : State := follow initial [383,823,3967,8191,131071,524287,1048573]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1523 then (quote s 3587657 4 0 2 20 [(73,14),(383,16),(823,19),(3967,13),(8191,5),(131071,50),(1048573,14)]) else 
  if tag=1425 then (quote s 10113017 2 0 4 26 [(73,32),(3967,21),(8191,14),(131071,15),(1568767,20)]) else 
  if tag=2697 then (quote s 10113017 2 0 256 810 [(73,1448),(383,1753),(8191,810),(131071,656),(2031103,2708)]) else 
  if tag=2804 then (quote s 0 4 0 2 0 [(73,47),(131071,27),(1568767,36),(6291437,5)]) else 
  if tag=3394 then (quote s 7157503 12 0 2 0 [(73,74),(383,113),(8191,6),(131071,43),(2031103,174),(6291437,8)]) else 
  if tag=1432 then (quote s 0 4 0 2 0 [(73,34),(131071,20),(1568767,26),(10113017,33)]) else 
  if tag=332 then (quote s 0 12 0 2 0 [(73,62),(383,94),(8191,5),(131071,36),(2031103,146),(10113017,59)]) else none
private def state57 : State := follow initial [383,823,3967,8191,131071,524287]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1789 then (quote s 2031103 2 0 2 12 [(73,7),(383,6),(823,7),(3967,5),(8191,6),(131071,16),(524287,9)]) else 
  if tag=3615 then (quote s 4194271 2 0 4 17 [(73,19),(383,23),(823,26),(3967,21),(524287,18),(2096893,12)]) else 
  if tag=2042 then (quote s 3587657 2 0 16 45 [(73,62),(383,65),(131071,216),(524287,54),(1685503,45),(2031103,56)]) else 
  if tag=1274 then (quote s 10113017 4 0 2 10 [(73,22),(8191,10),(524287,36),(1568767,12),(2031103,37),(4194271,18)]) else 
  if tag=1421 then (quote s 16248823 2 0 2 0 [(73,9),(524287,20),(1568767,7),(4194271,10),(10113017,9)]) else 
  if tag=2628 then (quote s 0 4 0 2 0 [(73,20),(524287,45),(1568767,15),(4194271,23),(10113017,19)]) else none
private def state58 : State := follow initial [383,823,3967,8191,131071]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12169 then (quote s 1568767 2 0 2 5 [(73,5),(383,5),(823,20),(3967,17),(131071,8)]) else 
  if tag=13121 then (quote s 1685503 12 0 2 36 [(73,28),(383,31),(823,23),(3967,124),(131071,60),(1048447,120)]) else 
  if tag=3313 then (quote s 0 2 0 2 0 [(73,16),(1568767,12),(4194271,18)]) else 
  if tag=7301 then (quote s 0 4 0 2 0 [(73,23),(1568767,17),(2031103,52),(4194271,26)]) else 
  if tag=3404 then (quote s 7157503 4 0 2 0 [(73,20),(383,30),(2031103,46),(4194271,23)]) else none
private def state59 : State := follow initial [383,823,3967,8191,149503,524287,1048447,1048573]
private def state60 : State := follow initial [383,823,3967,8191,149503,524287,1048447]
private def state61 : State := follow initial [383,823,3967,8191,149503,524287]
private def state62 : State := follow initial [383,823,3967,8191,149503]
private def state63 : State := follow initial [383,823,3967,8191,262111]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2042 then (quote s 524287 2 0 2 20 [(383,10),(823,10),(3967,8)]) else 
  if tag=323 then (quote s 786431 12 0 2 25 [(73,12),(383,88),(823,82),(3967,68),(524287,131)]) else 
  if tag=66 then (quote s 1048573 12 0 16 283 [(73,128),(383,999),(823,930),(3967,772),(524287,245)]) else none
private def state64 : State := follow initial [383,823,3967,9343,98047]
private def state65 : State := follow initial [383,823,4937,8191]
private def pick65 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2857 then (quote s 0 2 524286 2 0 [(31,10),(73,16),(4937,8),(8191,10)]) else 
  if tag=2930 then (quote s 149503 2 524286 2 0 [(4937,11),(8191,13),(47491,9)]) else 
  if tag=1937 then (quote s 0 2 524286 4 0 [(31,28),(4937,22),(8191,27)]) else none
private def state66 : State := follow initial [383,823,6143,8191,16381,47491]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=13444 then (quote s 524287 4 0 4 0 [(823,63),(6143,67),(47491,69),(131071,25)]) else 
  if tag=23748 then (quote s 0 2 0 2 0 [(823,9),(6143,10),(47491,10),(524287,15)]) else 
  if tag=11786 then (quote s 0 2 0 2 0 [(6143,12),(16381,9),(120157,5),(524287,17),(4194271,9)]) else none
private def state67 : State := follow initial [383,823,6143,8191,16381]
private def pick67 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3026 then (quote s 0 2 0 4 0 [(383,25),(823,23),(6143,25),(131071,10),(524287,37)]) else none
private def state68 : State := follow initial [383,823,6143,8191,24571]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=622 then (quote s 0 2 524286 2 0 [(31,11),(73,19),(8191,11)]) else 
  if tag=3627 then (quote s 0 4 524286 16 0 [(31,213),(73,361),(8191,206),(24571,69)]) else 
  if tag=1467 then (quote s 0 12 524286 4 0 [(823,37),(8191,233),(24571,78),(47491,161),(131071,15)]) else 
  if tag=3171 then (quote s 0 2 524286 2 0 [(31,15),(8191,15),(24571,5)]) else 
  if tag=1787 then (quote s 0 12 524286 2 0 [(823,26),(8191,162),(24571,54),(131071,11)]) else none
private def state69 : State := follow initial [383,823,8191,9343]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4065 then (quote s 39503 12 131070 16 267 [(31,1008),(383,653),(823,68),(9343,36),(16381,57)]) else none
private def state70 : State := follow initial [383,823]
private def pick70 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3966 then (quote s 0 4 131070 2 0 [(73,14),(383,22),(23801,22)]) else 
  if tag=66 then (quote s 0 4 131070 2 0 [(73,21),(383,31),(823,5),(8191,12)]) else 
  if tag=105 then (quote s 786431 2 0 2 0 [(383,10),(823,9),(3967,7),(8191,14),(524287,14)]) else 
  if tag=216 then (quote s 1048573 4 0 2 0 [(383,33),(823,31),(3967,25),(196583,17)]) else 
  if tag=1304 then (quote s 0 4 0 16 0 [(383,188),(3967,145),(8191,281),(524287,281)]) else 
  if tag=3877 then (quote s 0 4 0 2 0 [(823,19),(3967,16),(8191,30),(524287,30)]) else 
  if tag=3073 then (quote s 0 4 0 2 0 [(383,21),(823,20),(3967,16),(8191,31),(524287,31)]) else 
  if tag=2152 then (quote s 0 4 0 2 38 [(383,19),(823,18),(9343,17),(131071,8),(524287,29)]) else none
private def state71 : State := follow initial [383,991,4943,7927,8191]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1412 then (quote s 524287 4 0 2 0 [(8191,63),(79087,26),(131071,16)]) else none
private def state72 : State := follow initial [383,991,6143,7927,8191,9343,16381]
private def pick72 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2565 then (quote s 25161727 4 0 4 0 [(6143,28),(9343,9),(16381,82),(4194271,82),(25100287,55)]) else none
private def state73 : State := follow initial [383,991,6143,7927,8191,13183,16381,24571,524287]
private def state74 : State := follow initial [383,991,6143,7927,8191]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2251 then (quote s 210943 4 524286 2 0 [(8191,43),(24571,15)]) else 
  if tag=1499 then (quote s 210943 2 524286 2 0 [(8191,22),(24571,8)]) else 
  if tag=2935 then (quote s 0 12 524286 2 0 [(383,27),(8191,159),(24571,53),(131071,10)]) else 
  if tag=1812 then (quote s 0 4 0 2 0 [(8191,35),(24571,47),(131071,9),(524287,35)]) else none
private def state75 : State := follow initial [383,991]
private def state76 : State := follow initial [383,1487,1531,8191,13183]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=589 then (quote s 0 2 0 2 0 [(73,13),(16381,15),(4194271,15)]) else none
private def state77 : State := follow initial [383,1531,3061,3967,4943,8191]
private def state78 : State := follow initial [383,1531,3061,3967,6121,6143]
private def state79 : State := follow initial [383,1531,3061,3967,6121,7933,13183,524287]
private def state80 : State := follow initial [383,1531,3061,3967,6121,8191,12241]
private def state81 : State := follow initial [383,1531,3061,3967,6121,8191,13183,262111,524287]
private def state82 : State := follow initial [383,1531,3061,3967,6121,8191,13183]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9581 then (quote s 1048573 2 0 2 7 [(3967,16),(6121,7),(524287,5),(1048447,15)]) else none
private def state83 : State := follow initial [383,1531,3061,3967,6121,8191,16381,79103,131071,524287,12535807,16777183]
private def state84 : State := follow initial [383,1531,3061,3967,6121,8191,16381,79103,131071,524287]
private def pick84 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2828 then (quote s 20250367 4 0 2 0 [(73,39),(16381,44),(79103,19),(131071,22)]) else 
  if tag=1709 then (quote s 33548287 4 0 2 0 [(73,55),(3967,5),(16381,7),(79103,26),(131071,32)]) else 
  if tag=510 then (quote s 0 12 0 2 0 [(79103,105),(131071,127),(37067647,115)]) else none
private def state85 : State := follow initial [383,1531,3061,3967,6121,8191,16381,79103,131071,783487]
private def state86 : State := follow initial [383,1531,3061,3967,6121,8191,16381,90227,131071]
private def state87 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,149503,12535807,16248703]
private def state88 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,149503]
private def state89 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287,12535807,16248703,16777183,67108351]
private def state90 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287,12535807,16248703,30797677,33548287,67108351]
private def state91 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287,12535807,16777183,30797677,33548287]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2233 then (quote s 0 4 0 2 32 [(126943,40),(12535807,26),(30797677,24),(33548287,13)]) else none
private def state92 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287,12535807,16777183]
private def state93 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287,12535807]
private def state94 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,210943,524287]
private def pick94 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3344 then (quote s 16777183 12 0 2 52 [(73,126),(6121,29),(16381,130),(126943,39),(131071,65),(210943,16)]) else 
  if tag=1685 then (quote s 0 4 2147483646 2 0 [(16248703,17),(30797677,36),(75214847,29)]) else none
private def state95 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,240607,524287,3145721]
private def state96 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071,240607]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3574 then (quote s 4194271 12 0 2 13 [(6121,86),(16381,32),(126943,67),(131071,16),(240607,140),(524287,64)]) else 
  if tag=2657 then (quote s 7699423 12 0 2 18 [(6121,122),(16381,46),(126943,94),(524287,91),(4194271,46)]) else 
  if tag=1328 then (quote s 16777183 2 0 2 0 [(16381,16),(131071,8),(2350463,14),(7699423,9)]) else 
  if tag=2049 then (quote s 16777183 12 0 2 0 [(16381,122),(131071,61),(2350463,109),(7699423,67)]) else 
  if tag=872 then (quote s 0 12 0 2 0 [(16381,121),(126943,16),(131071,61),(2350463,108),(7699423,66)]) else 
  if tag=2044 then (quote s 16248703 4 0 2 9 [(16381,25),(126943,9),(524287,49),(4194271,25),(7699423,14)]) else 
  if tag=3314 then (quote s 0 12 0 2 5 [(16381,88),(524287,175),(4194271,88),(7699423,48),(12535807,5)]) else none
private def state97 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943,131071]
private def pick97 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1286 then (quote s 0 2 0 2 0 [(73,7),(6121,19),(16381,7),(126943,15),(4194271,7)]) else none
private def state98 : State := follow initial [383,1531,3061,3967,6121,8191,16381,126943]
private def pick98 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2816 then (quote s 0 2 0 2 15 [(73,6),(103,6),(6121,15),(524287,11)]) else none
private def state99 : State := follow initial [383,1531,3061,3967,6121,8191,16381,131071,149503,210943,524287]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1210 then (quote s 4194271 4 0 2 0 [(16381,18),(131071,9),(524287,35),(2031103,37),(2350463,16)]) else 
  if tag=2864 then (quote s 0 4 0 2 0 [(6121,38),(16381,15),(524287,29),(2031103,30),(4194271,15)]) else none
private def state100 : State := follow initial [383,1531,3061,3967,6121,8191,16381,131071,149503]
private def state101 : State := follow initial [383,1531,3061,3967,6121,8191,16381]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=4204 then (quote s 0 4 524286 256 3289 [(3967,915),(6121,2372),(16381,1438),(210943,735)]) else 
  if tag=13033 then (quote s 0 2 0 4 32 [(73,13),(103,13),(3967,13),(6121,32),(524287,24)]) else 
  if tag=7067 then (quote s 783487 4 0 2 51 [(3967,20),(6121,8),(131071,10),(210943,13),(524287,38)]) else 
  if tag=5536 then (quote s 0 12 0 2 122 [(3967,48),(6121,123),(210943,28),(524287,92)]) else 
  if tag=22426 then (quote s 0 2 0 2 0 [(73,8),(103,8),(3967,7),(6121,18),(524287,14)]) else 
  if tag=18 then (quote s 5062591 4 0 2 0 [(6121,32),(16381,12),(79103,20),(524287,24),(2031103,25)]) else none
private def state102 : State := follow initial [383,1531,3061,3967,6121,8191,23801,95203]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=716 then (quote s 240607 4 524286 256 0 [(73,732),(103,732),(6121,1798),(8191,5372),(95203,1849)]) else 
  if tag=947 then (quote s 210943 2 524286 16 0 [(6121,48),(8191,142),(95203,49)]) else 
  if tag=4012 then (quote s 262111 4 524286 2 0 [(6121,20),(8191,15),(95203,21)]) else 
  if tag=3488 then (quote s 262111 2 524286 4 0 [(6121,18),(8191,14),(95203,19)]) else 
  if tag=2037 then (quote s 524221 4 524286 16 0 [(6121,178),(95203,183),(131071,34)]) else 
  if tag=175 then (quote s 0 12 0 2 0 [(6121,111),(8191,83),(95203,115),(131071,21),(524287,83)]) else none
private def state103 : State := follow initial [383,1531,3061,3967,6121,9343,12241,126943,131071,786431]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2741 then (quote s 0 2 0 2 0 [(12241,10),(126943,12),(131071,6),(1296038287,19)]) else none
private def state104 : State := follow initial [383,1531,3061,3967,6121,9343,12241,126943]
private def state105 : State := follow initial [383,1531,3061,3967,6121,9343,12241,131071,146891]
private def state106 : State := follow initial [383,1531,3061,3967,6121,9343,12241,131071,210943,524287]
private def pick106 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2028 then (quote s 519962623 2 2147483646 2 0 [(12241,11),(1048573,9),(33554167,17)]) else 
  if tag=3449 then (quote s 0 4 2147483646 2 0 [(12241,34),(1048573,25),(519962623,13)]) else none
private def state107 : State := follow initial [383,1531,3061,3967,6121,9343,12241,131071,210943]
private def state108 : State := follow initial [383,1531,3061,3967,6121,9343,12241,131071,391711,524287]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1929 then (quote s 1048573 2 0 2 8 [(3967,21),(9343,6),(131071,11),(524287,6),(783421,7)]) else 
  if tag=2205 then (quote s 2031103 2 0 2 9 [(9343,8),(131071,14),(783421,10),(1048573,5)]) else 
  if tag=1050 then (quote s 0 4 0 2 22 [(103,10),(9343,20),(131071,35),(783421,24),(1048573,12),(2031103,9)]) else none
private def state109 : State := follow initial [383,1531,3061,3967,6121,9343,12241]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3766 then (quote s 0 2 0 4 33 [(3967,13),(9343,14),(12241,17),(210943,10),(524287,25)]) else none
private def state110 : State := follow initial [383,1531,3061,3967,6121,9343,13183]
private def state111 : State := follow initial [383,1531,3061,3967,6121,9887,12241,126943,131071]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1710 then (quote s 0 2 2147483646 2 0 [(1048573,8),(16248703,9),(200555743,11)]) else none
private def state112 : State := follow initial [383,1531,3061,3967,6121,12241,13183,28031,131071]
private def state113 : State := follow initial [383,1531,3061,3967,6121,12241,13183]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4058 then (quote s 0 4 0 2 0 [(3967,15),(28031,16),(391711,37),(524287,28)]) else none
private def state114 : State := follow initial [383,1531,3061,3967,6121]
private def pick114 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10284 then (quote s 79103 4 131070 2 0 [(73,21),(103,15),(3967,25),(8191,12)]) else 
  if tag=444 then (quote s 79103 2 131070 4 0 [(73,19),(103,13),(3967,22)]) else 
  if tag=7100 then (quote s 149503 4 524286 2 0 [(73,16),(103,36),(6121,10),(8191,29)]) else 
  if tag=4993 then (quote s 0 4 524286 2 0 [(6121,15),(8191,44)]) else none
private def state115 : State := follow initial [383,1531,3061,3967,6143,7933]
private def state116 : State := follow initial [383,1531,3061,3967,6143,8191,13183]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3184 then (quote s 16248703 2 0 2 0 [(73,13),(3061,5),(6143,19),(8191,5)]) else 
  if tag=1925 then (quote s 1048573 2 0 2 0 [(3967,14),(6143,18),(1048447,13)]) else 
  if tag=513 then (quote s 24285973 4 0 2 0 [(73,28),(3061,11),(3967,5),(6143,41),(8191,11),(13183,6),(4194271,31)]) else 
  if tag=2447 then (quote s 0 4 0 2 0 [(73,34),(3061,12),(6143,48),(8191,12),(13183,6)]) else 
  if tag=130 then (quote s 2031103 2 0 2 0 [(73,8),(3061,6),(3967,6),(6143,11),(524287,17)]) else 
  if tag=984 then (quote s 0 4 0 2 0 [(73,29),(6143,42),(13183,6),(4194271,32)]) else none
private def state117 : State := follow initial [383,1531,3061,3967,6143,8191,16381,126943,131071,210943,524287,1572607,16248703]
private def state118 : State := follow initial [383,1531,3061,3967,6143,8191,16381,126943,131071,240607,524287,1048573]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=81 then (quote s 16248703 2 0 2 0 [(6143,19),(16381,14),(131071,7),(7699423,8)]) else 
  if tag=3956 then (quote s 0 4 0 2 0 [(6143,47),(16381,36),(131071,18),(7699423,20)]) else none
private def state119 : State := follow initial [383,1531,3061,3967,6143,8191,16381,126943,131071]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1564 then (quote s 0 2 0 2 0 [(103,6),(6143,11),(16381,9),(126943,17),(4194271,9)]) else 
  if tag=1312 then (quote s 0 4 0 2 0 [(73,16),(3061,5),(6143,23),(16381,17),(126943,35),(524287,34),(4194271,17)]) else 
  if tag=999 then (quote s 7699423 2 0 4 0 [(16381,17),(126943,35),(524287,34),(4194271,17)]) else 
  if tag=1578 then (quote s 0 4 0 2 0 [(16381,27),(524287,53),(4194271,27),(7699423,15)]) else none
private def state120 : State := follow initial [383,1531,3061,3967,6143,8191,16381]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1104 then (quote s 0 4 0 2 0 [(103,10),(3061,10),(3967,24),(6143,31),(131071,12),(524287,46)]) else 
  if tag=657 then (quote s 16248823 2 0 4 0 [(6143,42),(16381,31),(4194271,31)]) else 
  if tag=2454 then (quote s 0 2 0 2 0 [(16381,8),(524287,16),(2031103,16),(4194271,8)]) else none
private def state121 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,262111,524287,4194271,16777183]
private def state122 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,262111]
private def state123 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,587711]
private def state124 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,786431,1015423,1048447,1048573,306151423]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1816 then (quote s 2147483647 4 0 2 0 [(103,38),(3061,14),(131071,14),(786431,29),(1048447,40),(1048573,7)]) else 
  if tag=2786 then (quote s 8588877823 2 0 4 0 [(103,29),(3061,29),(131071,29),(1048447,25),(1048573,15)]) else 
  if tag=2285 then (quote s 397850854783 2 0 2 0 [(103,6),(3061,6),(131071,21),(2147483647,6),(137422045183,19)]) else none
private def state125 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,786431,1015423,1048447]
private def state126 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,896927,1015423,1048447]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3173 then (quote s 0 4 0 2 0 [(103,21),(3061,6),(524287,63),(4194271,32)]) else none
private def state127 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,1015423,1048447,1048573,2096893]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2283 then (quote s 0 4 2147483646 2 20 [(1048573,18),(2096893,6),(2522263,19),(33554167,35)]) else none
private def state128 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287,1015423]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=16077 then (quote s 1048573 2 0 2 11 [(103,10),(3061,11),(9343,8),(131071,12),(524287,7),(1015423,7)]) else 
  if tag=13610 then (quote s 2522263 4 0 2 30 [(103,10),(9343,19),(131071,35),(524287,17),(1015423,18),(1048447,12)]) else 
  if tag=8068 then (quote s 2522263 2 0 2 11 [(103,6),(8191,5),(9343,10),(131071,18),(1015423,9),(1048573,6)]) else 
  if tag=473 then (quote s 4194271 2 0 2 13 [(103,9),(9343,9),(1015423,16),(1048447,7),(1048573,10)]) else 
  if tag=14007 then (quote s 3145721 4 0 16 186 [(103,95),(9343,222),(131071,349),(524287,88),(1015423,180),(2096893,59)]) else 
  if tag=7413 then (quote s 0 2 0 2 0 [(103,7),(8191,6),(9343,6),(131071,20),(1015423,10)]) else none
private def state129 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071,524287]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3252 then (quote s 2096893 2 0 2 11 [(103,10),(3061,11),(9343,7),(131071,12),(524287,7)]) else 
  if tag=3576 then (quote s 2522263 2 0 2 0 [(103,7),(8191,6),(9343,6),(131071,20),(524287,5),(1015423,11)]) else 
  if tag=671 then (quote s 2522263 2 0 16 0 [(103,42),(8191,42),(131071,133),(524287,34),(896927,156),(1015423,69)]) else 
  if tag=3329 then (quote s 2522263 2 0 2 11 [(103,5),(9343,9),(131071,17),(1048447,5),(1048573,6)]) else 
  if tag=2502 then (quote s 2350847 2 0 256 1455 [(103,1484),(3061,1484),(9343,1043),(131071,1784),(524287,924)]) else 
  if tag=2599 then (quote s 3587711 2 0 2 8 [(103,7),(7933,5),(9343,6),(131071,22),(1048573,8)]) else 
  if tag=3274 then (quote s 7698631 2 0 2 0 [(103,12),(761567,13),(4194271,19)]) else none
private def state130 : State := follow initial [383,1531,3061,3967,7933,8191,9343,131071]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=447 then (quote s 1015423 2 0 2 0 [(103,6),(3061,6),(8191,25),(131071,7),(896927,8)]) else 
  if tag=3349 then (quote s 0 2 0 2 6 [(103,6),(3061,7),(8191,27),(131071,7)]) else none
private def state131 : State := follow initial [383,1531,3061,3967,7933,8191,9343,210943,262111]
private def state132 : State := follow initial [383,1531,3061,3967,7933,8191,9343]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2679 then (quote s 524287 2 0 2 12 [(3061,5),(7933,10),(8191,9),(9343,6)]) else 
  if tag=3973 then (quote s 524287 12 0 2 121 [(3061,26),(7933,85),(8191,82),(9343,33),(210943,25)]) else 
  if tag=2807 then (quote s 0 4 0 2 34 [(103,5),(3061,9),(7933,25),(8191,24),(9343,14),(524287,24)]) else 
  if tag=3156 then (quote s 1015423 4 0 2 20 [(3061,8),(8191,39),(9343,6),(210943,13),(524287,39)]) else 
  if tag=176 then (quote s 786431 4 0 2 22 [(103,8),(3061,9),(7933,36),(9343,20),(524287,35)]) else 
  if tag=2583 then (quote s 896927 4 0 2 10 [(103,10),(3061,11),(7933,47),(9343,7),(524287,46)]) else none
private def state133 : State := follow initial [383,1531,3061,3967,7933,8191,9887,131071]
private def pick133 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3639 then (quote s 0 2 0 2 0 [(73,7),(7933,15),(8191,14),(524287,14)]) else none
private def state134 : State := follow initial [383,1531,3061,3967,7933,8191,13183]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8386 then (quote s 149503 2 524286 2 9 [(8191,17),(13183,6),(63463,5)]) else 
  if tag=16351 then (quote s 149503 2 524286 2 12 [(7933,9),(8191,15),(13183,6)]) else 
  if tag=12687 then (quote s 262111 2 524286 16 113 [(8191,52),(13183,57),(63463,53)]) else 
  if tag=4351 then (quote s 0 12 0 2 0 [(7933,104),(8191,101),(28031,59),(524287,101)]) else 
  if tag=3304 then (quote s 190391 2 524286 2 9 [(7933,5),(8191,18),(13183,7)]) else 
  if tag=4952 then (quote s 380777 4 524286 4 54 [(3061,13),(8191,38),(131071,10)]) else 
  if tag=10114 then (quote s 380777 4 524286 2 23 [(3061,6),(262111,32)]) else 
  if tag=4654 then (quote s 316391 4 524286 16 203 [(3061,40),(63463,87),(262111,210)]) else none
private def state135 : State := follow initial [383,1531,3061,3967,7933,8191,16381]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3699 then (quote s 0 2 524286 2 8 [(73,19),(103,14),(7933,8)]) else 
  if tag=3868 then (quote s 0 2 524286 16 65 [(103,185),(16381,41),(63463,38)]) else none
private def state136 : State := follow initial [383,1531,3061,3967,8191,9343,13183]
private def state137 : State := follow initial [383,1531,3061,3967]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=21674 then (quote s 24571 4 131070 2 0 [(73,21),(103,15),(3967,25),(8191,12)]) else 
  if tag=29300 then (quote s 149503 4 524286 16 0 [(73,40),(7933,91),(8191,349)]) else 
  if tag=20921 then (quote s 149503 4 524286 2 0 [(73,17),(103,39),(8191,31),(24571,11)]) else 
  if tag=27097 then (quote s 210943 12 524286 2 0 [(73,64),(103,66),(3061,7),(8191,119),(24571,40),(131071,8)]) else 
  if tag=29239 then (quote s 0 12 524286 2 0 [(103,127),(3061,6),(8191,102),(24571,34)]) else 
  if tag=31491 then (quote s 210943 4 524286 2 0 [(8191,53),(24571,18)]) else 
  if tag=10258 then (quote s 0 4 524286 2 0 [(8191,48),(24571,16)]) else 
  if tag=32620 then (quote s 0 4 524286 2 0 [(3967,6),(8191,46),(24571,16)]) else none
private def state138 : State := follow initial [383,1531,3061,4943,6121,8191,9343,79087,131071,253951]
private def state139 : State := follow initial [383,1531,3061,4943,6121,8191,9343,79087,131071]
private def state140 : State := follow initial [383,1531,3061,4943,6121,8191,9343,79087]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=387 then (quote s 0 12 0 16 0 [(6121,1023),(8191,765),(79087,317),(253951,99),(524287,765)]) else 
  if tag=1957 then (quote s 0 4 0 2 0 [(8191,24),(79087,10),(379501,33),(524287,24)]) else 
  if tag=3641 then (quote s 783487 4 0 2 0 [(8191,43),(79087,18),(524287,43)]) else none
private def state141 : State := follow initial [383,1531,3061,4943,6121,8191,9343]
private def pick141 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13654 then (quote s 253951 2 524286 2 0 [(31,5),(6121,7),(8191,17)]) else 
  if tag=2803 then (quote s 262111 2 524286 16 0 [(31,54),(6121,93),(8191,53)]) else 
  if tag=1490 then (quote s 0 4 0 2 0 [(6121,39),(8191,29),(524287,29)]) else 
  if tag=4679 then (quote s 507901 4 524286 2 0 [(6121,23),(8191,17),(131071,5)]) else 
  if tag=14447 then (quote s 0 12 524286 16 0 [(6121,373),(253951,576),(262111,558)]) else none
private def state142 : State := follow initial [383,1531,3061,4943,6121,8191,12241,24481,131071,524287,1048447]
private def state143 : State := follow initial [383,1531,3061,4943,6121,8191,12241,24481]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=918 then (quote s 4194271 2 0 2 0 [(31,10),(73,11),(4943,13),(24481,11),(131071,7),(524287,8)]) else 
  if tag=3979 then (quote s 1048573 4 0 2 0 [(73,26),(4943,20),(24481,21),(253951,32),(524287,16)]) else none
private def state144 : State := follow initial [383,1531,3061,4943,6121,8191,12241,63487,79087,131071,149503]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1626 then (quote s 524287 12 0 2 0 [(8191,118),(79087,49),(131071,30),(391711,158)]) else 
  if tag=2986 then (quote s 0 12 0 2 0 [(8191,120),(12241,81),(79087,50),(131071,30),(524287,120)]) else none
private def state145 : State := follow initial [383,1531,3061,4943,6121,8191,12241,63487,79087]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3359 then (quote s 149503 4 524286 2 0 [(8191,38),(12241,25)]) else 
  if tag=2221 then (quote s 262111 12 524286 2 0 [(8191,40),(12241,105),(79087,17)]) else none
private def state146 : State := follow initial [383,1531,3061,4943,6121,8191,12241,79087,97927]
private def pick146 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1277 then (quote s 149503 4 524286 2 0 [(31,31),(8191,30)]) else 
  if tag=2344 then (quote s 0 4 0 2 0 [(8191,43),(79087,18),(131071,11),(524287,43)]) else none
private def state147 : State := follow initial [383,1531,3061,4943,6121,8191,12241]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3327 then (quote s 149503 2 524286 2 0 [(8191,18),(12241,12)]) else 
  if tag=1481 then (quote s 149503 4 524286 256 0 [(31,4134),(8191,4005),(12241,2680)]) else 
  if tag=1713 then (quote s 0 4 524286 2 0 [(31,28),(8191,27),(12241,18)]) else 
  if tag=2526 then (quote s 149503 2 524286 2 0 [(31,15),(8191,15)]) else 
  if tag=1007 then (quote s 0 2 524286 2 0 [(31,14),(8191,14),(12241,9)]) else 
  if tag=3108 then (quote s 253951 4 524286 2 0 [(31,6),(8191,40),(12241,27),(79087,5)]) else 
  if tag=3933 then (quote s 0 4 524286 2 0 [(31,38),(8191,37)]) else 
  if tag=1648 then (quote s 0 12 524286 4 0 [(12241,223),(131071,21),(262111,167)]) else 
  if tag=1960 then (quote s 262111 12 524286 2 0 [(8191,36),(12241,96),(79087,15),(131071,9),(253951,74)]) else none
private def state148 : State := follow initial [383,1531,3061,4943,6121]
private def state149 : State := follow initial [383,1531,3061,6121,6143,8191,9343,16381]
private def pick149 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3233 then (quote s 7698631 4 0 2 0 [(103,7),(6121,30),(6143,15),(16381,12),(253951,46)]) else none
private def state150 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571,63487]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1784 then (quote s 524287 4 0 2 0 [(6121,36),(8191,27),(24571,36)]) else 
  if tag=3834 then (quote s 783487 12 0 2 0 [(103,11),(6121,10),(8191,113),(9343,8),(24571,151),(524287,113)]) else none
private def state151 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571,131071,210943,253951,262111]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3723 then (quote s 4194271 2 0 2 0 [(6121,13),(253951,20),(524287,10)]) else 
  if tag=1145 then (quote s 0 4 0 2 0 [(6121,33),(253951,50),(524287,25),(4194271,13)]) else 
  if tag=520 then (quote s 77004334591 2 0 4 0 [(6121,26),(24571,37),(262111,17),(507901,40)]) else none
private def state152 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571,131071,210943,262111,379501]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2076 then (quote s 524287 12 0 2 0 [(24571,159),(131071,30),(379501,165)]) else none
private def state153 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571,131071,210943]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3722 then (quote s 524287 2 0 2 0 [(6121,15),(8191,11),(24571,15)]) else 
  if tag=5541 then (quote s 524287 12 0 2 0 [(6121,128),(8191,96),(24571,127),(131071,24),(253951,13)]) else 
  if tag=1854 then (quote s 524287 4 0 2 0 [(8191,25),(24571,33),(131071,7),(379501,34)]) else 
  if tag=9589 then (quote s 0 12 0 2 0 [(31,29),(6121,115),(8191,86),(24571,115),(131071,22),(524287,86)]) else 
  if tag=12320 then (quote s 759001 4 0 4 0 [(8191,69),(24571,91),(131071,18),(524287,69)]) else 
  if tag=1698 then (quote s 786271 12 0 2 0 [(6121,16),(8191,192),(131071,48),(524287,192)]) else 
  if tag=5034 then (quote s 786271 4 0 2 0 [(8191,56),(131071,14),(253951,8),(524287,56)]) else 
  if tag=11423 then (quote s 786271 4 0 2 0 [(8191,41),(131071,11),(524287,41),(759001,29)]) else 
  if tag=2574 then (quote s 1048573 2 0 2 0 [(131071,8),(759001,22),(1048447,16)]) else 
  if tag=11437 then (quote s 0 4 0 2 0 [(131071,20),(759001,54),(1048447,39)]) else none
private def state154 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571,131071,253951]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3420 then (quote s 524287 2 0 2 0 [(6121,17),(8191,13),(24571,17)]) else 
  if tag=1653 then (quote s 0 4 0 2 0 [(6121,36),(8191,27),(24571,36),(131071,7),(524287,27)]) else 
  if tag=100 then (quote s 783487 4 0 2 0 [(8191,33),(24571,43),(131071,9),(524287,33)]) else 
  if tag=494 then (quote s 0 4 0 2 0 [(8191,37),(24571,50),(131071,10),(524287,37)]) else none
private def state155 : State := follow initial [383,1531,3061,6121,6143,8191,9343,24571]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1341 then (quote s 408703 4 524286 2 0 [(31,6),(6121,22),(8191,16),(24571,22)]) else 
  if tag=3050 then (quote s 262111 2 524286 16 0 [(31,51),(6121,83),(8191,49),(24571,65)]) else 
  if tag=2396 then (quote s 262111 4 524286 2 0 [(6121,16),(8191,12),(24571,16),(253951,24)]) else 
  if tag=2546 then (quote s 408703 2 524286 2 0 [(6121,8),(24571,8),(262111,12)]) else 
  if tag=3509 then (quote s 507901 4 524286 2 0 [(6121,21),(8191,15),(24571,20)]) else 
  if tag=315 then (quote s 507901 12 524286 4 0 [(6121,114),(24571,114),(253951,11),(262111,171)]) else 
  if tag=3687 then (quote s 0 4 524286 2 0 [(24571,16),(262111,24),(379501,16)]) else 
  if tag=2634 then (quote s 0 4 524286 2 0 [(6121,16),(24571,16),(262111,23)]) else 
  if tag=3434 then (quote s 0 2 0 2 0 [(31,5),(6121,18),(24571,18),(524287,14)]) else 
  if tag=3167 then (quote s 524221 12 524286 2 0 [(24571,63),(379501,65)]) else 
  if tag=871 then (quote s 0 2 0 2 0 [(8191,11),(24571,15),(379501,15),(524287,11)]) else 
  if tag=2011 then (quote s 0 2 0 2 0 [(6121,15),(8191,11),(24571,15),(524287,11)]) else 
  if tag=163 then (quote s 0 12 524286 2 0 [(31,18),(6121,68),(24571,68)]) else 
  if tag=1631 then (quote s 524221 4 524286 2 0 [(6121,22),(24571,22)]) else 
  if tag=3420 then (quote s 0 4 0 2 0 [(24571,41),(131071,8),(379501,43),(524287,31)]) else 
  if tag=3933 then (quote s 0 4 0 2 0 [(31,11),(6121,43),(24571,42),(131071,8),(524287,32)]) else 
  if tag=377 then (quote s 0 2 0 16 0 [(6121,119),(8191,89),(24571,119),(524287,89)]) else 
  if tag=4031 then (quote s 0 4 0 2 0 [(24571,33),(379501,34),(524287,25)]) else 
  if tag=3766 then (quote s 0 4 0 16 0 [(103,34),(9343,34),(131071,123),(524287,490),(759001,339)]) else none
private def state156 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,391711,1572607,4194271,8126431]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3765 then (quote s 2147483647 2 0 2 0 [(73,5),(8191,5),(13183,5),(1572607,16),(260045791,25)]) else 
  if tag=3638 then (quote s 0 2 0 2 0 [(73,14),(1572607,11),(33554167,14),(260045791,17)]) else none
private def state157 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,391711]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=352 then (quote s 4194271 4 0 16 0 [(73,155),(13183,35),(131071,87),(253951,715)]) else none
private def state158 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,507901,1048447,1572607]
private def state159 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447,1572607]
private def state160 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447,2096893,8126431,16252861]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3117 then (quote s 0 2 0 2 0 [(73,7),(6143,10),(12241,10),(131071,10),(2096893,7)]) else 
  if tag=2580 then (quote s 0 2 2147483646 16 0 [(73,82),(12241,125),(524287,82)]) else none
private def state161 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447,2096893,8126431,16777183,30795487,61590973]
private def state162 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447,2096893,8126431,16777183]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=57 then (quote s 0 12 2147483646 2 0 [(12241,78),(13183,11),(65011447,55),(67108351,213)]) else 
  if tag=1117 then (quote s 266286891007 12 0 2 0 [(13183,16),(8126431,175),(16777183,11),(25161727,9),(67108351,85),(51342474751,114)]) else none
private def state163 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447,2096893,8126431]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2891 then (quote s 38273023 4 0 2 0 [(6143,26),(12241,26),(131071,39),(8126431,40)]) else 
  if tag=3887 then (quote s 65011447 4 0 2 0 [(6143,32),(12241,32),(131071,47),(8126431,13)]) else 
  if tag=314 then (quote s 65011447 4 0 2 0 [(6143,33),(12241,33),(131071,49),(8126431,13)]) else none
private def state164 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048447]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=827 then (quote s 4194271 2 0 4 0 [(73,12),(6143,18),(253951,55),(524287,27)]) else 
  if tag=5089 then (quote s 25161727 2 0 16 0 [(73,136),(6143,52),(12241,52),(13183,33),(131071,78),(253951,160)]) else 
  if tag=1748 then (quote s 8126431 4 0 2 0 [(73,18),(6143,27),(12241,7),(13183,5),(253951,21),(524287,40),(4194271,20)]) else 
  if tag=4285 then (quote s 16777183 2 0 2 0 [(73,12),(6143,18),(12241,5),(4194271,14),(8126431,7)]) else 
  if tag=1807 then (quote s 32505727 2 0 2 0 [(73,23),(6143,9),(12241,9),(131071,13)]) else 
  if tag=12281 then (quote s 0 4 0 2 0 [(73,44),(12241,16),(13183,7),(131071,23),(253951,48)]) else 
  if tag=15505 then (quote s 16777183 4 0 2 0 [(73,30),(6143,43),(12241,11),(13183,6),(4194271,32)]) else 
  if tag=15601 then (quote s 0 4 0 2 0 [(73,29),(6143,42),(12241,11),(13183,6),(4194271,32),(8126431,17)]) else 
  if tag=8577 then (quote s 32505727 2 0 2 0 [(6143,10),(12241,10),(131071,14),(30795487,16)]) else 
  if tag=5559 then (quote s 0 4 0 2 0 [(73,54),(6143,21),(12241,21),(131071,31)]) else 
  if tag=7939 then (quote s 0 12 0 2 0 [(73,115),(6143,158),(12241,40),(13183,15),(4194271,119)]) else 
  if tag=14583 then (quote s 0 4 0 2 0 [(6143,23),(12241,24),(131071,35),(30795487,38)]) else none
private def state165 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1048573]
private def pick165 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=555 then (quote s 8126431 2 0 2 0 [(73,9),(6143,14),(253951,11),(4194271,10)]) else 
  if tag=2459 then (quote s 0 12 0 2 0 [(73,76),(6143,106),(12241,27),(13183,11),(4194271,79),(8126431,163)]) else none
private def state166 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,253951,524287,1566847]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1622 then (quote s 8126431 2 0 2 0 [(73,11),(131071,6),(253951,13),(524287,24)]) else 
  if tag=724 then (quote s 0 2 0 2 0 [(73,6),(6143,8),(253951,25),(524287,12),(4194271,6)]) else 
  if tag=2533 then (quote s 16252861 4 0 16 0 [(73,251),(13183,45),(131071,136),(524287,543),(8126431,141)]) else none
private def state167 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,262111]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4908 then (quote s 8126401 12 0 16 0 [(31,407),(73,961),(6143,1462),(13183,297),(131071,548)]) else 
  if tag=4474 then (quote s 8126401 2 0 2 0 [(31,8),(73,20),(12241,8),(13183,8),(131071,12)]) else 
  if tag=545 then (quote s 4194271 4 0 2 0 [(31,38),(73,16),(13183,6),(131071,37),(524287,37)]) else 
  if tag=7071 then (quote s 0 12 0 2 0 [(73,91),(6143,125),(13183,12),(758941,33),(4194271,94)]) else 
  if tag=1134 then (quote s 16777183 12 0 2 0 [(73,102),(6143,141),(13183,14),(758941,37),(4194271,106)]) else 
  if tag=7431 then (quote s 16777183 2 0 2 0 [(31,10),(73,15),(13183,6),(524287,8),(4194271,17)]) else 
  if tag=6216 then (quote s 25161727 12 0 2 0 [(73,135),(6143,47),(13183,17),(758941,49),(4194271,140)]) else 
  if tag=13911 then (quote s 0 4 0 2 0 [(73,43),(12241,16),(13183,7),(4194271,46)]) else 
  if tag=9791 then (quote s 0 2 0 2 0 [(31,7),(73,19),(13183,7),(4194271,21)]) else none
private def state168 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,761731]
private def state169 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,783421,1048447,1572607,6267367]
private def pick169 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3759 then (quote s 67108351 4 0 2 0 [(31,33),(73,19),(1572607,19),(6267367,43)]) else none
private def state170 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,783421,1048447,2096893,4194271]
private def state171 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,783421,1048447,2096893,6267367]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2089 then (quote s 25161727 12 0 2 0 [(31,101),(73,128),(6143,49),(13183,40),(131071,73),(524287,51),(2096893,5),(6267367,25)]) else 
  if tag=1428 then (quote s 0 4 2147483646 2 0 [(31,34),(2096893,9),(6267367,43),(61590973,18),(67108351,17)]) else none
private def state172 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,783421,1048573,1572607,6267367]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2079 then (quote s 67108351 4 0 2 0 [(31,34),(73,21),(8191,5),(1048573,7),(1572607,18),(6267367,43)]) else 
  if tag=1066 then (quote s 260046847 2 2147483646 2 0 [(8191,6),(131071,6),(1048573,12),(200555743,16)]) else none
private def state173 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,783421]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=493 then (quote s 4194271 4 0 2 0 [(31,23),(73,11),(6143,16),(131071,25),(783421,62)]) else 
  if tag=122 then (quote s 4194271 2 0 2 0 [(31,9),(131071,9),(524287,9),(783421,23)]) else 
  if tag=191 then (quote s 16777183 4 0 2 0 [(31,34),(73,43),(13183,11),(131071,25),(524287,17),(1048447,12)]) else 
  if tag=1146 then (quote s 8126401 12 0 2 0 [(31,54),(73,71),(6143,108),(13183,23),(131071,41),(524287,161)]) else 
  if tag=1458 then (quote s 6267367 2 0 2 0 [(31,5),(73,8),(6143,11),(524287,17),(4194271,9)]) else 
  if tag=2460 then (quote s 0 2 0 16 0 [(31,117),(73,50),(6143,76),(131071,117),(524287,114)]) else 
  if tag=2122 then (quote s 0 4 0 2 0 [(31,14),(73,20),(6143,30),(13183,7),(524287,44),(1048447,6),(4194271,22)]) else none
private def state174 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711,524287,1048447,1048573,1572607,2096893]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3637 then (quote s 0 12 2147483646 2 0 [(31,142),(391711,46),(1048573,18),(2096893,36),(67108351,69),(229600621,80)]) else none
private def state175 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,391711]
private def pick175 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2423 then (quote s 0 2 0 2 0 [(31,6),(73,15),(13183,6),(1048447,5),(4194271,17)]) else none
private def state176 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071,524287]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2977 then (quote s 1048447 12 0 2 0 [(31,11),(73,5),(6143,109),(12241,110),(131071,41),(524287,164)]) else 
  if tag=2706 then (quote s 1048573 4 0 2 0 [(6143,43),(131071,16),(758941,45)]) else 
  if tag=3151 then (quote s 1048573 12 0 2 0 [(31,13),(73,6),(6143,131),(12241,132),(131071,50),(524287,13),(1048447,99)]) else 
  if tag=3125 then (quote s 0 12 0 2 0 [(73,7),(6143,165),(131071,62),(758941,171)]) else none
private def state177 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,131071]
private def pick177 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=307 then (quote s 524287 12 0 2 0 [(31,61),(6143,109),(8191,110),(12241,92),(131071,28)]) else 
  if tag=3172 then (quote s 25161727 2 0 2 0 [(73,21),(6143,8),(12241,8),(13183,5),(131071,12)]) else 
  if tag=1483 then (quote s 0 4 0 2 0 [(73,56),(12241,20),(13183,9),(131071,30)]) else none
private def state178 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,149503,253951]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1713 then (quote s 0 4 0 2 0 [(6143,21),(253951,65),(524287,32)]) else none
private def state179 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,149503]
private def pick179 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=286 then (quote s 524287 2 0 4 0 [(31,18),(6143,26),(8191,29),(12241,23)]) else 
  if tag=1281 then (quote s 1048447 12 0 2 0 [(6143,94),(524287,140),(758941,97)]) else 
  if tag=4052 then (quote s 1048573 4 0 2 0 [(6143,38),(758941,40),(1048447,29)]) else none
private def state180 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,253951,262111,391711]
private def pick180 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2446 then (quote s 0 2 0 256 0 [(253951,2209),(524287,1070),(783421,2864)]) else 
  if tag=3881 then (quote s 0 4 0 2 0 [(73,14),(6143,21),(253951,65)]) else 
  if tag=3790 then (quote s 16252861 4 0 2 0 [(73,29),(13183,6),(524287,63),(8126431,17)]) else none
private def state181 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183,253951]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10457 then (quote s 524287 2 0 2 0 [(6143,10),(8191,15),(391711,19)]) else 
  if tag=2759 then (quote s 0 2 0 2 0 [(6143,10),(8191,15),(12241,10),(524287,15)]) else 
  if tag=10555 then (quote s 783421 4 0 2 0 [(6143,28),(8191,41),(253951,6),(524287,41)]) else 
  if tag=2595 then (quote s 0 12 0 2 0 [(6143,75),(8191,113),(12241,76),(524287,113)]) else none
private def state182 : State := follow initial [383,1531,3061,6121,6143,8191,12241,13183]
private def pick182 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=908 then (quote s 391711 4 524286 2 0 [(31,10),(6143,15),(8191,17),(12241,13)]) else 
  if tag=2139 then (quote s 0 2 0 2 0 [(31,9),(6143,13),(12241,12),(524287,15)]) else 
  if tag=3784 then (quote s 0 4 0 2 0 [(31,12),(6143,25),(8191,26),(391711,35),(524287,26)]) else 
  if tag=1009 then (quote s 0 12 0 16 0 [(73,474),(13183,70),(97927,334),(253951,2058),(1572607,37)]) else 
  if tag=2718 then (quote s 0 4 0 2 0 [(31,21),(6143,36),(12241,30),(524287,37)]) else none
private def state183 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,63487,131071,240607,524287,4194271]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2845 then (quote s 16777183 4 0 2 0 [(6143,42),(12241,11),(16381,31),(4194271,31)]) else 
  if tag=2430 then (quote s 33548287 12 0 2 0 [(6143,58),(12241,59),(4194271,174),(7699423,95)]) else none
private def state184 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,63487,131071,391711,524287,783421,1572607,6267367,33548287]
private def state185 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,63487,131071,391711,524287,783421,1572607,6267367]
private def pick185 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2620 then (quote s 108003121 2 0 2 0 [(73,16),(103,5),(16381,10),(63487,8),(1572607,8),(6267367,17)]) else 
  if tag=2718 then (quote s 153064063 4 2147483646 2 0 [(73,26),(103,15),(16381,13),(63487,6),(1572607,17),(6267367,49),(67108351,19)]) else none
private def state186 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,63487,131071,391711]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=585 then (quote s 16777183 12 0 2 0 [(73,121),(103,86),(16381,138),(63487,9),(131071,69),(524287,21),(1572607,9)]) else 
  if tag=3587 then (quote s 6267367 2 0 2 0 [(73,7),(103,5),(6143,11),(16381,8),(524287,16),(4194271,8)]) else 
  if tag=821 then (quote s 0 4 0 2 0 [(73,29),(103,21),(16381,33),(4194271,33)]) else 
  if tag=2032 then (quote s 16777183 2 0 16 0 [(6143,142),(16381,107),(1924861,58),(4194271,107)]) else 
  if tag=1442 then (quote s 0 12 0 2 0 [(73,57),(103,40),(6143,86),(16381,65),(63487,6),(524287,129),(4194271,65),(6267367,11)]) else 
  if tag=348 then (quote s 0 12 0 2 0 [(6143,131),(16381,98),(391711,5),(1924861,54),(4194271,98)]) else none
private def state187 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,63487]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3116 then (quote s 524287 2 0 16 0 [(73,91),(103,91),(6143,112),(12241,112),(131071,42)]) else 
  if tag=1370 then (quote s 0 4 0 2 0 [(73,16),(103,16),(6143,19),(391711,38),(524287,29)]) else none
private def state188 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,97927,131071,149503]
private def pick188 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1632 then (quote s 0 2 0 2 0 [(103,5),(16381,7),(97927,5),(253951,29),(4194271,7)]) else none
private def state189 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,97927,131071,210943,253951,524287,1048573,4194271,8126431]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3507 then (quote s 33548287 12 0 2 0 [(73,115),(6143,44),(16381,15),(97927,88),(210943,5),(4194271,131),(8126431,68)]) else 
  if tag=2619 then (quote s 33554167 4 0 2 0 [(73,47),(16381,6),(97927,36),(8126431,28)]) else 
  if tag=2177 then (quote s 33548287 4 0 2 0 [(6143,16),(97927,31),(4194271,47),(8126431,24)]) else 
  if tag=861 then (quote s 33554167 4 0 2 0 [(73,45),(6143,17),(97927,34),(8126431,27)]) else 
  if tag=2040 then (quote s 33554167 4 0 16 0 [(73,449),(97927,343),(8126431,264)]) else 
  if tag=3894 then (quote s 0 12 0 2 0 [(73,169),(16381,20),(97927,129),(210943,6),(1048573,6),(8126431,99),(33554167,6)]) else 
  if tag=169 then (quote s 0 12 0 2 0 [(73,158),(6143,60),(97927,121),(210943,6),(1048573,5),(8126431,93),(33554167,6)]) else none
private def state190 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,97927,131071,240607,253951,524287,1048573,1572607]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1406 then (quote s 8126431 4 0 2 0 [(16381,30),(97927,20),(253951,31),(4194271,30)]) else 
  if tag=1316 then (quote s 33548287 4 0 2 0 [(97927,36),(4194271,54),(7699423,30)]) else 
  if tag=1650 then (quote s 16252861 2 0 2 0 [(16381,16),(97927,11),(131071,8),(7699423,9),(8126431,9)]) else 
  if tag=3347 then (quote s 0 4 0 2 0 [(16381,41),(97927,27),(131071,21),(7699423,22)]) else none
private def state191 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,97927,131071,240607]
private def state192 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,97927]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1958 then (quote s 0 2 0 2 0 [(31,8),(73,9),(103,9),(6143,14),(524287,15)]) else 
  if tag=2046 then (quote s 0 12 0 2 0 [(73,80),(103,80),(6143,98),(16381,5),(131071,37),(253951,19),(524287,146)]) else 
  if tag=1658 then (quote s 4194271 4 0 2 0 [(73,15),(6143,22),(16381,17),(97927,12),(131071,9),(253951,68)]) else 
  if tag=179 then (quote s 25161727 4 0 2 0 [(73,26),(6143,10),(16381,28),(97927,19),(210943,5),(253951,29),(4194271,28)]) else 
  if tag=1547 then (quote s 0 4 0 2 0 [(73,13),(16381,15),(97927,10),(253951,60),(524287,29),(4194271,15)]) else 
  if tag=3747 then (quote s 0 12 0 2 0 [(73,92),(16381,95),(97927,64),(210943,13),(253951,98),(4194271,95)]) else none
private def state193 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,131071,149503,210943,253951,391711,524287,783421,1572607,4194271]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3703 then (quote s 8126431 4 0 256 0 [(16381,3459),(253951,3570),(524287,6916),(4194271,3458)]) else none
private def state194 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,131071,149503,210943,253951,391711,524287,783421]
private def pick194 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1034 then (quote s 4194271 2 0 2 0 [(6143,6),(253951,17),(524287,8),(783421,21)]) else 
  if tag=1061 then (quote s 8126431 4 0 2 0 [(6143,47),(16381,35),(131071,18),(253951,36)]) else 
  if tag=412 then (quote s 6267367 4 0 2 0 [(16381,17),(131071,9),(253951,67),(524287,33)]) else 
  if tag=2995 then (quote s 0 4 0 16 0 [(6143,103),(16381,78),(253951,319),(524287,155),(783421,414),(4194271,78)]) else 
  if tag=1397 then (quote s 25161727 12 0 2 0 [(6143,64),(16381,190),(131071,95),(8126431,99)]) else 
  if tag=2749 then (quote s 16252861 4 0 2 0 [(16381,31),(131071,16),(524287,62),(6267367,6),(8126431,16)]) else none
private def state195 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,131071,149503,210943,253951]
private def state196 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381,131071,149503]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=956 then (quote s 0 2 0 256 0 [(31,1287),(6143,1963),(12241,1714),(131071,543),(524287,2172)]) else 
  if tag=2753 then (quote s 0 2 0 2 0 [(31,7),(6143,12),(391711,19),(524287,14)]) else none
private def state197 : State := follow initial [383,1531,3061,6121,6143,8191,12241,16381]
private def pick197 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=13448 then (quote s 240607 2 524286 2 0 [(31,17),(103,6),(12241,11)]) else 
  if tag=26130 then (quote s 253951 4 524286 2 0 [(31,17),(73,7),(103,16),(6143,11),(12241,33)]) else 
  if tag=22485 then (quote s 253951 2 524286 2 0 [(31,7),(103,7),(12241,15)]) else 
  if tag=10335 then (quote s 0 4 524286 2 0 [(31,40),(6143,8),(12241,26)]) else 
  if tag=16238 then (quote s 0 4 524286 2 0 [(31,35),(6143,7),(12241,23)]) else 
  if tag=21898 then (quote s 253951 4 524286 4 0 [(31,19),(6143,28),(12241,84)]) else 
  if tag=6137 then (quote s 253951 4 524286 2 0 [(31,9),(6143,12),(12241,36)]) else 
  if tag=15685 then (quote s 253951 4 524286 2 0 [(31,9),(6143,12),(12241,36)]) else 
  if tag=6254 then (quote s 391711 2 524286 16 0 [(73,33),(103,33),(6143,40),(12241,40),(253951,124)]) else 
  if tag=5344 then (quote s 0 12 524286 2 0 [(6143,26),(12241,102),(253951,79)]) else 
  if tag=4398 then (quote s 507901 4 524286 2 0 [(73,10),(103,10),(6143,12),(131071,5),(391711,24)]) else 
  if tag=15262 then (quote s 0 2 0 2 0 [(73,7),(103,7),(6143,9),(391711,18),(524287,13)]) else none
private def state198 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,131071,786271]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3188 then (quote s 14296903 2 0 2 0 [(31,5),(73,12),(103,14),(24481,9),(786271,5),(4194271,14)]) else 
  if tag=944 then (quote s 0 4 0 2 0 [(31,13),(73,32),(103,23),(786271,12),(4194271,36)]) else none
private def state199 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,131071,1048447,2096893]
private def state200 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,210943,524287,786271,1048447]
private def state201 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,253951,507901,524287]
private def state202 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,253951,524287,962431,1048447,1048573,1924861,8126431]
private def state203 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,253951,524287]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1132 then (quote s 0 2 0 2 0 [(73,6),(24481,13),(253951,20),(524287,10)]) else 
  if tag=3453 then (quote s 0 12 0 2 0 [(24481,98),(253951,151),(524287,74),(1924861,20)]) else none
private def state204 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,253951]
private def state205 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571,262111]
private def state206 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24481,24571]
private def pick206 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4263 then (quote s 524287 2 0 2 0 [(73,8),(103,8),(8191,13),(24571,18)]) else 
  if tag=11841 then (quote s 786271 4 0 2 0 [(31,7),(73,20),(103,20),(8191,37),(524287,37)]) else 
  if tag=11516 then (quote s 0 2 0 2 0 [(73,7),(24481,14),(24571,6),(253951,21)]) else 
  if tag=1450 then (quote s 4194271 4 0 2 0 [(31,31),(73,15),(103,20),(24481,27),(24571,10),(131071,21)]) else 
  if tag=11656 then (quote s 962431 4 0 2 0 [(31,9),(73,9),(103,9),(8191,44),(524287,44)]) else 
  if tag=10173 then (quote s 0 12 0 16 0 [(8191,1118),(24481,94),(524287,1118),(962431,609)]) else none
private def state207 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24571,63487,97927,131071]
private def pick207 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=203 then (quote s 262111 4 524286 2 0 [(73,9),(103,9),(8191,17),(24571,22),(131071,5)]) else 
  if tag=2140 then (quote s 0 4 0 4 0 [(8191,76),(24571,101),(131071,19),(524287,76)]) else 
  if tag=1330 then (quote s 0 2 0 4 0 [(8191,31),(24571,41),(524287,31)]) else 
  if tag=1392 then (quote s 0 4 0 2 0 [(73,19),(103,19),(24571,45),(131071,9),(524287,34)]) else 
  if tag=3150 then (quote s 0 4 0 2 0 [(103,46),(97927,38),(131071,28),(149503,16)]) else none
private def state208 : State := follow initial [383,1531,3061,6121,6143,8191,12241,24571,63487]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2867 then (quote s 210943 2 524286 4 0 [(73,16),(103,16),(8191,29),(12241,19),(24571,10)]) else 
  if tag=1467 then (quote s 240607 2 524286 4 0 [(8191,41),(24571,14)]) else 
  if tag=2227 then (quote s 240607 4 524286 2 0 [(73,6),(103,6),(8191,41),(12241,28),(24571,14)]) else 
  if tag=2048 then (quote s 210943 4 524286 2 0 [(8191,36),(12241,24),(24571,12)]) else 
  if tag=87 then (quote s 0 2 524286 2 0 [(8191,17),(12241,11),(24571,6)]) else 
  if tag=2189 then (quote s 262111 4 524286 2 0 [(8191,14),(12241,37),(24571,19)]) else 
  if tag=2116 then (quote s 0 12 524286 2 0 [(8191,150),(24571,50)]) else 
  if tag=2428 then (quote s 0 4 524286 4 0 [(8191,85),(24571,29)]) else 
  if tag=79 then (quote s 262111 2 524286 256 0 [(8191,793),(12241,2121),(24571,1057)]) else 
  if tag=787 then (quote s 262111 2 524286 2 0 [(8191,6),(12241,15),(24571,8)]) else 
  if tag=2432 then (quote s 391711 4 524286 2 0 [(8191,18),(12241,12),(24571,24),(131071,5)]) else 
  if tag=146 then (quote s 391711 12 524286 2 0 [(12241,34),(24571,67),(131071,13),(262111,101)]) else 
  if tag=282 then (quote s 391711 4 524286 2 0 [(12241,11),(24571,20),(262111,30)]) else 
  if tag=2410 then (quote s 524221 12 524286 2 0 [(24571,80),(131071,15),(391711,80)]) else 
  if tag=618 then (quote s 524221 4 524286 2 0 [(24571,24),(131071,5),(391711,24)]) else 
  if tag=1390 then (quote s 524221 4 524286 2 0 [(24571,20),(391711,20)]) else 
  if tag=3049 then (quote s 0 4 0 2 0 [(8191,28),(24571,37),(131071,7),(391711,38),(524287,28)]) else 
  if tag=3535 then (quote s 0 12 524286 2 0 [(24571,79),(131071,15),(391711,80)]) else 
  if tag=1560 then (quote s 0 4 524286 2 0 [(24571,22),(391711,23)]) else none
private def state209 : State := follow initial [383,1531,3061,6121,6143,8191,12241]
private def pick209 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7855 then (quote s 131071 4 524286 4 0 [(31,41),(73,69),(103,49),(8191,39)]) else 
  if tag=11068 then (quote s 0 2 131070 16 0 [(31,50),(73,85),(103,61),(8191,49)]) else 
  if tag=10847 then (quote s 149503 4 524286 16 0 [(31,202),(73,91),(103,243),(8191,195),(24571,65)]) else 
  if tag=474 then (quote s 149503 4 524286 2 0 [(31,27),(73,13),(103,33),(6143,5),(8191,26)]) else 
  if tag=12492 then (quote s 210943 2 524286 4 0 [(31,27),(73,14),(103,15),(8191,26),(12241,18),(24571,9)]) else 
  if tag=7559 then (quote s 0 2 524286 16 0 [(31,93),(103,112),(8191,90),(12241,60)]) else 
  if tag=3766 then (quote s 240607 4 524286 2 0 [(31,35),(73,5),(103,12),(8191,34),(24571,12)]) else 
  if tag=5565 then (quote s 210943 2 524286 2 0 [(31,16),(103,5),(8191,15),(24571,5)]) else 
  if tag=216 then (quote s 0 12 524286 2 0 [(31,95),(103,115),(6143,22),(8191,92),(131071,6)]) else 
  if tag=10047 then (quote s 210943 4 524286 2 0 [(31,32),(103,10),(8191,31),(12241,21),(24571,11)]) else 
  if tag=3153 then (quote s 0 2 524286 2 0 [(31,15),(8191,15),(12241,10),(24571,5)]) else 
  if tag=2295 then (quote s 210943 4 524286 2 0 [(6143,10),(8191,55)]) else 
  if tag=13328 then (quote s 253951 4 524286 2 0 [(31,14),(103,14),(8191,43),(24571,15)]) else 
  if tag=14743 then (quote s 0 12 524286 2 0 [(31,123),(8191,119),(24571,40),(131071,8)]) else 
  if tag=10947 then (quote s 0 12 524286 2 0 [(31,107),(8191,104),(24571,35),(131071,7)]) else 
  if tag=2573 then (quote s 0 4 524286 4 0 [(31,71),(8191,69),(24571,23)]) else 
  if tag=3303 then (quote s 253951 2 524286 2 0 [(8191,18),(12241,12),(24571,6)]) else 
  if tag=10036 then (quote s 253951 4 524286 2 0 [(8191,53),(24571,18)]) else 
  if tag=327 then (quote s 262111 2 524286 2 0 [(8191,7),(24571,9),(253951,13)]) else 
  if tag=11048 then (quote s 262111 2 524286 2 0 [(8191,6),(12241,14),(24571,7),(253951,11)]) else 
  if tag=14351 then (quote s 262111 12 524286 2 0 [(8191,49),(24571,65),(131071,13),(253951,100)]) else 
  if tag=4905 then (quote s 507901 4 524286 2 0 [(24571,21),(262111,31)]) else 
  if tag=1910 then (quote s 391711 2 524286 4 0 [(24571,16),(253951,25),(262111,24)]) else 
  if tag=14978 then (quote s 507901 4 524286 2 0 [(24571,18),(262111,27),(391711,18)]) else 
  if tag=4778 then (quote s 0 4 524286 2 0 [(24571,20),(262111,29),(391711,20)]) else none
private def state210 : State := follow initial [383,1531,3061,6121,6143,8191]
private def pick210 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3234 then (quote s 0 2 524286 2 0 [(31,12),(73,20),(8191,12)]) else 
  if tag=1751 then (quote s 253951 2 524286 2 0 [(31,7),(6121,11),(6143,5)]) else 
  if tag=703 then (quote s 0 4 524286 2 0 [(6121,15),(8191,43),(24571,15)]) else 
  if tag=588 then (quote s 0 4 524286 2 0 [(6121,21),(6143,11),(253951,33)]) else none
private def state211 : State := follow initial [383,1531,3061,6121,6143,9343,12241,13183]
private def state212 : State := follow initial [383,1531,3061,6121,6143,9343,12241]
private def state213 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,131071,524287,4194271,16777183]
private def state214 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,131071,524287,4194271,33548287,33554167]
private def pick214 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3114 then (quote s 0 2 2147483646 2 6 [(9343,31),(12241,6),(524287,6),(33554167,9)]) else none
private def state215 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,131071,524287,4194271]
private def pick215 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2814 then (quote s 52310143 4 0 16 121 [(31,195),(9343,166),(12241,505),(33554167,131)]) else 
  if tag=453 then (quote s 0 2 2147483646 16 58 [(32505793,54),(33554167,162),(100278271,37)]) else none
private def state216 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,131071,524287]
private def pick216 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=333 then (quote s 16777183 2 0 2 10 [(31,12),(12241,7),(13183,5),(16381,15),(131071,8),(524287,7)]) else 
  if tag=194 then (quote s 0 4 0 2 26 [(31,26),(9343,5),(12241,18),(13183,12),(16381,37),(131071,19),(16777183,7)]) else none
private def state217 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,253951,391711,524287]
private def state218 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381,253951]
private def state219 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,16381]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3838 then (quote s 758941 4 0 256 5898 [(31,615),(9343,2456),(12241,2961),(524287,4424)]) else none
private def state220 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,24481,63487,131071]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2930 then (quote s 1048573 2 0 2 8 [(9343,6),(24481,5),(131071,11),(524287,6),(1048447,21)]) else 
  if tag=2579 then (quote s 0 4 0 2 21 [(9343,12),(24481,11),(63487,5),(131071,27),(1048447,54),(1048573,9)]) else none
private def state221 : State := follow initial [383,1531,3061,6121,8191,9343,12241,13183,24481]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1716 then (quote s 0 2 0 2 15 [(8191,12),(9343,7),(524287,12)]) else 
  if tag=4042 then (quote s 316391 12 524286 2 60 [(8191,45),(9343,25),(24481,5),(131071,12),(253951,93)]) else 
  if tag=1350 then (quote s 316391 4 524286 2 20 [(9343,9),(262111,30)]) else 
  if tag=1121 then (quote s 316391 2 524286 4 15 [(253951,23),(262111,22)]) else none
private def state222 : State := follow initial [383,1531,3061,6121,8191,9343,12241,16381]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1608 then (quote s 0 2 524286 4 11 [(31,31),(103,37),(16381,9)]) else none
private def state223 : State := follow initial [383,1531,3061,6121,8191,9343]
private def pick223 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9940 then (quote s 97927 2 131070 2 6 [(31,8),(8191,7),(12241,7)]) else 
  if tag=179 then (quote s 0 2 524286 2 0 [(31,14),(8191,13),(12241,9)]) else 
  if tag=12140 then (quote s 0 12 524286 2 0 [(8191,132),(12241,89),(131071,9)]) else 
  if tag=1263 then (quote s 0 4 524286 2 0 [(31,37),(8191,36)]) else none
private def state224 : State := follow initial [383,1531,3061,6121,8191,12241]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4089 then (quote s 28031 4 131070 2 11 [(31,35),(73,15),(12241,23)]) else none
private def state225 : State := follow initial [383,1531,3061,6121,8191]
private def state226 : State := follow initial [383,1531,3061,6121]
private def state227 : State := follow initial [383,1531,3967,6143,7933,8191,9343]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2859 then (quote s 0 2 524286 2 0 [(1531,20),(8191,15),(24571,5)]) else none
private def state228 : State := follow initial [383,1531,3967]
private def pick228 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2070 then (quote s 9343 2 0 2 7 [(103,17),(1531,7),(3967,5),(8191,14)]) else 
  if tag=585 then (quote s 0 4 131070 256 2018 [(103,5332),(1531,1809),(3967,1309),(8191,4291)]) else none
private def state229 : State := follow initial [383,1531]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1153 then (quote s 0 2 0 16 54 [(31,52),(73,133),(103,95),(1531,34),(8191,76)]) else none
private def state230 : State := follow initial [383]
private def pick230 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3326 then (quote s 6143 2 8190 2 0 [(73,9),(103,7),(3967,11)]) else 
  if tag=3234 then (quote s 0 4 0 256 0 [(73,3882),(103,2751),(2297,3948),(8191,2214)]) else 
  if tag=1638 then (quote s 0 12 524286 2 0 [(103,95),(1487,17),(1531,102),(8191,77),(131071,5)]) else none
private def state231 : State := follow initial [617]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state114,state206,state155,state56,state75,state228,state208,state9,state63,state69,state68,state64,state133] := by
  have checked8 : impossible state8 := replay [] True.intro pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [state8] ⟨checked8,True.intro⟩ (fun _ => none) state9 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro (fun _ => none) state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state54] ⟨checked54,True.intro⟩ pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state52,state53,state55] ⟨checked52,checked53,checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [] True.intro pick69 state69 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro (fun _ => none) state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state72,state73] ⟨checked72,checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [state71,state74] ⟨checked71,checked74,True.intro⟩ (fun _ => none) state75 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro (fun _ => none) state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state81] ⟨checked81,True.intro⟩ pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state83] ⟨checked83,True.intro⟩ pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro (fun _ => none) state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro (fun _ => none) state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state87] ⟨checked87,True.intro⟩ (fun _ => none) state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro (fun _ => none) state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ (fun _ => none) state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state89,state90,state92] ⟨checked89,checked90,checked92,True.intro⟩ (fun _ => none) state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro (fun _ => none) state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [state88,state94,state96] ⟨checked88,checked94,checked96,True.intro⟩ pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [state97] ⟨checked97,True.intro⟩ pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ (fun _ => none) state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state84,state85,state86,state98,state100] ⟨checked84,checked85,checked86,checked98,checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state103] ⟨checked103,True.intro⟩ (fun _ => none) state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [] True.intro (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state106] ⟨checked106,True.intro⟩ (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state104,state105,state107,state108] ⟨checked104,checked105,checked107,checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro (fun _ => none) state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro (fun _ => none) state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state112] ⟨checked112,True.intro⟩ pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state78,state79,state80,state82,state101,state102,state109,state110,state111,state113] ⟨checked78,checked79,checked80,checked82,checked101,checked102,checked109,checked110,checked111,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro pick133 state133 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state151,state152] ⟨checked151,checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state150,state153,state154] ⟨checked150,checked153,checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked198 : impossible state198 := replay [] True.intro pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [] True.intro (fun _ => none) state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro (fun _ => none) state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state201,state203] ⟨checked201,checked203,True.intro⟩ (fun _ => none) state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro (fun _ => none) state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state198,state199,state200,state204,state205] ⟨checked198,checked199,checked200,checked204,checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state227] ⟨checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  exact ⟨checked114,checked206,checked155,checked56,checked75,checked228,checked208,checked9,checked63,checked69,checked68,checked64,checked133,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state182,state36,state148,state48,state4,state120,state67,state6,state212,state19,state65,state135,state116,state76] := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state1,state2,state3] ⟨checked1,checked2,checked3,True.intro⟩ pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state5] ⟨checked5,True.intro⟩ (fun _ => none) state6 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro pick19 state19 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state27,state28] ⟨checked27,checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state30,state31] ⟨checked30,checked31,True.intro⟩ (fun _ => none) state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro (fun _ => none) state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state29,state32,state33,state34,state35] ⟨checked29,checked32,checked33,checked34,checked35,True.intro⟩ (fun _ => none) state36 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro (fun _ => none) state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state44] ⟨checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [] True.intro pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state46,state47] ⟨checked46,checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state66] ⟨checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [] True.intro (fun _ => none) state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state117,state118] ⟨checked117,checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro pick135 state135 (by decide +kernel)
  have checked138 : impossible state138 := replay [] True.intro (fun _ => none) state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state138] ⟨checked138,True.intro⟩ (fun _ => none) state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [state139] ⟨checked139,True.intro⟩ pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state140] ⟨checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state142] ⟨checked142,True.intro⟩ pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state144] ⟨checked144,True.intro⟩ pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state143,state145,state146] ⟨checked143,checked145,checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state141,state147] ⟨checked141,checked147,True.intro⟩ (fun _ => none) state148 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state156] ⟨checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [] True.intro (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro (fun _ => none) state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [state161] ⟨checked161,True.intro⟩ pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state160,state162] ⟨checked160,checked162,True.intro⟩ pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state159,state163] ⟨checked159,checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro (fun _ => none) state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro pick169 state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state169,state170,state171,state172] ⟨checked169,checked170,checked171,checked172,True.intro⟩ pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [state168,state173,state174] ⟨checked168,checked173,checked174,True.intro⟩ pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [] True.intro pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [state157,state158,state164,state165,state166,state167,state175,state176] ⟨checked157,checked158,checked164,checked165,checked166,checked167,checked175,checked176,True.intro⟩ pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state178] ⟨checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state177,state179,state181] ⟨checked177,checked179,checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro (fun _ => none) state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [state211] ⟨checked211,True.intro⟩ (fun _ => none) state212 (by decide +kernel)
  exact ⟨checked182,checked36,checked148,checked48,checked4,checked120,checked67,checked6,checked212,checked19,checked65,checked135,checked116,checked76,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state225,state197,state132,state43,state26,state15,state18,state62,state50,state149,state134,state231,state136,state115,state77,state7] := by
  have checked7 : impossible state7 := replay [] True.intro (fun _ => none) state7 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state11,state12] ⟨checked11,checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state10,state13] ⟨checked10,checked13,True.intro⟩ (fun _ => none) state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state14] ⟨checked14,True.intro⟩ pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro (fun _ => none) state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16,state17] ⟨checked16,checked17,True.intro⟩ pick18 state18 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state21,state22] ⟨checked21,checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro (fun _ => none) state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro (fun _ => none) state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state20,state23,state24,state25] ⟨checked20,checked23,checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro (fun _ => none) state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state37,state38] ⟨checked37,checked38,True.intro⟩ pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state40] ⟨checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state39,state41,state42] ⟨checked39,checked41,checked42,True.intro⟩ pick43 state43 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state49] ⟨checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro (fun _ => none) state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [state59] ⟨checked59,True.intro⟩ (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state60] ⟨checked60,True.intro⟩ (fun _ => none) state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state61] ⟨checked61,True.intro⟩ (fun _ => none) state62 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro (fun _ => none) state115 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro (fun _ => none) state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state121] ⟨checked121,True.intro⟩ (fun _ => none) state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro (fun _ => none) state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state124] ⟨checked124,True.intro⟩ (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state127] ⟨checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [state123,state125,state126,state128] ⟨checked123,checked125,checked126,checked128,True.intro⟩ pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state122,state129] ⟨checked122,checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro (fun _ => none) state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state130,state131] ⟨checked130,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro (fun _ => none) state136 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro pick149 state149 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro (fun _ => none) state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state184] ⟨checked184,True.intro⟩ pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state185] ⟨checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state183,state186] ⟨checked183,checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [] True.intro pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state190] ⟨checked190,True.intro⟩ (fun _ => none) state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state188,state189,state191] ⟨checked188,checked189,checked191,True.intro⟩ pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state193] ⟨checked193,True.intro⟩ pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state194] ⟨checked194,True.intro⟩ (fun _ => none) state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state195] ⟨checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state187,state192,state196] ⟨checked187,checked192,checked196,True.intro⟩ pick197 state197 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro (fun _ => none) state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state213,state214] ⟨checked213,checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [state215] ⟨checked215,True.intro⟩ pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro (fun _ => none) state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [state217] ⟨checked217,True.intro⟩ (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state216,state218] ⟨checked216,checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [state220] ⟨checked220,True.intro⟩ pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state219,state221,state222] ⟨checked219,checked221,checked222,True.intro⟩ pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [state223,state224] ⟨checked223,checked224,True.intro⟩ (fun _ => none) state225 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro (fun _ => none) state231 (by decide +kernel)
  exact ⟨checked225,checked197,checked132,checked43,checked26,checked15,checked18,checked62,checked50,checked149,checked134,checked231,checked136,checked115,checked77,checked7,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked114 : impossible state114 := @group0.1
  have checked206 : impossible state206 := @group0.2.1
  have checked155 : impossible state155 := @group0.2.2.1
  have checked56 : impossible state56 := @group0.2.2.2.1
  have checked75 : impossible state75 := @group0.2.2.2.2.1
  have checked228 : impossible state228 := @group0.2.2.2.2.2.1
  have checked208 : impossible state208 := @group0.2.2.2.2.2.2.1
  have checked9 : impossible state9 := @group0.2.2.2.2.2.2.2.1
  have checked63 : impossible state63 := @group0.2.2.2.2.2.2.2.2.1
  have checked69 : impossible state69 := @group0.2.2.2.2.2.2.2.2.2.1
  have checked68 : impossible state68 := @group0.2.2.2.2.2.2.2.2.2.2.1
  have checked64 : impossible state64 := @group0.2.2.2.2.2.2.2.2.2.2.2.1
  have checked133 : impossible state133 := @group0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked182 : impossible state182 := @group1.1
  have checked36 : impossible state36 := @group1.2.1
  have checked148 : impossible state148 := @group1.2.2.1
  have checked48 : impossible state48 := @group1.2.2.2.1
  have checked4 : impossible state4 := @group1.2.2.2.2.1
  have checked120 : impossible state120 := @group1.2.2.2.2.2.1
  have checked67 : impossible state67 := @group1.2.2.2.2.2.2.1
  have checked6 : impossible state6 := @group1.2.2.2.2.2.2.2.1
  have checked212 : impossible state212 := @group1.2.2.2.2.2.2.2.2.1
  have checked19 : impossible state19 := @group1.2.2.2.2.2.2.2.2.2.1
  have checked65 : impossible state65 := @group1.2.2.2.2.2.2.2.2.2.2.1
  have checked135 : impossible state135 := @group1.2.2.2.2.2.2.2.2.2.2.2.1
  have checked116 : impossible state116 := @group1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked76 : impossible state76 := @group1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked225 : impossible state225 := @group2.1
  have checked197 : impossible state197 := @group2.2.1
  have checked132 : impossible state132 := @group2.2.2.1
  have checked43 : impossible state43 := @group2.2.2.2.1
  have checked26 : impossible state26 := @group2.2.2.2.2.1
  have checked15 : impossible state15 := @group2.2.2.2.2.2.1
  have checked18 : impossible state18 := @group2.2.2.2.2.2.2.1
  have checked62 : impossible state62 := @group2.2.2.2.2.2.2.2.1
  have checked50 : impossible state50 := @group2.2.2.2.2.2.2.2.2.1
  have checked149 : impossible state149 := @group2.2.2.2.2.2.2.2.2.2.1
  have checked134 : impossible state134 := @group2.2.2.2.2.2.2.2.2.2.2.1
  have checked231 : impossible state231 := @group2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked136 : impossible state136 := @group2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked115 : impossible state115 := @group2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked77 : impossible state77 := @group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked7 : impossible state7 := @group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have checked57 : impossible state57 := replay [state19,state26,state36,state43,state48,state50,state56] ⟨checked19,checked26,checked36,checked43,checked48,checked50,checked56,True.intro⟩ pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state18,state57] ⟨checked18,checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked70 : impossible state70 := replay [state6,state7,state9,state15,state58,state62,state63,state64,state65,state67,state68,state69] ⟨checked6,checked7,checked9,checked15,checked58,checked62,checked63,checked64,checked65,checked67,checked68,checked69,True.intro⟩ pick70 state70 (by decide +kernel)
  have checked137 : impossible state137 := replay [state77,state114,state115,state116,state120,state132,state133,state134,state135,state136] ⟨checked77,checked114,checked115,checked116,checked120,checked132,checked133,checked134,checked135,checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked209 : impossible state209 := replay [state182,state197,state206,state208] ⟨checked182,checked197,checked206,checked208,True.intro⟩ pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state149,state155,state209] ⟨checked149,checked155,checked209,True.intro⟩ pick210 state210 (by decide +kernel)
  have checked226 : impossible state226 := replay [state210,state212,state225] ⟨checked210,checked212,checked225,True.intro⟩ (fun _ => none) state226 (by decide +kernel)
  have checked229 : impossible state229 := replay [state137,state148,state226,state228] ⟨checked137,checked148,checked226,checked228,True.intro⟩ pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state4,state70,state75,state76,state229] ⟨checked4,checked70,checked75,checked76,checked229,True.intro⟩ pick230 state230 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state230,state231] ⟨checked230,checked231,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT73103F.Search

namespace OMA.SuppliersT73103F.Search
/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({5,7,11,13,19,23,31,37,43,73,103,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (n61 : 61∉P) (n127 : 127∉P) : False := by
  change core⊆P at base
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions a P := ⟨pr,base,ends,eqn,base (by decide : 13∈core),noNine,n47,n61,n127⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT73103F.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1.H2 := by
  intro a P ha pr base ends eqn nine n47 n127 alt
  rcases alt with ⟨h61,n73⟩|⟨h73,n61⟩
  · have fixed : ({5,7,11,13,19,23,31,37,43,61,103,137,257,547} : Finset ℕ) ⊆ P := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact OMA.SuppliersT61103F.Search.branch_impossible ha pr fixed ends eqn nine n47 n73 n127
  · have fixed : ({5,7,11,13,19,23,31,37,43,73,103,137,257,547} : Finset ℕ) ⊆ P := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact OMA.SuppliersT73103F.Search.branch_impossible ha pr fixed ends eqn nine n47 n61 n127
