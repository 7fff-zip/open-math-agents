import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT127WF.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,43,47,61,127,137,257,547}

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
  no37 : 37 ∉ P
  noOther : 103 ∉ P

theorem budget {a P} (C : Conditions a P) : ∑ p ∈ P \ core, cost p ≤ 1 := by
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
  have hc : ∑ p ∈ core, cost p = 6 := by decide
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
  (decide (547<q) || decide (q≠13 ∧ q∉core ∧ q≠37 ∧ q≠103)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have h : s.cut<p ∧ p≠13 ∧ p∉core ∧ p≠37 ∧ p≠103 :=
    ⟨H.pref.cut p hp,fun eq => pQ (eq ▸ H.pref.init (by decide : 13∈core)),fun pc => pQ (H.pref.init pc),fun eq => C.no37 (eq ▸ pP),fun eq => C.noOther (eq ▸ pP)⟩
  obtain ⟨_,h13,hcore,h37,hother⟩ := h
  simp [keep,h13,hcore,h37,hother,no]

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

def initial : State := ⟨3,[13,19,47,61,127],1,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 31 61 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT127WF.Search

namespace OMA.SuppliersT127WF.Search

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

end OMA.SuppliersT127WF.Search


namespace OMA.SuppliersT127WF.Search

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


/-- A prime successor has the form 2*j*q-1. A proper divisor rules out j
and improves the bound on every descendant of q, including at a tree root. -/
def excludedStep (q j : ℕ) : Bool :=
  let n := 2*j*q-1
  properFactor n (Nat.gcd n 6541380665835015)

def firstStep (q j : ℕ) : ℕ → ℕ
  | 0 => j
  | d+1 => if excludedStep q j then firstStep q (j+1) d else j

theorem firstStep_lo (q j d : ℕ) : j≤firstStep q j d := by
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih => rw [firstStep]; split <;> first | exact le_rfl | exact (Nat.le_succ _).trans (ih _)

theorem firstStep_le {q j d k : ℕ} (jk : j≤k) (valid : excludedStep q k=false) :
    firstStep q j d≤k := by
  induction d generalizing j with
  | zero => exact jk
  | succ d ih =>
    rw [firstStep]
    split
    next h =>
      apply ih
      by_contra! bad
      have same : j=k := by omega
      subst j
      simp_all
    next => exact jk

def scale (q : ℕ) := firstStep q 1 7
def tailWeight (q : ℕ) : ℚ := 1/((scale q:ℚ)*q-1)

theorem mult_pos (q : ℕ) : 1≤ scale q := firstStep_lo .. 

theorem tailBounds {q : ℕ} (h : 3<q) : 0≤tailWeight q ∧ tailWeight q≤pathWeight q := by
  have qs : (3:ℚ)<q := by exact_mod_cast h
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have big : (q:ℚ)≤(scale q:ℚ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by linarith) (by linarith)⟩

theorem successor_range {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pg : 3<p) (qg : 3<q)
    (dv : q∣p+1) : 2*scale q*q≤p+1 := by
  have cop := qp.coprime_iff_not_dvd.mpr (fun h : q∣2 =>
    (not_lt_of_ge (Nat.le_of_dvd (by decide : 0<2) h)) (by omega : 2<q))
  obtain ⟨m,hm⟩ := pp.odd_of_ne_two (by omega)
  have two : 2∣p+1 := ⟨m+1,by omega⟩
  obtain ⟨k,hk⟩ := cop.symm.mul_dvd_of_dvd_of_dvd two dv
  have eq : p+1=2*k*q := by rw [hk]; ring
  have pos : 0<k := by
    by_contra! h
    have zero : k=0 := by omega
    rw [zero] at eq
    omega
  have openK : excludedStep q k=false := by
    have cv : 2*k*q-1=p := by omega
    unfold excludedStep
    rw [cv]
    apply decide_eq_false
    rintro ⟨lo,hi,dvd⟩
    rcases (Nat.dvd_prime pp).mp dvd with a|a <;> omega
  rw [eq]
  gcongr
  exact firstStep_le pos openK

theorem improved_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+tailWeight p≤tailWeight q := by
  obtain ⟨qp,qg,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have bound : 2*(scale q:ℚ)*q≤(p:ℚ)+1 := by exact_mod_cast successor_range pp qp pg qg dv
  have pq : (3:ℚ)<p := by exact_mod_cast pg
  have qq : (3:ℚ)<q := by exact_mod_cast qg
  have sc : (1:ℚ)≤ scale q := by exact_mod_cast mult_pos q
  have denom : 0<(scale q:ℚ)*q-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr sc) (by linarith : (0:ℚ)≤q)]
  have own : loss p≤pathWeight p := one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have double : 2*pathWeight p≤tailWeight q := by
    rw [pathWeight,tailWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) denom).mpr
    linarith
  linarith [(tailBounds pg).2]

def paidPrice (p credit : ℕ) : Prop :=
  unit*((scale p*p-1)+(p+1))≤(p+1)*(scale p*p-1)*credit
instance (p credit : ℕ) : Decidable (paidPrice p credit) := inferInstanceAs (Decidable (_ ≤ _))

theorem improved_price {p credit : ℕ} (pg : 3<p) (paid : paidPrice p credit) :
    loss p+tailWeight p≤(credit:ℚ)/unit := by
  have sc := mult_pos p
  have gp : (0:ℕ)<scale p*p := Nat.mul_pos (by omega) (by omega)
  have gt : 1<scale p*p := (by omega : 1<p).trans_le (Nat.le_mul_of_pos_left p (by omega))
  have convert := (show (((unit*((scale p*p-1)+(p+1)):ℕ):ℚ))≤(((p+1)*(scale p*p-1)*credit:ℕ):ℚ) by exact_mod_cast paid)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤ scale p*p)] at convert
  have den : (0:ℚ)<(scale p:ℚ)*p-1 := by exact sub_pos.mpr (by exact_mod_cast gt)
  unfold loss tailWeight
  rw [div_add_div _ _ (by positivity : (p:ℚ)+1≠0) den.ne']
  apply (div_le_div_iff₀ (mul_pos (by positivity) den) (by norm_num [unit])).mpr
  linarith only [convert]

def auditRow (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (paidPrice z.1 (payment s o z.1 z.2))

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
       else decide (paidPrice p (payment s o p (cost p))))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+tailWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith [(tailBounds (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2).2]⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · omega
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+tailWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have gp := (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have bound : loss p+tailWeight p ≤ (payment s o p (cost p):ℚ)/unit := by
      by_cases small : p≤o.h
      · apply improved_price gp
        simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · have ordinary := ordinary_price gp (far_payment s o (by omega) nthree ntick nz)
        exact (add_le_add_right (tailBounds gp).2 _).trans ordinary
    rwa [payment_quotient,sub] at bound
  have upperBound := priced_loss D S tailWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    (fun p hp => (tailBounds (D.prime p (Finset.mem_sdiff.mp hp).1).2).1)
    (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => improved_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersT127WF.Search


namespace OMA.SuppliersT127WF.Search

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

end OMA.SuppliersT127WF.Search

namespace OMA.SuppliersT127WF.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23,31,173,19,53] else [23,37,317,17,389,47,16883,353,19,967,113]) else (if r < 3 then [43,1453,2381,359,71,149,19,7607,4951,103] else (if r < 4 then [31,1427,23167,167,353] else [23,991,3761,31,211,53,97,4397,37,419,43,76717,263,113,107,131]))) else (if r < 7 then (if r < 6 then [229,89,31,181,19,83,41,193,557,71,17,29] else [67,19,103,257,61,769,37,1511,2029,859]) else (if r < 8 then [17,359,31,12553,23,191,317,67,59] else (if r < 9 then [37,251,139,709,59] else [59,97,127,3529,17,61,613,461,1933,185089])))) else (if r < 15 then (if r < 12 then (if r < 11 then [19,83,101,137,4861,733,53,54881,97,2969] else [23,457,461,587,61,31,73,167,53281,449,5813,1871]) else (if r < 13 then [19,4787,1117,41,41113,101] else (if r < 14 then [53,19,17,23,157,229,263,43,1543,19603,127,113171,313,59,29,354911] else [37,409,311,23,229,41,2377,17]))) else (if r < 17 then (if r < 16 then [37,1637,109,17,158993,929] else [17,43,3089,29,5857,31,10267,89,19,431]) else (if r < 18 then [37,353,67,17,23917,251,36683,24251,53,81817,29] else (if r < 19 then [37,139,107,31,17,71,859,151,2143,79] else [37,79,97,103,311,73,233,359,39679,43,121421,991,181399])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [17,157,661,193,37,127,53,3457,6481,43,2791,29,163,139,41,44633,20809,8731,23,137] else [23,41,43,251,397,17,4903,59]) else (if r < 23 then [17,53,37,47,359,137,5527,97,23] else (if r < 24 then [23,59,313,17,31,41,2797] else [23,59,2239,43,1607,409,3931,107,3209,19,397]))) else (if r < 27 then (if r < 26 then [29,17,3637,59,14561,19,3797] else [23,17,61,29,43,47,103,853,19,101,25121,4519,311197,4813]) else (if r < 28 then [17,23,19,29,83,47,199,7019,113,268013] else (if r < 29 then [37,17,71,79,233,5501,29,101,227,46103,2178263] else [43,3457,2221,67,263,2447])))) else (if r < 35 then (if r < 32 then (if r < 31 then [53,17449,59,113,73,653,19] else [37,23,17,499,137,79,110321,6983,227]) else (if r < 33 then [17,113,31,41,73,19,3833,193,57527,197] else (if r < 34 then [19,23,1373,211,2437,41,11059,17,4937,47,709,281,421,5800591] else [31,191,337,61,163,89,17,439,173,37,1423,2351]))) else (if r < 37 then (if r < 36 then [23,157,11113,17,131,43] else [17,181,19,137,67,29,59,131,31,2297,909071]) else (if r < 38 then [31,17,29,19,23,18671,227,647,103] else (if r < 39 then [97,23,379,1667,19,41,103,281,17,2339] else [37,17,89,101,557,8893,61])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [43,41,79,37,31,12637,17,109,113,83,59,571,193] else [23,19,59,127,17,277,29,31,43,47,199]) else (if r < 43 then [19,421,73,47,71] else (if r < 44 then [53,19,131,71,31,151,109,229,3571] else [19,23,313,73,1747,127,3391,71,227,43,17,47,1215649,116741]))) else (if r < 47 then (if r < 46 then [37,29,47,31,599,439,41,17,19] else [17,19,29,31,23,131,269,13627,2731,13417,13367,137]) else (if r < 48 then [23,17,19,179,419,223,107] else (if r < 49 then [17,23,29,53,31,7727,47,311,19] else [17,313,23,727,1483,109,97,43,61,27827])))) else (if r < 55 then (if r < 52 then (if r < 51 then [17,139,47,19,107,43,101,3257,29] else [19,691,29,107,23,4229,37,653,223,139]) else (if r < 53 then [29,17,37,3371,107,563,269,5867,251,281,163] else (if r < 54 then [19,71,2129,283,1907,5849,39181,79,193,227,523,73,2797] else [47,227,1201,1531,1019,97,19,23,223]))) else (if r < 57 then (if r < 56 then [23,59,47,31,317,1489,29,71,593,37,18637,149,277,19,877,41,62903] else [53,71,337,23,593,101,47,5743,73,37]) else (if r < 58 then [37,17,101,43,73,4703,367,151,163,241,859,31,1861,47,14293] else (if r < 59 then [37,59,1697,1171,23,97,17,41,19] else [17,313,59,19,653,157,12239,43,3823,22283])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [691,83,907,113,223211,17,19] else [19,103,107,7937,163633,17,179]) else (if r < 63 then [83,47,7841,4423,8431,101,331613] else (if r < 64 then [31,163,16097,14983,146203] else [23,181,41,17,61,127,691,787,29,19,59,1087]))) else (if r < 67 then (if r < 66 then [19,29,23,1019,227,1621,17,107,997,81049,47,223] else [47,197,61,3109,907,1171,71,167,23,17]) else (if r < 68 then [31,12251,2803,359,61,3677,54851,37,74381,71,1553,373] else (if r < 69 then [29,149,607,359,8819,23,643,3109,67213,7433,17,37] else [19,53,41,2347,599,97,257,173,1103,1237])))) else (if r < 75 then (if r < 72 then (if r < 71 then [83,23,19,127,47,61,1447,79,29,359,71,271] else [17,277,31,1987,61,19,7577,421,4643]) else (if r < 73 then [17,31,29,281,113,37,23,19,59,211,151,163,349381,797] else (if r < 74 then [43,467,31,83,823,59,193,29,811] else [19,29,23,317,857,71,4013,1361,677,5741,17,181,3643,601]))) else (if r < 77 then (if r < 76 then [179,53,59,23,829,17,55717,31] else [53,19,1999,28627]) else (if r < 78 then [31,29,6569,53,173,89,13933,19] else (if r < 79 then [31,17,107,41,571,13967,71,23,67,15731,1801,3617,269,89] else [17,127,59,19,1723,71,281,29,202757,331,61])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [101,191,47,401,20123,43,8563,319279,433] else [29,53,97,25307,14303,17,5839,31,113683,179,23,653,37]) else (if r < 83 then [17,373,83,1153,37,101,31,4421,2897] else (if r < 84 then [19,83,67,37,241,293,157,163,77711,1087] else [17,181,23,149,113,7817,79,83,229,73,101,31,157]))) else (if r < 87 then (if r < 86 then [17,29,79,89,19,223,47,167,15667,491,563,63709,53] else [23,199,487,709,181,353,97,449,37,137]) else (if r < 88 then [79,1229,89,5059,263,163,88289,3947,109,37,9931,17,59,599] else (if r < 89 then [43,61,79,31,197,19] else [19,59,1367,58579,9403,2089,97,439,1292113])))) else (if r < 95 then (if r < 92 then (if r < 91 then [17,31,599,2347,19,409,1009,1699,271,101,29,601,218711,41] else [19,41,37,53,23,4297,97,515839,89,197]) else (if r < 93 then [37,17,23,29,1013,179,59,3673,163,607,47,67931,13807,347731] else (if r < 94 then [17,23,22619,10069,463,29,37,4691] else [31,1171,36943,17]))) else (if r < 97 then (if r < 96 then [41,17,23,2143,433,83,71,69431,197,73,367,29,9091,8677] else [109,131,19,971,227,137,6247,17,443,17351,167,53,37]) else (if r < 98 then [17,61,1249,337,11587,53,76963,677,1621,4993,31,283] else (if r < 99 then [19,941,109,2357,23789,149,59] else [103,449,1061,2473,17,9001,79,113,2719,3361,373,15923,455263,3271])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [17,227,4271,73,761,4591,145601,521] else [29,41,19,71,1609,347,17,13709,37,127,23]) else (if r < 103 then [211,53,761,499,71,103,19,43,47,271,7129] else (if r < 104 then [23,367,47,33343,111833,622529,19] else [53,19,17,23,139,113,409,21871,131,43,59,67]))) else (if r < 107 then (if r < 106 then [47,4999,19,739,67,89,29,233,137,811] else [17,1451,37,19,479,97,1571,31,29,53,4519,47]) else (if r < 108 then [23,37,17,29,3823,233,293,263,181,5639,73,19,89,283,53] else (if r < 109 then [37,193,3041,31,1153,461,331,500009,103,79,29] else [73,29,67,1567,23,17,53,79,89519,31,311,41,587,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [359,443,199,71,3163,41,617,110501,107,19] else [701,19,79]) else (if r < 113 then [19,59,29,317,73,797,83,1949] else (if r < 114 then [19,17,73,61,43,2663,9227,2767,29,14965453] else [19,61,29,233,43,17,47,1987,2411,24023]))) else (if r < 117 then (if r < 116 then [43,881,29,103,17,1009,443,32801] else [17,41,23,67,691,2161,43,19,37]) else (if r < 118 then [41,113,37,31,29,55163,313,43,7817,106121,21139] else (if r < 119 then [17,41,2659,239,19,79,89,73,523] else [953,19,661,2503,103,41947,4271,43,4093,79,71])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [17,23,97,71,691,4099,2693,41,39863,787,211,193373,29] else [23,37,29,19,199,151,17]) else (if r < 123 then [17,29,53,43,3557,167,79,83,31,317] else (if r < 124 then [29,1171,31,73,859,5233,19] else [19,53,149,73,31,41,4357,14557,607]))) else (if r < 127 then (if r < 126 then [89,79,1637,83,641,37,19,1103,97,17] else [43,59,4007,73,17,1877,79,18077,307,109,107,67,61]) else (if r < 128 then [47,73,17,131,29,71,9013,331,42487,53,2557,23] else (if r < 129 then [37,29,157,67,17,19,37273,41,503,53,3929,761] else [131,73351,17,239,233])))) else (if r < 135 then (if r < 132 then (if r < 131 then [43,199,29,5939,15017,17,499,37] else [23,7919,19,137,17,571,29,9277,73,1181]) else (if r < 133 then [29,43,89,239,1747,887,263,4793,173,45757,179,41,109,53,137,45569,61,38287,317,17] else (if r < 134 then [29,421,53,59,31,17,443,41,547,167,337,19] else [61,181,89,3371,31,421,28387,47,79,29]))) else (if r < 137 then (if r < 136 then [17,53,211,101,1783,257,23,1069,241,163,1607,61,443,79,557] else [113,347,1289,373,2549,17,31,10193,101,23,19]) else (if r < 138 then [151,79,191,19,89,1009,97,131,22807,28933] else (if r < 139 then [23,47,25033,431,73,17,7331,41,199,109] else [23,29,19,37,61,3301,31,17,701,41])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [2213,53,461,31,311,3581,59] else [89,1259,71,18457,29,17,241]) else (if r < 143 then [53,19,131,1031,17,271,61,73,599,191,357509,5863733,4243] else (if r < 144 then [29,19,3169,1091,41,7529,47,743,2477,53,401,23,4051,534637,17,5641] else [19,37,89,653,61,569,1117]))) else (if r < 147 then (if r < 146 then [19,83,17,31,29,22037,37,47,101] else [19,647,17,2099,181,29,449,29879,421,47,43]) else (if r < 148 then [19,29,37,617,1213,53,20563,23,181,5477] else (if r < 149 then [17,23,139,61,131,73,1277,3181,109,967,751] else [41,23,1123,97,29,179,17,401,47309,3433,239,13343303])))) else (if r < 155 then (if r < 152 then (if r < 151 then [197,439,19,31,23,37] else [29,53,619,3049,1459,37,281,17,56957,63347]) else (if r < 153 then [17,41,97,31,36383,73,37,6917] else (if r < 154 then [17,31,1109,919,23,73,409,2767,149,144611,19] else [1097,79,29,47,809,97,151,17,557,83,523]))) else (if r < 157 then (if r < 156 then [79,19,251,83,41,359,17,211,293,827,37,53] else [23,13913,37,61,491,193,223,17]) else (if r < 158 then [103,31,7699,113,29,337,631,83,22643,619,743,271,137,19] else (if r < 159 then [59,3449,211,251,67,43,19,2251] else [109,79,31,55793,23,47807,3359])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [17,1429,1129,29,163,823,29983] else [17,19,15683,25121,131,223,1049,1847,13649]) else (if r < 163 then [31,53,1117,59,233,17,97973,1499,29] else (if r < 164 then [19,37,3499,1063,137,29,83,23,307,7247,46549,31,1667,71,113,79] else [109,3659,1201,197,103,337,23,1721,84551,41,17]))) else (if r < 167 then (if r < 166 then [67,281,6113,6917,37,47,2087,31,19,97,96907,17,4729,1601,10457] else [17,9157,337,5351,127,11173,349,6863,43]) else (if r < 168 then [53,17,83,1873,19,43,37,8941,757,23] else (if r < 169 then [251,29,107,1061,541,101,193,227,17,4549,1511,23,4507469] else [67,283,4561,37,156329,25981])))) else (if r < 175 then (if r < 172 then (if r < 171 then [181,131,29,263,19,4373,23,89,151,331,41,61] else [41,19,227,83,23,113,31,17,163,97,7019,4723,467]) else (if r < 173 then [67,31,17,37,131,41,199,179,97,14447,349] else (if r < 174 then [19,37,3463,31,12641,53,67,41,17,1753] else [17,1931,79,23,7949,751,46219,3761,61,31]))) else (if r < 177 then (if r < 176 then [17,23,79,37,179,31,9887,73,59] else [23,47,67,59,1453,19,1259,593,137,44699,31,40063,163,9439]) else (if r < 178 then [23,1709,251,29,53,15289,35731,67,191,839999,181,151] else (if r < 179 then [37,619,17,2251,19,199,277,103,61,67,683] else [53,59,23,181,29,373,31,281,977,37,1187,2617])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [29,73,167,2549,557,271,3929,17,19,173] else [23,953,29,73,43,4507,89,173,157,401,694091,107]) else (if r < 183 then [19,167,107,2659,677,6547,17,9817,84499,79,679961,1741,274147,47] else (if r < 184 then [59,191,829,31,887,1559,113,73,277,491,19,719,71,1787,131023,38317] else [23,19,761,1451,181,17,5849,1493,809,1471,2767,139,41,719]))) else (if r < 187 then (if r < 186 then [23,181,17,229,21841] else [43,313,3041,619,283,12289]) else (if r < 188 then [83,41,23,1249,6689,89,17,127,367,11047,207463,4969,431,199,719] else (if r < 189 then [17,173,29347,43,103,9643,2969] else [17,43,23,1429,19,47,41969])))) else (if r < 195 then (if r < 192 then (if r < 191 then [23,31,61,2953,37,227,4129,601,20849,5483,167] else [19,73,541,563,17,31,53,25153,1277]) else (if r < 193 then [17,31,19,37,139,6211,2351,353,379] else (if r < 194 then [43,397,197,11731,3797,19,173] else [19,67,73,1051,109,42017,193741,47]))) else (if r < 197 then (if r < 196 then [17,139,53,1039,1447,41,173,599,37] else [19,23,233,109,31,2837,1321,1201]) else (if r < 198 then [173,83,1777,79,241,43,761,419,3527,101,19,37,1153,303307] else (if r < 199 then [61,23,3109,37,31,467] else [17,769,59,557,37,47,211,1571,41])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [41,43,769,6563,31,23201,7741,4801,2971] else [31,197,29,19,17,79,113,491,853,89527,23]) else (if r < 203 then [17,43,2063,29,577,107,71,593] else (if r < 204 then [17,173,23,107,2971,29,31,37,20107,433,151,19,175211,67049,67,83] else [17,43,61,19,191,181]))) else (if r < 207 then (if r < 206 then [71,19,37,14639,419,1151,16073,3079,33479,17,839,563,41,661] else [29,31,1433,1039,73,43,101,131,211,37,17,241,23,97]) else (if r < 208 then [19,113,37,239,12721,307,71,53,31] else (if r < 209 then [23,19,67,401,2273,131,17,47,57947,37,43,193,223,107] else [29,107,3911,19,241,17,2269,491,23,29851,499,193,53,103,71,2617067])))) else (if r < 215 then (if r < 212 then (if r < 211 then [103,13687,101,179,1361,29,2157709] else [739,797,4219,157,4987,18049,3623,1109,577,137,23,71,3779]) else (if r < 213 then [37,263,17,61,419,433,23,1429,19,11519,357667,259627] else (if r < 214 then [23,173,2939,19,37,7741,29,761,47,193,199,61,17,294103] else [103,19,1933,4297,1607,59,23,17551,37,149,47,73,75709,277,17]))) else (if r < 217 then (if r < 216 then [23,257,37,17,241,47,281,337,41,79,1723] else [29,19,23,73,4993,547,5861,7043,1801,53,419,283,401,569,236507,31,89,107]) else (if r < 218 then [103,17,743,89,19,29,10993,41,67,23,37,26141,407179] else (if r < 219 then [67,79,41,23,17,53,47,4441,109,709] else [23,19,31,67,17,47,163,107,43,673,112997,1553,241861])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [113,17,5197,10867,29,359,103,4271,439] else [977,34883,103553]) else (if r < 223 then [19,47,31,17,1607,2971,137,53,89,29,59,5653,283,41] else (if r < 224 then [31,59,17,293,199,9007,73,109,43,479,2633,1583,19,35617,5939] else [97,2287,29,4451,701,1097,197,2339,503,53,107227]))) else (if r < 227 then (if r < 226 then [113,151,997,101,701,269,19,6359] else [23,17,19,83,1499,1601,73,359,31,4583,2297]) else (if r < 228 then [47,71,23,167,109,3389,29,13441,43,8089,988591,1951] else (if r < 229 then [23,547,233,53,47,7873,7901,97,167,353,13159] else [29,53,863,239,353,4591,5197,619,31,43,3457,37])))) else (if r < 235 then (if r < 232 then (if r < 231 then [19,71,317,23,4201,311,14177,47,17,3821,1613,37,2053] else [17,701,277,47,61,73,5749,859,101,563,10289,3793,100279,1721]) else (if r < 233 then [109,31,61,17,47,41,1123,43,127,338777] else (if r < 234 then [19,43,41,1153,31,4523,61,5821,9439,157,37,1201,829,709,397,67,59119,89,457] else [43,19,353,71,41,359,17,461,79,383,157,1487]))) else (if r < 237 then (if r < 236 then [97,31,103,23,84347,193,331] else [8191,21401,4789,349,10429,43,179]) else (if r < 238 then [17,67,4903,163,131,3463,71,83299,77509] else (if r < 239 then [277,823,9887,62143,105761,19,73523] else [17,43,29,23,73,19,71,47,37657,127,61357,107,37,103])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [17,89,73,23,109,22907,16619,431,37,227,61] else [29,17,89,73,809,31,163,2237,23269,19,210437,41,67,184993]) else (if r < 243 then [23,17,109,131,313,1637,103,157,227,797,19] else (if r < 244 then [89,1619,83,31] else [53,691,1483,29,37223,73,271,23,19,79]))) else (if r < 247 then (if r < 246 then [103,2297,109,491,37,73,89,18719] else [71,17,89,5827,149,491,163,103,37517,31,131,47,179,5003,41]) else (if r < 248 then [31,1361,1867,59,394039] else (if r < 249 then [271,101,139,89,6793,9403,503,48121,2731,1392851,72229,31] else [137,47,4507,977,269,7703,31])))) else (if r < 255 then (if r < 252 then (if r < 251 then [199,1699,17,109,18289,3491] else [17,1777,8521,6473,1823,137,4201,79,13267,19]) else (if r < 253 then [19,47,17,83,23,29,53,2617,157,311,61] else (if r < 254 then [29,967,67,3677,619,239] else [61,53,113,887,1459,29,67,31,47]))) else (if r < 257 then (if r < 256 then [37,733,409,31,2803,30307,151] else [41,19,12889,17,5119,51913]) else (if r < 258 then [71,19,23,881,383,271,79,41,479,163,9433,193,127,107,17,67,233,181] else (if r < 259 then [47,29,83,19,41,23,593,173,3041,54493,17] else [29,223,73,193,20399,42331,2029,17,787,53,37])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [151,23,29,13553,59] else [173,83,47,29,887,1039,67,74887,223,1399,17,109]) else (if r < 263 then [17,101,359,61,59,8893,74713,73,29,49603,16561,149] else (if r < 264 then [17,719,19,7039,2087,21019,43,2801,2843,41,29] else [719,67,3253,3469,13469,17,23957,23789,19]))) else (if r < 267 then (if r < 266 then [43,179,17,41,59,6269,701,29,19,107,109,3251,227,47,103] else [23,89,2521]) else (if r < 268 then [31,23,139,19,167,311,59,743,71,151,257,439] else (if r < 269 then [73,17,1499,37,103,131,3359,41,31,1367,9377,61,12143,19,47] else [47,73,461,859,159161,6247,41,37,137])))) else (if r < 275 then (if r < 272 then (if r < 271 then [53,47,2371,211,557,41,16189,137] else [43,19,373,587,23,953,25111,73,367,37]) else (if r < 273 then [29,1381,6203,137,71,191,421621] else (if r < 274 then [29,23,4073,73,47,31,43,521] else [37,17,29,31,52489,69779,2269,19,821]))) else (if r < 277 then (if r < 276 then [73,1889,19,47,37,293,191,67,61,23,953,31,419,29] else [37,181,79,41,1627,109,7577,1163,17,631]) else (if r < 278 then [157,43,5039,2179,101,31643,29,211,14759,41] else (if r < 279 then [19,37,59,151,467,167,293,29,79,2381,149,2251] else [17,19,79,37,131,379,71,4133,149,1543,23])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [23,137,2039,647,181,24169,73,62591] else [17,43,127,3499,131,61,71,19,83,113,107,118147,67,31]) else (if r < 283 then [37,53,157,389,2777,7211,139,23,47,271,359,1571] else (if r < 284 then [577,31,19,157,83,647,71] else [19,29,17,199,1223,31,4243,28643,643,307,2311,149,37]))) else (if r < 287 then (if r < 286 then [71,19,97,233,37,659,53,163,1831,17,151] else [269,19,499,1553,4603,541,23,26083,390821,16061]) else (if r < 288 then [23,19,43,17,73,47,239,31,103,397,8461,151] else (if r < 289 then [53,2617,449,401,673,1321,257,6091,19,127703,163] else [79,277,89,43,157,149,23,4787,131])))) else (if r < 295 then (if r < 292 then (if r < 291 then [41,109,181,71,337,31,4157,73063,113,23,59,191,17,37,503,211] else [17,29,89,2903,359,19,167]) else (if r < 293 then [67,17,2531,47,23,397,19,181,37] else (if r < 294 then [23,19,1433,11287,43,67,215899,853] else [19,47,4451,1223,41,31,401,149,17]))) else (if r < 297 then (if r < 296 then [271,379,43,29,17,97,53,47,41,71] else [277,23,337,349,113,47,179,2371,33863,486443]) else (if r < 298 then [17,389,163,31,997,53,127,173,29] else (if r < 299 then [19,113,367,43,23,347,71,151,131] else [23,17,1307,1033,61,17551,19,313,572879,2861])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [67,19,41,2797,163,29,21407,47,127,1277] else [167,103,47,839,43,29,4547]) else (if r < 303 then [37,23,2423,43,2297,17,149,29,13691] else (if r < 304 then [17,19] else [17,41,29,389,7069,263,53,61,239,10667,31,19,59,167]))) else (if r < 307 then (if r < 306 then [19,31,199,1151,43,103,50647,59,977,37] else [109,59,41,19,1777,2551,9311,23,17,1847,5779]) else (if r < 308 then [17,607,19,157,53,4817,1777,83,79,23,463,6637,61] else (if r < 309 then [23,19,227,6571,53,163,79] else [23,269,61,29,149,17])))) else (if r < 315 then (if r < 312 then (if r < 311 then [73,349,23,47,383,5867,313,18719,61,514639,31,83] else [19,29,17,41,101,31,269,2791,67,3191,103]) else (if r < 313 then [41,67,149,73,401,19,17,113,4253,23,1303,97,26993,1153,59,197,101,5323,373] else (if r < 314 then [19,29,127,2707,79,17,31,43,23,339151,151] else [31,19,17,89,773,839,59,83,53]))) else (if r < 317 then (if r < 316 then [19,23,181,71,389,37,27191,17,139,373,25793] else [113,311,53,59,31,239,27917,67,109,137,1447,2161,29,43,23,97,17,79,83]) else (if r < 318 then [19,71,191,23,29,181,43,31,183497] else (if r < 319 then [17,41,23,193,101,67,173,677,20879,172001,37,28559,421] else [31,23,419,61,33617,71,45263,1249,29,330427,101,59])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [43,31,41,19,53,4133,47,83,5171,29] else [331,53,89,15217,23]) else (if r < 323 then [37,83,23,409,241] else (if r < 324 then [19,4999,43711,103,89,79] else [19,53,79,577,3257,167,307,829,23,127]))) else (if r < 327 then (if r < 326 then [19,29,197,97,887,23,89113,41] else [43,919,23,74857,479]) else (if r < 328 then [17,443,109,53,10253,59,37,2953,1039,29,161221,139,19] else (if r < 329 then [227,127,53,271,431,197,79,19] else [23,19,113,6761,6199,167,29,43,17,157,242989,101])))) else (if r < 335 then (if r < 332 then (if r < 331 then [29,19,17,23,37,1597,1429,431,61,59,98443,20897,7057] else [103,19,59,691,17,191,43,23,983]) else (if r < 333 then [37,31,41,8689,131,191] else (if r < 334 then [149,53,433,709,2897,4831,59,23,29,179] else [2663,67,2551,743,239,7919,71,19,367]))) else (if r < 337 then (if r < 336 then [41,619,83,59,5167,67,20431,6829,23,17477,5179,367,43,1171,1613,80447] else [37,787,919,59,997,33601,1747,1259,631,31]) else (if r < 338 then [43,44279,23,251] else (if r < 339 then [47,3923,37,739,53,409,17,19] else [227,1091,61,61417,107,19,449,67])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [37,23,101,15391,53,12391,17,8017,137,1601,16661,6217,151,317] else [71,2521,17,97,3557,347,41491,661]) else (if r < 343 then [29,47,79,23] else (if r < 344 then [29,19,1693,67,23,599,12211,149,47,3469,3931] else [29,19,31,131,97,157,191,4643,9007,211,223,227,41,499507,71]))) else (if r < 347 then (if r < 346 then [19,103] else [37,19,23,3803,107,1523,29,67,127,137,17,321449,2447]) else (if r < 348 then [19,1097,839,1123,191,79,20479,41,929,47,129229] else (if r < 349 then [113,17,59,653,571,20857,26111,23291,21101,47] else [31,17,59,41023,213589])))) else (if r < 355 then (if r < 352 then (if r < 351 then [61,31,4919,541,353,229,53,19,71,277,37,17] else [71,967,541,3533,23,1801,89,941,31,797,19,620909,53]) else (if r < 353 then [43,29,709,31,41,19,67,9241,191,211,79,1979,43649,17] else (if r < 354 then [31,59,19,17,37,367,1459,1979,83,97,5651,23,61,107,43,422339] else [19,23,17,127,751,61,349,4241,523,37,211,293,1597,22787,11897,647,167,317]))) else (if r < 357 then (if r < 356 then [41,2411,15377,127,6329,31,647,97,101,113,197] else [953,43,2357,23,89,20333]) else (if r < 358 then [19,17,37,59,103,191,409,4079,653,3449,231431,15641,197,173] else (if r < 359 then [19,61,929,419,41,47,29,379] else [19,23,67,743,53,17,29,1759])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [17,23,373,37,26711,64853,59,463,107] else [83,331,17,67,2447,41,3347,239,29,107]) else (if r < 363 then [19,277,67,113,71,311,673,7607,313,491,181,53,1571,31,137,29] else (if r < 364 then [37,4861,2423,17,1693,13729,59,6007,29,307,113,43,1013] else [23,179,19,47,79,8273,661]))) else (if r < 367 then (if r < 366 then [19,109,89,23,67,257,5059,3187,1019] else [19,2113,313,17,27647,31,29,37,4507,239,449,45823]) else (if r < 368 then [17,41,37,5749,43,10459,103,127,191,53,6091,139] else (if r < 369 then [23,271,73,3083,3907,29,21587,9349,97,17] else [29,23,43,1657,397,1249,47,58733,1451])))) else (if r < 375 then (if r < 372 then (if r < 371 then [17,23,137,2731,1321,53,11933,3389,367,157483] else [43,887,47,109,89,653,1381,4003,617,223,127,41,743]) else (if r < 373 then [107,53,41,683,61,22147,19] else (if r < 374 then [19,97,20231,71,587,23,883,101,61,419,7879,6947] else [313,19,211,71,2351,6133,1697,23]))) else (if r < 377 then (if r < 376 then [31,17,211,59,8807,563,47,149,1289,53,4236803] else [23,281,2971,467,1123,61,17,29,2557,47]) else (if r < 378 then [17,727,24907,59,331,47,167,19] else (if r < 379 then [17,19,23,73,31,569,37,133073,1571,137] else [17,23,5059,8513,83,29,12457,3469,5023])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [389,23,83,41,67,181,29,3709,2099,37,31,89,1481,51991,541,8147,17] else [17,293,1021,15299,19]) else (if r < 383 then [17,43,1009,19,431,239,22441,211,373,2339] else (if r < 384 then [19,31,17,23,113,139,337,41,317,59,38039,29,149,107,1129663] else [23,19,8573,182803,43,101,401,29]))) else (if r < 387 then (if r < 386 then [61,3121,257,47,19,163,17209] else [31,53,61,23,2053,1129,97,67,139,761,24407,29,35159,2797,379,461,709]) else (if r < 388 then [17,43,23,503,19,103,31,887,163,61,89,1399,233,491] else (if r < 389 then [101,19,1009,47,179,131,23,617,151] else [17,1721,1601,27457,29,113,991,2837])))) else (if r < 395 then (if r < 392 then (if r < 391 then [223,239,23,4861,569,157,6781] else [17,19,31,151,37,43,191,113,41,1381,761,107,463]) else (if r < 393 then [23,29,131,43,37,281,3371,120349,2729] else (if r < 394 then [17,97,58271,109,101,11593,73,1907377,41] else [31,29,53,41,8377,19,13751,61,379,23,1425607,17,59]))) else (if r < 397 then (if r < 396 then [31,137,19,223,5153,2347,17,771227] else [19,31,59,1697,197,23,881,283]) else (if r < 398 then [17,23,19,1601,71,83,769,113,47,53,157] else (if r < 399 then [23,151,43,31,29,12437,613,389,17,111439,853,59093] else [43,257,3319,167,51539,163,521,251])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [17,23,2819,131,73,317,561083,31,37537] else [137,19,17,29,313,499,101,41,31,67,23,139]) else (if r < 403 then [601,317,1231,59,29,43,1307,47,107,2833,53,4451,21991,229,17] else (if r < 404 then [19,41,23,17,37,43,1321] else [17,103,23,1423,139,2713,31,43,61,8369,37,89]))) else (if r < 407 then (if r < 406 then [397,97,43,631,269,17,1201,19,613,47] else [89,173,53,41,37,43,359,42643,139]) else (if r < 408 then [19,59,47,137,97,41,17,163,43,33773,9829,3326593] else (if r < 409 then [17,311,29,101,19,149,21383,383,2879,349,109,65099] else [29,73,47,829,337,983,17,59167,31013,109])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,29,19,787,71,149,461,31,1109,167,37,47,39983] else [23,953,709,691,139,47,7937,19,127,59,251,41,1303,523]) else (if r < 413 then [23,19,107,43,97,271,47,17041,15919,61,1471,37,109] else (if r < 414 then [127,17,35393,53,31,29,37] else [103,31,29,67,463,163,47,2719,17,137,11213,101,271]))) else (if r < 417 then (if r < 416 then [103,17,229,31,1871,1439,22091,193] else [19,23,823,16481,61,101,173,29,1657,307,569,677,4139]) else (if r < 418 then [269,449,19,53,2797,863,31,397,5639,180751,107] else (if r < 419 then [19,37,359,809,4451,29,17,569,1987,35923,257,947] else [17,29,79,31,19937,89,173,127,41,1713797,67])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [73,127,271,20681,29,487,223] else [23,41,547,101,137,709,41443,83,6659,173]) else (if r < 423 then [17,43,409,379,29,7213,37,1129,6373,38287,18133] else (if r < 424 then [31,47,43,29,89] else [89,101,419,151,61,6143,17,71]))) else (if r < 427 then (if r < 426 then [23,53,1019,59,593,137,397,953,677,521,37,17,79559,43,263,1543] else [17,23,29,31,3049,223,421,53,4817,109,587,34589,35081,19,397,1861,12539]) else (if r < 428 then [19,47,3299,23,1657,53,109,577,953,36713,103,113,59] else (if r < 429 then [47,337,673,41,17,29,10369,599,43,397] else [43,29,31,127,571,991,191,23,67,17,223,41,59159])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,17,31,41,1213,2027,23,331,103,184553,53] else [19,17,29,37,163,11587,58153,43,4861,192121,8933,3209]) else (if r < 433 then [17,61,193,28729,83,36067,1013] else (if r < 434 then [41,3593,3709,53,19,89,29,43,804409] else [71,839,571,179,487,221729,167,67,19]))) else (if r < 437 then (if r < 436 then [23,97,53,71,251,83,3259] else [113,41,457,73,2767,821,157,83,37,36847,47,19,59]) else (if r < 438 then [19,31,193,17,1619,29,19597,23] else (if r < 439 then [53,23,17,503,31,19,171271,8779] else [17,47,19,12799,1867,27823,20101])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,23,47,37,89,14503] else [17,29,557,113,587,53,23,2593,23039]) else (if r < 443 then [23,17,29,3037,37,71] else (if r < 444 then [313,2423,17,23,156041,71,79,53] else [257,47,1321,71,23,17387,421,17,29,41,379]))) else (if r < 447 then (if r < 446 then [23,17,29,211,367] else [149,41,3539,17,79,439,3137,3833,168943,3571]) else (if r < 448 then [19,29,71,53,199,23,37,2293] else (if r < 449 then [23,47,17,6661,139,1721] else [107,179,151,19,5651,2089,691,16529,47,233,338993,59,739,83])))) else (if r < 455 then (if r < 452 then (if r < 451 then [23,17,571,89,103,2113,33023,79,31,37,27737,59,67] else [167,439,67,19,17,173,88513,127]) else (if r < 453 then [463,1499,31,37,367,59,331,17,479,587] else (if r < 454 then [29,23,7211,19,17,59,5003,1997,479,2389,736639] else [29,113,23,167,53,349,79,17]))) else (if r < 457 then (if r < 456 then [17,967,19,73,113,23,13729,17093,223,18583,1823,103] else [487,127,491,1609,21269,17,883,173,65699,23,26627,137,6142573]) else (if r < 458 then [71,131,149,1543,23,17,281,233] else (if r < 459 then [31,47,37,19,167,10651,443059,109537,29,145177] else [23,19,53,37,1621,1193,971,11813,73,71,14767,4751,107,313,571,967,47,1967107,1762793,89])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [37,467,907,23,5939,14923,73,59,3089,31,29,19,3253,137,4363,67] else [17,37,23,853,877,137,1481,239,19,821,251,37951,29,41]) else (if r < 463 then [41,17,31,131,2693,28711,2677,149,1789,2003,47819,185123,257,11353,2351] else (if r < 464 then [83,37,2903,743,101,29,43,601,53,233341,41] else [67,23,43,17,191,31,157]))) else (if r < 467 then (if r < 466 then [19,31,5689,34061,8039,61,12487,251,2531,89,103] else [23,317,347,41,31,45181,389,17,101,787,29,19]) else (if r < 468 then [19,103,1447,733,101,61,1319,23,3217,37579,821,43,29,151,73,27397] else (if r < 469 then [283,937,137,181,79,389,17,3299,311,613] else [29,59,1069,17,2693,7681,41,23,367,239,37,31,191089,19])))) else (if r < 475 then (if r < 472 then (if r < 471 then [17,97,31,19,151,59,23,9319,37,1213,89,431] else [31,199,251,53,23,89,26119,3911,47,3559,6793,461]) else (if r < 473 then [17,23,167,1531,61,31,239,389,19,35771] else (if r < 474 then [3613,15643,23,31,29,107,19319] else [29,41,83,1409,97,23,15319,19,71,5683,701,61]))) else (if r < 477 then (if r < 476 then [31,109,113,23,12979,269,373,17,157] else [23,103,29,1579,6131,3109,257,659,157,17,193,31,389]) else (if r < 478 then [17,23,881,977,41,2267,79,4177,829,18379,20639,463] else (if r < 479 then [19,307,17,5209,113,599,61,3313,227,379,23,215393,1013,9161] else [67,17,29,433,107,41,173,34919,353,3823,60521,14969,179,31])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [31,19,613,227,2281,229,59,190759,212909,37] else [31,23,17,587,1549,19,263,331,3259,37,1013,311027,59]) else (if r < 483 then [47,19,59,2953,8317,68311] else (if r < 484 then [19,23,29,41,71,17,421,463,10939,103] else [61,73,1381,41,19,23,29,151]))) else (if r < 487 then (if r < 486 then [23,73,127,227,257] else [17,43,3299,53,13513,31,139,2801,223,101,251,71,163,449,97]) else (if r < 488 then [53,31,43,23,397,12919,10957,97,5881,5851,223,47,1879] else (if r < 489 then [29,139,179,223,353,5791,23,59,787,43,167,61] else [19,17,103,23,149,503,163])))) else (if r < 495 then (if r < 492 then (if r < 491 then [17,67,761,43,2153,227,37,241,3739,29] else [17,3931,283,10499,4253,347,97,16903]) else (if r < 493 then [19,17,191,11731,83,229,1051,79,311,53,151,316321,1381] else (if r < 494 then [17,23,769,1123,23039,12611,127] else [29,1171,19,43,503,277]))) else (if r < 497 then (if r < 496 then [43,5821,7237,17,23,41,61] else [17,23,41,1487,53,139,5107,109]) else (if r < 498 then [17,109,89,229,151,19,53,36947,23143,31,2393] else (if r < 499 then [17,71,2113,31,647,89,97,53197,23,24097,37397,11699,61,23743,1607] else [41,43,401,19,659,9181,191,59,113,61])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [37,67,17,29,19,79,1063,31,103,10111,73,1193,31657,43] else [29,59,461,1087,641,19,17,67,1187]) else (if r < 503 then [17,31,2647,83,73,17959,109,53,179897] else [149,41,197,17,2137,89,23,3733])) else (if r < 506 then (if r < 505 then [881,23,37,3229,277,16693,59,941,17,53,2131,7951] else [23,37,17,19,719,7417,41,1087,43,131,947]) else (if r < 507 then [43,41,19,349,449,16061,347,166457,97] else (if r < 508 then [23,1871,37,53,190031,326581,137] else []))))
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
    (done : smartWalk witness pick (fun t => front.contains t) 32 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 32 s done C ha Q fit

private def state0 : State := follow initial [113,8191,28927,101503]
private def pick0 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1856 then (quote s 524287 2 0 2 0 [(47,16),(8191,12),(28927,8)]) else 
  if tag=2759 then (quote s 0 12 0 2 0 [(47,130),(8191,95),(28927,68),(524287,64)]) else 
  if tag=153 then (quote s 16777183 2 0 2 0 [(47,8),(127,12),(8191,8),(101503,8),(131071,19)]) else 
  if tag=1402 then (quote s 0 4 2147483646 2 0 [(47,7),(8191,21),(28927,19),(67108351,40)]) else none
private def state1 : State := follow initial [113,8191,28927,131071,183487]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%262139
  if tag=185647 then (quote s 524287 2 0 2 0 [(8191,20),(28927,14)]) else 
  if tag=97989 then (quote s 925663 4 0 2 0 [(8191,62),(131071,10),(524287,41)]) else 
  if tag=75542 then (quote s 0 2 0 2 0 [(13,6),(28927,9),(131071,28),(183487,5)]) else 
  if tag=139837 then (quote s 0 4 0 2 0 [(13,14),(127,5),(28927,19),(131071,63),(183487,12),(524287,17)]) else 
  if tag=49908 then (quote s 0 12 0 2 0 [(13,9),(8191,282),(131071,44),(925663,27)]) else 
  if tag=153389 then (quote s 0 4 0 2 0 [(127,5),(28927,20),(131071,64),(366973,6),(524287,17)]) else 
  if tag=187033 then (quote s 0 12 0 2 0 [(13,38),(127,10),(8191,5),(131071,186),(366973,22),(524287,50),(925663,113)]) else 
  if tag=180265 then (quote s 2096893 2 0 2 0 [(13,5),(28927,8),(131071,27),(524287,7)]) else 
  if tag=169543 then (quote s 1048573 2 0 2 0 [(131071,9),(925663,6),(1048447,19)]) else 
  if tag=104954 then (quote s 4194271 12 0 2 0 [(13,56),(127,16),(28927,114),(131071,68),(366973,43),(524287,100)]) else 
  if tag=260841 then (quote s 0 4 0 2 0 [(13,6),(131071,29),(183487,5),(925663,18),(1048447,61)]) else 
  if tag=214336 then (quote s 16777183 12 0 2 0 [(13,77),(127,8),(28927,21),(366973,140),(2096893,5),(4194271,164)]) else 
  if tag=5825 then (quote s 372844567 4 2147483646 16 0 [(13,135),(127,184),(366973,69),(524287,104),(2096893,150),(33554167,189)]) else 
  if tag=28782 then (quote s 372844567 4 2147483646 2 0 [(127,29),(366973,8),(2096893,22),(33554167,29)]) else 
  if tag=67623 then (quote s 372844567 2 2147483646 2 0 [(127,7),(2096893,7),(33554167,8),(192538111,19)]) else none
private def state2 : State := follow initial [113,8191,28927,131071,262111,499711,524221,524287]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2250 then (quote s 0 4 0 2 0 [(127,5),(28927,21),(131071,69),(499711,8),(524287,19)]) else 
  if tag=1826 then (quote s 0 2 0 2 0 [(13,5),(28927,8),(131071,26),(524287,7)]) else 
  if tag=3655 then (quote s 1241551 2 0 2 0 [(131071,21),(524287,6),(925663,13)]) else 
  if tag=556 then (quote s 13631383 4 0 2 0 [(13,38),(47,6),(127,11),(131071,23),(499711,27),(925663,32)]) else 
  if tag=735 then (quote s 4194271 12 0 2 0 [(131071,22),(499711,36),(524287,90),(925663,204)]) else 
  if tag=3304 then (quote s 63963007 4 0 2 0 [(13,33),(47,22),(131071,54),(499711,15),(1048573,7)]) else 
  if tag=267 then (quote s 67108351 2 0 256 0 [(13,2906),(47,1021),(1048573,582),(63963007,2642)]) else 
  if tag=1198 then (quote s 0 2 2147483646 2 0 [(127,5),(1048573,5),(7405303,5),(67108351,24)]) else none
private def state3 : State := follow initial [113,8191,28927,131071,262111,524221,524287,625663,925663,1048573,4194271,7405303]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3109 then (quote s 2130434143 12 2147483646 2 0 [(127,45),(625663,10),(1048573,75),(33554167,12)]) else none
private def state4 : State := follow initial [113,8191,28927,131071,262111]
private def pick4 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=879 then (quote s 524287 4 0 2 0 [(13,17),(47,47),(61,12),(127,17),(28927,25),(131071,6)]) else 
  if tag=1581 then (quote s 524287 4 0 4 0 [(13,26),(47,124),(127,26),(28927,65),(131071,15)]) else 
  if tag=1031 then (quote s 805687 2 0 2 0 [(13,8),(47,8),(127,8),(28927,18),(524287,17)]) else 
  if tag=3340 then (quote s 805687 2 0 2 0 [(61,5),(28927,23),(131071,5),(524287,22)]) else 
  if tag=3135 then (quote s 1048573 2 0 2 0 [(61,12),(131071,14),(925663,9)]) else 
  if tag=3175 then (quote s 1241551 2 0 2 0 [(13,6),(47,6),(61,11),(131071,11),(925663,7)]) else 
  if tag=3477 then (quote s 0 12 0 2 0 [(131071,189),(524287,51),(925663,115)]) else 
  if tag=3870 then (quote s 4194271 4 0 2 0 [(61,61),(127,5),(131071,6),(925663,44)]) else 
  if tag=2977 then (quote s 0 12 0 2 0 [(13,32),(61,135),(127,9),(131071,161),(925663,97)]) else none
private def state5 : State := follow initial [113,8191,28927]
private def pick5 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1621 then (quote s 262111 4 524286 4 0 [(13,11),(47,35),(61,53),(127,11),(8191,26),(28927,18)]) else 
  if tag=2554 then (quote s 524287 2 0 2 0 [(13,6),(47,16),(61,6),(127,6),(8191,12),(28927,9)]) else 
  if tag=2303 then (quote s 366973 2 524286 4 0 [(8191,16),(28927,11)]) else 
  if tag=3973 then (quote s 524221 2 524286 16 0 [(47,85),(28927,45)]) else 
  if tag=3832 then (quote s 7995391 2 0 2 0 [(13,7),(47,6),(61,12),(127,7),(524287,20)]) else 
  if tag=3099 then (quote s 524287 2 0 2 0 [(47,19),(8191,14),(28927,10)]) else 
  if tag=4048 then (quote s 770047 2 0 2 0 [(13,7),(47,5),(61,7),(127,7),(8191,16),(28927,11),(524287,11)]) else 
  if tag=1223 then (quote s 524221 4 524286 4 0 [(13,11),(47,49),(127,11),(28927,26)]) else 
  if tag=2890 then (quote s 524287 2 0 2 0 [(47,13),(28927,7)]) else 
  if tag=4040 then (quote s 770047 2 0 4 0 [(13,11),(47,11),(127,11),(8191,39),(28927,28),(524287,26)]) else 
  if tag=3848 then (quote s 0 2 0 2 0 [(8191,13),(28927,10),(524287,9)]) else 
  if tag=912 then (quote s 0 2 0 2 0 [(8191,17),(28927,12),(524287,11)]) else 
  if tag=3316 then (quote s 0 4 0 2 0 [(13,16),(61,16),(127,16),(8191,36),(28927,25),(131071,6),(524287,24)]) else 
  if tag=1760 then (quote s 0 2 0 2 0 [(13,6),(47,16),(61,6),(127,6),(28927,9),(524287,8)]) else 
  if tag=1347 then (quote s 0 4 0 2 0 [(8191,44),(28927,31),(131071,7),(524287,29)]) else 
  if tag=2905 then (quote s 0 4 0 2 0 [(8191,46),(28927,33),(131071,8),(524287,31)]) else 
  if tag=3892 then (quote s 0 2 0 2 0 [(47,19),(28927,10),(524287,10)]) else none
private def state6 : State := follow initial [113,8191]
private def pick6 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3776 then (quote s 0 2 524286 2 0 [(47,11),(61,10),(113,8),(8191,12)]) else 
  if tag=740 then (quote s 524287 2 0 2 0 [(47,13),(113,6),(8191,10)]) else 
  if tag=1359 then (quote s 0 12 524286 2 0 [(13,5),(8191,159),(31231,5)]) else 
  if tag=1684 then (quote s 0 4 524286 4 0 [(13,11),(61,45),(127,9),(8191,86),(42487,11)]) else 
  if tag=4039 then (quote s 0 2 524286 256 0 [(13,798),(47,1168),(113,798),(262111,965)]) else 
  if tag=1967 then (quote s 0 4 524286 2 0 [(61,31),(113,9),(262111,17)]) else 
  if tag=1003 then (quote s 0 2 0 2 0 [(47,17),(113,7),(8191,13),(524287,9)]) else 
  if tag=3775 then (quote s 0 2 0 2 0 [(8191,21),(524287,14)]) else 
  if tag=3943 then (quote s 0 2 0 2 0 [(13,5),(47,24),(127,5),(113,10),(524287,12)]) else 
  if tag=1566 then (quote s 0 12 0 2 0 [(13,43),(47,184),(127,33),(113,77),(31231,14),(131071,22),(524287,91)]) else 
  if tag=34 then (quote s 0 4 0 4 0 [(13,66),(31231,59),(131071,97),(524287,26)]) else none
private def state7 : State := follow initial [151,487,3301]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1259 then (quote s 0 2 524286 2 5 [(47,9)]) else 
  if tag=3539 then (quote s 0 2 0 2 0 [(144383,23),(147073,8),(524287,9)]) else 
  if tag=278 then (quote s 451801663 4 2147483646 2 0 [(46751,27),(1048573,9),(67108351,41)]) else none
private def state8 : State := follow initial [151,487,4831,8191,262111,524221]
private def state9 : State := follow initial [151,487,4831,8191,262111,524287]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2539 then (quote s 4261412863 2 0 2 0 [(47,7),(487,6),(4831,8),(524287,10),(100650623,20)]) else 
  if tag=814 then (quote s 0 2 0 2 5 [(13,10),(127,10),(262111,5),(524287,10)]) else 
  if tag=1834 then (quote s 0 4 0 2 0 [(47,18),(487,14),(4831,17),(524287,26),(100650623,51),(109051903,6)]) else 
  if tag=3015 then (quote s 8170488607 2 0 2 0 [(47,10),(109051903,10),(6441639871,29)]) else none
private def state10 : State := follow initial [151,487,4831,8191,524287,770047]
private def pick10 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1946 then (quote s 1048447 4 0 2 17 [(13,15),(487,12),(4831,6),(8191,6),(524287,81),(770047,10)]) else 
  if tag=3315 then (quote s 2096893 2 0 2 12 [(13,10),(487,10),(524287,7),(770047,8),(1048447,7)]) else 
  if tag=2880 then (quote s 8038783 2 0 2 0 [(127,9),(4831,9),(524287,21)]) else 
  if tag=3822 then (quote s 6290681 2 0 2 10 [(127,7),(4831,12),(524287,17),(810367,10)]) else 
  if tag=1405 then (quote s 6291437 2 0 2 10 [(127,7),(4831,12),(810367,10)]) else 
  if tag=2408 then (quote s 4620281 2 0 16 158 [(13,63),(127,33),(4831,83),(1048447,86),(1048573,85)]) else 
  if tag=3544 then (quote s 3145721 4 0 2 37 [(127,7),(4831,12),(524287,17),(770047,32),(1620733,19)]) else 
  if tag=1093 then (quote s 3145721 2 0 256 1596 [(13,1931),(487,1640),(4831,804),(524287,736),(770047,1411),(2096893,552)]) else 
  if tag=1173 then (quote s 14840831 2 0 2 7 [(13,7),(127,19),(4831,17),(770047,5)]) else 
  if tag=3383 then (quote s 823333633 4 2147483646 2 0 [(127,16),(4831,7),(524287,7),(1048447,8)]) else none
private def state11 : State := follow initial [151,487,4831,8191,524287]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13951 then (quote s 1241551 2 0 2 11 [(13,6),(47,10),(487,6),(4831,10),(524287,6),(1048447,18)]) else 
  if tag=8663 then (quote s 1048573 4 0 2 24 [(4831,6),(524287,19),(1048447,72)]) else 
  if tag=12892 then (quote s 1241551 2 0 2 0 [(13,10),(487,10),(1048447,32)]) else 
  if tag=962 then (quote s 1620733 2 0 2 9 [(524287,8),(1048447,28)]) else 
  if tag=2886 then (quote s 1362341 2 0 2 5 [(810367,36),(1048573,5)]) else 
  if tag=15779 then (quote s 1362341 2 0 2 5 [(13,9),(487,9),(1048447,27)]) else 
  if tag=12677 then (quote s 0 2 0 2 0 [(13,7),(487,7),(1048447,23),(1155071,11)]) else 
  if tag=5929 then (quote s 2096893 2 0 2 0 [(524287,7),(1155071,24)]) else 
  if tag=4327 then (quote s 2096893 2 0 2 0 [(13,14),(487,13),(4831,5),(1155071,20)]) else 
  if tag=1566 then (quote s 2096893 2 0 2 15 [(524287,12),(1048447,9),(1620733,7)]) else 
  if tag=6803 then (quote s 12581357 4 0 4 55 [(47,15),(127,42),(4831,80),(810367,64)]) else 
  if tag=3980 then (quote s 4620283 2 0 2 0 [(127,7),(4831,7),(524287,17),(810367,11)]) else 
  if tag=15559 then (quote s 3145721 2 0 2 10 [(127,5),(4831,7),(524287,11),(1620733,12),(2096893,7)]) else none
private def state12 : State := follow initial [151,487,4831,8191]
private def pick12 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1642 then (quote s 810367 2 0 2 7 [(13,7),(47,10),(127,7),(4831,5),(8191,24)]) else 
  if tag=3521 then (quote s 810367 2 0 2 0 [(8191,31)]) else 
  if tag=133 then (quote s 8038783 4 0 2 0 [(13,12),(127,23),(4831,19),(8191,9),(524287,53)]) else 
  if tag=604 then (quote s 8038783 2 0 2 0 [(13,9),(127,7),(4831,7),(288767,9),(524287,16)]) else 
  if tag=1114 then (quote s 810367 4 0 2 0 [(13,8),(487,8),(8191,78)]) else 
  if tag=2633 then (quote s 810367 4 0 2 0 [(13,9),(487,9),(8191,87)]) else 
  if tag=2326 then (quote s 0 12 0 16 164 [(4831,49),(8191,1826),(770047,148),(810367,788)]) else 
  if tag=2371 then (quote s 0 4 0 2 24 [(47,24),(4831,14),(810367,30),(1048447,23)]) else none
private def state13 : State := follow initial [151,487,4831,9661]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1416 then (quote s 144383 2 524286 16 65 [(13,66),(47,55),(127,65),(487,65)]) else 
  if tag=3977 then (quote s 131071 4 524286 2 0 [(13,6),(47,22),(127,5),(9661,6)]) else 
  if tag=345 then (quote s 202591 2 524286 2 0 [(13,5),(47,10),(487,5)]) else 
  if tag=3544 then (quote s 316991 4 524286 2 13 [(13,12),(47,23),(127,5),(487,10),(9661,6)]) else 
  if tag=978 then (quote s 202591 2 524286 2 0 [(144383,12)]) else 
  if tag=2864 then (quote s 524287 2 0 2 0 [(13,9),(487,8),(9661,5),(144383,23)]) else 
  if tag=4081 then (quote s 577531 2 0 2 0 [(13,13),(487,11),(9661,7),(524287,12)]) else 
  if tag=2758 then (quote s 0 2 0 2 0 [(13,10),(47,20),(487,9),(9661,5),(524287,10)]) else 
  if tag=2678 then (quote s 0 2 0 2 11 [(47,19),(524287,10)]) else 
  if tag=3170 then (quote s 810367 2 0 2 0 [(13,8),(9661,8),(524287,15),(577531,13)]) else 
  if tag=630 then (quote s 0 4 0 2 0 [(13,37),(487,37),(115931,6),(131071,9),(524287,38)]) else 
  if tag=2169 then (quote s 765968383 2 2147483646 2 0 [(127,6),(46751,6),(1048573,8)]) else 
  if tag=2211 then (quote s 4194271 4 0 2 0 [(127,8),(115931,87),(131071,13)]) else 
  if tag=2451 then (quote s 0 2 0 2 0 [(524287,17),(577531,15),(810367,11)]) else none
private def state14 : State := follow initial [151,487,4831,15583]
private def pick14 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3663 then (quote s 93497 2 131070 2 6 [(47,6),(4831,9)]) else 
  if tag=3024 then (quote s 1994623 4 0 4 0 [(13,34),(127,14),(4831,27),(18047,31),(131071,125)]) else 
  if tag=456 then (quote s 19633183 2 0 2 0 [(13,8),(127,9),(131071,16),(1994623,5)]) else 
  if tag=3477 then (quote s 524287 4 0 2 0 [(15583,22),(48767,12),(131071,10),(154591,53)]) else 
  if tag=3467 then (quote s 33292033 4 0 2 0 [(13,31),(4831,10),(131071,43),(1994623,19)]) else 
  if tag=2037 then (quote s 0 2 0 2 0 [(13,14),(131071,18),(1994623,8)]) else 
  if tag=1466 then (quote s 1236727 12 0 2 0 [(15583,164),(39103,5),(48767,89),(131071,74),(524287,20)]) else 
  if tag=1356 then (quote s 0 4 0 2 0 [(15583,18),(117307,8),(131071,8),(154591,42),(524287,33)]) else none
private def state15 : State := follow initial [151,487,6143,8191,24571,131071]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12777 then (quote s 1816831 2 0 2 0 [(13,13),(127,6),(151,9),(487,9),(24571,6),(131071,15)]) else 
  if tag=2282 then (quote s 4020223 12 0 2 0 [(13,33),(47,24),(127,81),(151,29),(487,9),(24571,74),(131071,216),(1048447,5)]) else 
  if tag=3539 then (quote s 3633661 2 0 2 0 [(127,8),(24571,8),(131071,21),(1816831,6)]) else 
  if tag=6773 then (quote s 13631383 2 0 2 0 [(13,7),(47,15),(127,7),(151,16),(487,6),(131071,11)]) else 
  if tag=14240 then (quote s 30591391 4 0 2 0 [(13,27),(127,11),(151,9),(770047,11),(4194271,80)]) else 
  if tag=611 then (quote s 30591391 2 0 2 0 [(13,9),(47,8),(151,5),(8191,8),(4194271,30)]) else 
  if tag=8310 then (quote s 0 2 0 2 0 [(47,10),(151,10),(131071,6),(810367,14)]) else 
  if tag=712 then (quote s 3633661 4 0 2 0 [(127,19),(24571,19),(131071,51),(1816831,14)]) else 
  if tag=6555 then (quote s 1204683133 4 2147483646 2 0 [(127,12),(151,5),(487,5),(24571,5),(625663,38)]) else 
  if tag=5330 then (quote s 33292033 12 2147483646 2 0 [(13,144),(127,7),(131071,183),(1048447,36),(14534647,29)]) else 
  if tag=3286 then (quote s 0 12 2147483646 2 0 [(127,46),(786271,48),(3241471,33),(67108351,142)]) else none
private def state16 : State := follow initial [151,487,6143,8191,24571,202591,524287]
private def state17 : State := follow initial [151,487,6143,8191,24571,262111,524221]
private def pick17 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1506 then (quote s 0 12 0 2 0 [(47,93),(127,18),(151,93),(24571,18),(810367,138)]) else 
  if tag=3778 then (quote s 6241033 2 0 2 0 [(47,7),(151,7),(524287,15),(810367,10)]) else 
  if tag=1700 then (quote s 3241471 4 0 2 0 [(127,15),(24571,15),(524287,11),(1816831,75)]) else 
  if tag=3900 then (quote s 0 12 0 2 0 [(47,60),(151,60),(524287,138),(810367,84)]) else none
private def state18 : State := follow initial [151,487,6143,8191,24571,262111]
private def pick18 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2122 then (quote s 810367 12 0 2 0 [(13,61),(127,24),(151,40),(487,30),(24571,24),(524287,275)]) else 
  if tag=877 then (quote s 1048573 12 0 4 0 [(47,208),(127,41),(151,208),(24571,41),(524287,30),(810367,311)]) else 
  if tag=1662 then (quote s 1241551 2 0 2 0 [(13,8),(47,17),(151,18),(487,6)]) else 
  if tag=1939 then (quote s 0 2 0 2 0 [(47,7),(151,7),(524287,15),(1620733,16)]) else 
  if tag=1094 then (quote s 3633661 2 0 2 0 [(524287,11),(810367,7),(1816831,11)]) else none
private def state19 : State := follow initial [151,487,6143,8191,24571]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2902 then (quote s 770047 4 0 16 0 [(13,166),(47,92),(127,55),(151,69),(487,143),(8191,238),(24571,317)]) else 
  if tag=1369 then (quote s 786271 2 0 2 0 [(8191,24),(251263,9)]) else 
  if tag=2263 then (quote s 810367 2 0 2 0 [(13,6),(47,8),(127,6),(151,6),(8191,21),(524287,14)]) else 
  if tag=719 then (quote s 0 12 0 2 0 [(13,70),(127,6),(151,10),(487,65),(8191,104),(24571,139)]) else 
  if tag=423 then (quote s 1048447 2 0 2 0 [(251263,15),(524287,28)]) else 
  if tag=1263 then (quote s 786271 4 0 2 0 [(8191,62),(251263,22)]) else 
  if tag=251 then (quote s 786271 2 0 2 0 [(8191,24),(524287,16)]) else 
  if tag=1146 then (quote s 810367 2 0 2 0 [(8191,26),(524287,17)]) else 
  if tag=1848 then (quote s 810367 4 0 4 0 [(13,24),(47,41),(127,21),(151,30),(487,11),(8191,101),(524287,68)]) else 
  if tag=57 then (quote s 0 4 0 2 0 [(47,13),(151,13),(8191,45),(524287,30),(810367,20)]) else 
  if tag=159 then (quote s 1048573 2 0 2 0 [(251263,20),(1048447,20)]) else 
  if tag=802 then (quote s 810367 4 0 2 0 [(13,8),(151,7),(487,7),(8191,65),(524287,43)]) else 
  if tag=3440 then (quote s 0 4 0 256 0 [(8191,7316),(524287,4877),(810367,3155)]) else 
  if tag=3190 then (quote s 1048447 2 0 2 0 [(47,9),(151,9),(524287,19),(810367,13)]) else 
  if tag=3236 then (quote s 1048447 2 0 2 0 [(524287,26),(810367,17)]) else 
  if tag=96 then (quote s 1048573 2 0 2 0 [(47,11),(151,11),(810367,16),(1048447,12)]) else 
  if tag=3859 then (quote s 0 12 0 2 0 [(47,82),(151,82),(810367,122),(1048447,94)]) else none
private def state20 : State := follow initial [151,487,6143,8191,28387,131071]
private def pick20 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14806 then (quote s 524287 4 0 2 0 [(13,26),(127,5),(487,26),(6143,26),(8191,39),(131071,7)]) else 
  if tag=4674 then (quote s 1048447 4 0 2 0 [(127,13),(6143,76),(28387,5),(131071,18)]) else 
  if tag=9137 then (quote s 810367 2 0 2 0 [(13,5),(127,5),(487,5),(6143,28),(131071,7)]) else 
  if tag=14185 then (quote s 1048447 2 0 2 0 [(6143,20),(131071,5),(524287,20)]) else 
  if tag=1743 then (quote s 7210297 4 0 2 0 [(127,10),(6143,47),(131071,15),(524287,47)]) else 
  if tag=2877 then (quote s 1572607 4 0 2 0 [(13,21),(127,23),(487,20),(6143,23),(28387,9),(131071,32)]) else 
  if tag=16203 then (quote s 1572607 12 0 2 0 [(13,74),(127,76),(487,62),(6143,76),(28387,27),(131071,105),(524287,28)]) else 
  if tag=15985 then (quote s 2096893 2 0 2 0 [(127,12),(6143,12),(28387,5),(131071,16)]) else 
  if tag=12993 then (quote s 1572607 4 0 2 0 [(127,14),(6143,14),(28387,5),(131071,19),(810367,52)]) else 
  if tag=384 then (quote s 1048573 2 0 2 0 [(6143,24),(131071,6),(810367,16)]) else 
  if tag=2671 then (quote s 0 4 0 2 0 [(127,8),(6143,46),(131071,11),(524287,46)]) else 
  if tag=9081 then (quote s 0 12 0 256 0 [(13,2903),(127,3095),(487,2704),(6143,18487),(28387,1134),(131071,4333),(524287,18484),(1048447,9243)]) else 
  if tag=34 then (quote s 25161727 4 0 2 0 [(127,15),(6143,16),(131071,25),(810367,48)]) else 
  if tag=5760 then (quote s 25161727 4 0 2 0 [(127,17),(6143,19),(131071,28),(810367,53)]) else 
  if tag=15501 then (quote s 4194271 4 0 2 0 [(13,18),(127,31),(6143,31),(28387,30),(131071,21)]) else 
  if tag=11931 then (quote s 0 12 0 2 0 [(127,61),(28387,55),(131071,221),(524287,59)]) else 
  if tag=7282 then (quote s 3241471 2 0 2 0 [(13,5),(127,8),(28387,8),(131071,30)]) else 
  if tag=10863 then (quote s 3241471 4 0 2 0 [(13,11),(127,18),(28387,17),(131071,66),(524287,18)]) else 
  if tag=9639 then (quote s 0 12 0 2 0 [(127,22),(28387,21),(131071,82),(810367,226)]) else 
  if tag=16024 then (quote s 3120643 2 0 4 0 [(127,14),(6143,15),(28387,14),(131071,53)]) else 
  if tag=7811 then (quote s 1572607 2 0 2 0 [(127,6),(6143,6),(131071,8),(810367,20),(1048447,16)]) else 
  if tag=7052 then (quote s 0 12 0 2 0 [(127,31),(6143,184),(28387,12),(131071,44),(810367,119)]) else 
  if tag=1989 then (quote s 1620733 2 0 2 0 [(127,8),(6143,8),(131071,11),(1048447,23)]) else 
  if tag=8440 then (quote s 7210297 12 0 2 0 [(13,51),(127,21),(6143,221),(28387,28),(1048573,7),(4194271,111)]) else 
  if tag=12807 then (quote s 0 4 0 2 0 [(127,5),(28387,5),(131071,19),(524287,5),(810367,51),(1048447,39)]) else 
  if tag=9732 then (quote s 25931743 4 0 2 0 [(127,30),(6143,35),(131071,52)]) else 
  if tag=12516 then (quote s 1620733 4 0 2 0 [(127,9),(28387,9),(131071,31),(810367,5),(1048447,66)]) else 
  if tag=4566 then (quote s 2096893 2 0 2 0 [(127,11),(6143,11),(131071,16),(1620733,5)]) else 
  if tag=10498 then (quote s 2096893 2 0 2 0 [(127,8),(28387,8),(131071,28),(1620733,8)]) else 
  if tag=13796 then (quote s 0 12 0 2 0 [(127,99),(6143,98),(28387,34),(131071,137),(1620733,40)]) else 
  if tag=5312 then (quote s 436206367 4 2147483646 2 0 [(1048573,16),(33554167,37)]) else none
private def state21 : State := follow initial [151,487,6143,8191]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=30672 then (quote s 0 2 524286 2 0 [(13,7),(47,5),(151,9),(487,9),(8191,15)]) else 
  if tag=32345 then (quote s 262111 2 524286 2 0 [(47,9),(6143,5),(8191,7),(101293,6)]) else 
  if tag=28718 then (quote s 0 4 524286 2 0 [(47,17),(6143,9),(8191,49)]) else 
  if tag=19948 then (quote s 0 2 0 2 0 [(13,7),(487,7),(6143,8),(8191,11),(524287,8)]) else 
  if tag=2449 then (quote s 524287 2 0 2 0 [(47,15),(6143,8),(8191,11),(101293,10)]) else 
  if tag=17422 then (quote s 0 4 524286 16 0 [(47,162),(151,35),(6143,79),(101293,103),(262111,134)]) else 
  if tag=17805 then (quote s 0 4 524286 2 0 [(6143,11),(147073,10),(262111,18)]) else 
  if tag=25919 then (quote s 0 2 0 2 0 [(6143,11),(8191,16),(524287,11)]) else 
  if tag=15884 then (quote s 0 2 0 2 0 [(13,10),(487,10),(6143,11),(524287,11)]) else 
  if tag=29439 then (quote s 524287 2 0 2 0 [(47,22),(151,5),(6143,11),(101293,14)]) else 
  if tag=21569 then (quote s 0 4 0 2 0 [(47,39),(151,9),(6143,19),(8191,29),(101293,25),(131071,5),(524287,19)]) else 
  if tag=8571 then (quote s 0 2 0 4 0 [(6143,23),(8191,35),(147073,21),(524287,23)]) else 
  if tag=31122 then (quote s 0 2 0 2 0 [(13,13),(487,13),(6143,13),(524287,13)]) else 
  if tag=1506 then (quote s 524287 12 0 2 0 [(47,161),(127,13),(151,35),(6143,79),(101293,102),(131071,19)]) else 
  if tag=12289 then (quote s 770047 4 0 2 0 [(47,13),(127,5),(151,13),(6143,30),(101293,38),(131071,7),(524287,30)]) else 
  if tag=30288 then (quote s 524287 2 0 2 0 [(6143,20),(131071,5),(147073,18)]) else 
  if tag=4730 then (quote s 1048573 2 0 2 0 [(6143,22),(131071,6),(147073,20)]) else 
  if tag=30581 then (quote s 810343 4 0 2 0 [(47,18),(127,7),(151,18),(6143,41),(131071,10),(524287,41)]) else 
  if tag=22041 then (quote s 0 4 0 2 0 [(127,7),(6143,36),(101293,47),(131071,9),(524287,36)]) else 
  if tag=12487 then (quote s 0 12 0 2 0 [(127,26),(6143,169),(131071,40),(147073,150)]) else 
  if tag=16626 then (quote s 810343 4 0 2 0 [(127,10),(6143,54),(131071,13),(524287,54)]) else 
  if tag=29230 then (quote s 1048573 4 0 2 0 [(47,23),(127,9),(151,23),(6143,54),(131071,13)]) else 
  if tag=32439 then (quote s 1572607 2 0 2 0 [(47,16),(127,6),(151,16),(6143,6),(131071,9)]) else 
  if tag=29197 then (quote s 3120643 4 0 2 0 [(127,6),(6143,23),(39103,5),(131071,85)]) else none
private def state22 : State := follow initial [151,487,6143]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3426 then (quote s 786271 2 0 2 0 [(13,7),(15583,13),(131071,5),(524287,20)]) else 
  if tag=3334 then (quote s 1048573 2 0 2 0 [(13,10),(15583,25),(131071,9)]) else 
  if tag=1519 then (quote s 0 4 0 2 0 [(13,16),(15583,36),(56773,7),(131071,13),(524287,53)]) else 
  if tag=176 then (quote s 1620631 4 0 2 0 [(13,6),(15583,74),(131071,33),(524287,9)]) else 
  if tag=571 then (quote s 1620631 4 0 2 0 [(13,5),(127,10),(15583,60),(24571,10),(131071,27)]) else 
  if tag=2165 then (quote s 0 4 0 2 0 [(131071,56),(524287,15),(1620631,20)]) else none
private def state23 : State := follow initial [151,487,7247,8191,15583,131071,463807,1994623,4194271,33554167]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=498 then (quote s 207440791 2 2147483646 2 0 [(13,5),(463807,5),(1994623,24),(33554167,7)]) else 
  if tag=2515 then (quote s 2147483647 2 0 2 0 [(13,6),(127,6),(463807,6),(1994623,6),(98554111,12)]) else 
  if tag=4077 then (quote s 1073733343 2 2147483646 2 0 [(47,7),(127,7),(8191,7),(463807,6),(1994623,6)]) else 
  if tag=1499 then (quote s 2147483647 2 0 2 0 [(127,8),(1994623,9),(98554111,16)]) else 
  if tag=2719 then (quote s 2147483647 2 0 2 0 [(13,8),(127,8),(463807,8),(1994623,8),(98554111,16)]) else 
  if tag=3690 then (quote s 1576865791 4 2147483646 2 0 [(127,19),(463807,10),(1994623,14)]) else 
  if tag=1014 then (quote s 0 2 0 2 0 [(13,8),(127,8),(463807,8),(1994623,8),(98554111,15)]) else 
  if tag=2612 then (quote s 25229852671 2 0 2 0 [(463807,13),(255311743,23)]) else 
  if tag=2196 then (quote s 0 4 0 2 0 [(127,23),(1994623,24),(33554167,6),(98554111,46)]) else 
  if tag=2517 then (quote s 0 12 0 2 0 [(13,65),(127,63),(463807,66),(1994623,66),(98554111,128)]) else none
private def state24 : State := follow initial [151,487,7247,8191,15583,131071,524287,1048447]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=6139 then (quote s 33292033 4 0 4 0 [(13,90),(47,17),(127,41),(7247,42),(15583,10),(131071,77),(1048447,19)]) else 
  if tag=7436 then (quote s 1744827031 2 2147483646 2 0 [(13,5),(47,6),(127,7),(16777183,5)]) else 
  if tag=9892 then (quote s 2147483647 2 0 16 0 [(47,100),(127,142),(7247,41),(1048447,71),(16777183,92)]) else 
  if tag=512 then (quote s 2147483647 4 0 2 0 [(13,18),(47,32),(127,32),(15583,6),(1048447,21),(16777183,21)]) else 
  if tag=12204 then (quote s 2147483647 2 0 2 0 [(13,9),(47,13),(127,14),(7247,5),(15583,5),(1048447,8),(16777183,10)]) else 
  if tag=8642 then (quote s 2147483647 2 0 2 0 [(127,23),(1048447,12)]) else 
  if tag=14330 then (quote s 3154110403 4 0 2 0 [(47,18),(127,62),(7247,18),(1048447,31)]) else 
  if tag=15817 then (quote s 2147483647 2 0 2 0 [(47,6),(127,19),(7247,6),(1048447,9)]) else 
  if tag=3590 then (quote s 3154110403 2 0 2 0 [(13,8),(47,5),(127,25),(15583,5),(1048447,16)]) else 
  if tag=14672 then (quote s 2562719743 12 0 2 0 [(13,55),(47,100),(127,122),(7247,44),(15583,35),(1048447,71),(16777183,65),(536866807,12)]) else 
  if tag=9099 then (quote s 0 12 0 2 0 [(47,69),(127,192),(7247,41),(15583,33),(1048447,96)]) else none
private def state25 : State := follow initial [151,487,7247,8191,15583,131071,524287,1048573]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2788 then (quote s 47859187 2 0 2 0 [(13,12),(47,11),(8191,11),(131071,20)]) else 
  if tag=855 then (quote s 474939391 2 2147483646 2 0 [(47,6),(127,5),(8191,6),(1048573,8),(13631383,11)]) else 
  if tag=3197 then (quote s 0 2 0 16 0 [(13,137),(47,130),(8191,113)]) else 
  if tag=2191 then (quote s 0 12 2147483646 2 0 [(47,68),(8191,68),(131071,125),(47859187,94)]) else 
  if tag=3260 then (quote s 865592857 2 2147483646 2 0 [(1048573,8),(98554111,10)]) else none
private def state26 : State := follow initial [151,487,7247,8191,15583,131071]
private def pick26 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2166 then (quote s 1241551 2 0 2 0 [(13,9),(47,6),(15583,22),(131071,8)]) else 
  if tag=5410 then (quote s 1994623 2 0 4 0 [(47,17),(15583,17),(131071,22),(1048447,47)]) else 
  if tag=1367 then (quote s 4194271 2 0 2 0 [(7247,12),(524287,14),(1620631,18)]) else 
  if tag=2545 then (quote s 4194271 2 0 2 0 [(13,8),(7247,11),(131071,8),(524287,12)]) else 
  if tag=5490 then (quote s 0 2 0 16 0 [(13,41),(7247,57),(131071,249),(524287,67)]) else 
  if tag=6087 then (quote s 13631383 2 0 2 0 [(13,6),(127,7),(7247,27),(131071,9)]) else 
  if tag=5504 then (quote s 16777183 2 0 256 0 [(47,530),(7247,3518),(8191,530),(4194271,2075)]) else 
  if tag=6274 then (quote s 51860197 12 2147483646 2 0 [(13,114),(47,112),(127,7),(8191,90),(463807,8),(1994623,62),(4194271,13)]) else 
  if tag=3141 then (quote s 0 2 0 2 0 [(7247,19),(524287,22),(4194271,11)]) else none
private def state27 : State := follow initial [151,487,7247,8191,15583,262111]
private def pick27 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=798 then (quote s 524287 2 0 2 0 [(13,6),(47,25),(127,5),(15583,8)]) else 
  if tag=2752 then (quote s 770047 2 0 4 0 [(13,19),(47,15),(127,15),(15583,25),(524287,38)]) else none
private def state28 : State := follow initial [151,487,7247,8191,16381,131071,463807]
private def pick28 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3872 then (quote s 1241551 2 0 2 0 [(13,8),(47,9),(487,8),(16381,9),(131071,12)]) else 
  if tag=2460 then (quote s 3241471 2 0 16 0 [(13,45),(16381,55),(131071,272),(524287,73)]) else 
  if tag=2201 then (quote s 3079627 2 0 2 0 [(16381,6),(131071,28),(524287,8),(810367,5)]) else 
  if tag=3741 then (quote s 16777183 2 0 16 0 [(127,61),(16381,228),(131071,93)]) else 
  if tag=3072 then (quote s 16777183 2 0 4 0 [(127,9),(16381,52),(4194271,35)]) else none
private def state29 : State := follow initial [151,487,7247,8191]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1704 then (quote s 524287 2 0 2 0 [(47,16),(8191,12),(15583,5)]) else 
  if tag=1572 then (quote s 524287 2 0 2 0 [(13,5),(47,20),(127,5),(8191,15),(15583,6)]) else 
  if tag=1845 then (quote s 0 4 0 2 0 [(13,11),(47,44),(127,9),(8191,32),(15583,14),(524287,22)]) else 
  if tag=2967 then (quote s 0 2 0 2 0 [(13,8),(47,16),(487,8),(524287,8)]) else 
  if tag=3541 then (quote s 810367 4 0 2 0 [(13,22),(47,23),(127,19),(487,8),(16381,9),(131071,12),(524287,49)]) else 
  if tag=1889 then (quote s 0 12 0 2 0 [(47,162),(7247,5),(8191,119),(524287,79)]) else 
  if tag=405 then (quote s 770047 4 0 2 0 [(13,15),(47,12),(127,11),(8191,43),(15583,20),(524287,29)]) else 
  if tag=3746 then (quote s 0 2 0 2 0 [(13,10),(47,20),(127,5),(487,10),(524287,10)]) else 
  if tag=292 then (quote s 810367 2 0 4 0 [(13,11),(487,11),(131071,17),(524287,72)]) else 
  if tag=1386 then (quote s 1048573 2 0 2 0 [(47,6),(16381,6),(131071,8),(810367,21)]) else 
  if tag=215 then (quote s 770047 4 0 2 0 [(8191,61),(524287,41)]) else 
  if tag=4071 then (quote s 0 4 0 2 0 [(8191,50),(15583,18),(524287,34)]) else 
  if tag=2900 then (quote s 0 4 0 2 0 [(13,10),(8191,53),(15583,25),(524287,36)]) else 
  if tag=2648 then (quote s 1048573 4 0 2 0 [(7247,6),(16381,6),(131071,27),(524287,8),(810367,73)]) else 
  if tag=203 then (quote s 0 4 0 2 0 [(47,16),(7247,5),(16381,17),(131071,22),(810367,61)]) else 
  if tag=3778 then (quote s 1620733 2 0 4 0 [(7247,15),(16381,13),(131071,64),(810367,11)]) else 
  if tag=1274 then (quote s 33548287 4 0 2 0 [(127,32),(7247,7),(16381,22),(131071,50),(770047,14)]) else 
  if tag=2229 then (quote s 195591937 4 2147483646 2 0 [(127,8),(1048573,13),(67108351,60)]) else 
  if tag=383 then (quote s 195591937 2 2147483646 2 0 [(7247,18),(67108351,19)]) else none
private def state30 : State := follow initial [151,487,8191,15583,16381,28387]
private def pick30 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=513 then (quote s 0 2 524286 2 9 [(13,5),(127,9),(15583,5),(16381,5),(56773,8)]) else 
  if tag=2187 then (quote s 0 4 524286 2 0 [(56773,24),(93497,28)]) else 
  if tag=2951 then (quote s 0 2 0 2 0 [(13,7),(15583,13),(48767,6),(131071,5),(524287,20)]) else 
  if tag=253 then (quote s 1048573 4 0 2 0 [(13,19),(15583,55),(48767,22),(131071,18),(524287,5)]) else 
  if tag=242 then (quote s 0 4 0 2 0 [(13,8),(16381,9),(48767,54),(131071,45)]) else none
private def state31 : State := follow initial [151,487,8191]
private def pick31 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=14026 then (quote s 16381 2 131070 2 9 [(13,8),(47,15),(127,6),(151,12),(487,7)]) else 
  if tag=332 then (quote s 28387 2 131070 2 9 [(13,9),(47,9),(127,8)]) else 
  if tag=25671 then (quote s 28387 2 131070 2 9 [(13,11),(47,6),(127,8),(487,10)]) else 
  if tag=25521 then (quote s 0 2 131070 2 9 [(127,9),(8191,5),(15583,5),(28387,13)]) else 
  if tag=24678 then (quote s 48767 2 131070 2 0 [(13,11),(487,11),(28387,13)]) else 
  if tag=1542 then (quote s 770047 2 0 2 0 [(47,6),(11777,9),(15583,15),(16381,5)]) else 
  if tag=11774 then (quote s 0 12 131070 2 0 [(13,70),(487,70),(28387,78)]) else 
  if tag=23640 then (quote s 0 4 524286 2 0 [(13,18),(151,12),(15583,10),(18047,41)]) else none
private def state32 : State := follow initial [151,487]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1560 then (quote s 8191 2 0 2 6 [(13,5),(47,8),(151,8),(487,17)]) else 
  if tag=1147 then (quote s 18047 2 131070 4 18 [(13,23),(47,11),(127,16),(487,20),(4831,9)]) else 
  if tag=768 then (quote s 262111 4 524286 2 0 [(5843,22),(8191,14)]) else 
  if tag=2828 then (quote s 131071 2 524286 2 0 [(13,6),(47,6),(151,6),(8191,16)]) else 
  if tag=1647 then (quote s 0 2 524286 2 0 [(13,6),(47,6),(151,6),(5843,7),(8191,17)]) else 
  if tag=1633 then (quote s 524287 2 0 2 0 [(8191,28),(15583,10),(131071,5)]) else 
  if tag=2615 then (quote s 251263 4 524286 2 0 [(47,17),(8191,48)]) else 
  if tag=263 then (quote s 0 4 0 2 0 [(127,5),(5843,7),(8191,55),(524287,37)]) else 
  if tag=2132 then (quote s 0 12 524286 2 0 [(47,41),(3623,135),(101293,26),(131071,5)]) else 
  if tag=3303 then (quote s 1048447 12 0 2 0 [(151,6),(15583,111),(131071,50),(524287,211)]) else 
  if tag=769 then (quote s 0 2 0 2 0 [(8191,22),(524287,15)]) else 
  if tag=3455 then (quote s 0 12 524286 2 0 [(47,52),(8191,152),(131071,6),(251263,14)]) else 
  if tag=887 then (quote s 0 4 0 2 0 [(127,26),(5843,52),(28387,16),(524287,16)]) else 
  if tag=3574 then (quote s 0 4 0 2 0 [(127,7),(5843,15),(131071,17),(524287,69)]) else 
  if tag=2325 then (quote s 0 12 0 2 0 [(8191,217),(131071,34),(524287,145)]) else 
  if tag=2722 then (quote s 1994623 2 0 2 0 [(131071,13),(1048447,28)]) else 
  if tag=3290 then (quote s 2968243 4 0 2 0 [(5843,40),(131071,57),(524287,16)]) else none
private def state33 : State := follow initial [151,563,1663,131071,524287,3405823,4194271]
private def pick33 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=1761 then (quote s 16777183 2 0 2 0 [(61,11),(151,11),(563,17),(4194271,12)]) else 
  if tag=5056 then (quote s 21763327 2 0 16 0 [(563,151),(4194271,193),(7995391,38)]) else 
  if tag=7094 then (quote s 16777183 2 0 2 0 [(61,20),(127,6),(4194271,22)]) else 
  if tag=1712 then (quote s 21763327 2 0 2 0 [(61,15),(127,5),(563,13),(4194271,16)]) else 
  if tag=7882 then (quote s 36896767 4 2147483646 2 0 [(563,67),(7995391,39),(33554167,7)]) else 
  if tag=66 then (quote s 1023410041 4 2147483646 4 0 [(127,20),(151,50),(3405823,11),(4194271,48),(9224191,27)]) else 
  if tag=4383 then (quote s 1266669841 2 2147483646 4 0 [(127,13),(9224191,17)]) else 
  if tag=3420 then (quote s 0 4 0 2 0 [(127,50),(151,28),(3405823,24),(7995391,20),(36896767,9)]) else none
private def state34 : State := follow initial [151,563,1663,131071,524287,4194271]
private def pick34 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=60 then (quote s 7995391 2 0 2 0 [(61,7),(151,7),(563,19),(1663,6),(524287,11),(4194271,6)]) else 
  if tag=1247 then (quote s 7995391 2 0 2 0 [(61,10),(1663,8),(524287,16),(4194271,8)]) else 
  if tag=491 then (quote s 9432061 2 0 2 0 [(563,7),(1663,5),(524287,16),(4194271,8)]) else 
  if tag=71 then (quote s 7995391 4 0 2 0 [(61,12),(151,13),(563,45),(524287,27),(4194271,14)]) else 
  if tag=3395 then (quote s 9224191 4 0 2 0 [(151,14),(563,19),(1663,10),(524287,28),(4194271,14),(7995391,44)]) else 
  if tag=2150 then (quote s 9432061 4 0 4 0 [(563,40),(524287,101),(4194271,51)]) else 
  if tag=3366 then (quote s 15990781 4 0 2 0 [(151,8),(1663,20),(524287,53),(4194271,27),(7995391,6)]) else 
  if tag=1375 then (quote s 9432061 2 0 2 0 [(1663,8),(524287,24),(4194271,12)]) else 
  if tag=2497 then (quote s 16777183 2 0 16 0 [(563,73),(1663,58),(4194271,93),(9432061,155)]) else 
  if tag=2312 then (quote s 15990781 4 0 2 0 [(151,17),(563,28),(524287,39),(4194271,20)]) else 
  if tag=146 then (quote s 15990781 2 0 2 0 [(151,5),(1663,6),(524287,19),(4194271,10)]) else 
  if tag=4075 then (quote s 18864121 4 0 2 0 [(1663,29),(4194271,46),(9432061,21)]) else 
  if tag=997 then (quote s 16777183 2 0 2 0 [(151,7),(1663,15),(4194271,20)]) else 
  if tag=1467 then (quote s 18864121 2 0 2 0 [(563,13),(1663,10),(4194271,16),(9432061,8)]) else 
  if tag=106 then (quote s 16777183 2 0 2 0 [(151,12),(563,18),(4194271,13)]) else 
  if tag=2733 then (quote s 0 2 0 2 0 [(151,5),(1663,8),(524287,24),(4194271,12)]) else 
  if tag=233 then (quote s 33554167 2 0 2 0 [(563,19),(1663,15),(18864121,8)]) else 
  if tag=3844 then (quote s 0 12 2147483646 2 0 [(127,5),(563,155),(1663,122),(18864121,66),(33554167,7)]) else 
  if tag=831 then (quote s 1073733343 4 2147483646 2 0 [(127,12),(9224191,17),(9432061,16)]) else none
private def state35 : State := follow initial [151,563,1663,131071,524287]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1196 then (quote s 6758431 2 0 2 0 [(61,24),(151,5),(563,13),(1663,5),(524287,8)]) else 
  if tag=2663 then (quote s 16777183 4 0 2 0 [(61,26),(151,24),(563,41),(131071,13)]) else 
  if tag=2522 then (quote s 7995391 2 0 2 0 [(61,6),(151,7),(563,21),(524287,12)]) else 
  if tag=26 then (quote s 4716031 2 0 2 0 [(61,29),(1663,5),(524287,10)]) else 
  if tag=2147 then (quote s 6758431 4 0 2 0 [(127,5),(563,31),(1663,6),(131071,5),(524287,19),(4716031,49)]) else 
  if tag=1961 then (quote s 0 4 0 2 0 [(61,51),(151,9),(563,28),(524287,17)]) else 
  if tag=1628 then (quote s 36896767 2 0 4 0 [(563,30),(131071,41),(7995391,17)]) else 
  if tag=3436 then (quote s 7995391 2 0 2 0 [(61,9),(131071,5),(524287,20)]) else 
  if tag=1947 then (quote s 9432061 2 0 2 0 [(127,5),(563,8),(131071,5),(524287,19)]) else 
  if tag=2859 then (quote s 9224191 12 0 2 0 [(127,15),(151,39),(563,73),(131071,34),(524287,97),(7995391,152)]) else 
  if tag=1576 then (quote s 21763327 4 0 2 0 [(61,38),(563,32),(131071,20)]) else 
  if tag=3291 then (quote s 9224191 4 0 2 0 [(563,9),(131071,6),(524287,22),(4716031,58)]) else 
  if tag=40 then (quote s 16777183 4 0 2 0 [(127,11),(563,25),(131071,21),(9432061,52)]) else 
  if tag=127 then (quote s 0 4 0 2 0 [(1663,12),(131071,9),(524287,38),(9432061,31)]) else 
  if tag=3415 then (quote s 345492577 2 2147483646 2 0 [(61,9),(67108351,21)]) else 
  if tag=3133 then (quote s 18864121 4 0 2 0 [(127,16),(563,38),(131071,34),(9432061,22)]) else 
  if tag=3914 then (quote s 0 4 0 2 0 [(131071,11),(524287,45),(9432061,37)]) else 
  if tag=2108 then (quote s 2147483647 2 0 2 0 [(61,8),(151,5),(9224191,22),(67108351,7)]) else 
  if tag=107 then (quote s 36896767 12 2147483646 2 0 [(563,101),(131071,139),(18864121,99)]) else none
private def state36 : State := follow initial [151,563,1663]
private def pick36 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2429 then (quote s 1360207 2 0 2 0 [(61,7),(127,13),(151,5),(1663,17),(131071,8)]) else 
  if tag=3622 then (quote s 0 4 0 16 0 [(61,116),(127,230),(1663,316),(131071,138)]) else 
  if tag=2976 then (quote s 36896767 2 0 16 0 [(151,33),(563,68),(131071,93),(499711,156)]) else 
  if tag=3032 then (quote s 21763327 2 0 4 0 [(563,27),(499711,27),(4194271,34)]) else none
private def state37 : State := follow initial [151,563,2251,8191,72031]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1400 then (quote s 144061 2 524286 2 0 [(13,6),(61,9),(151,6),(8191,16)]) else 
  if tag=15819 then (quote s 251263 4 524286 2 0 [(13,6),(61,25),(127,6),(8191,47)]) else 
  if tag=2528 then (quote s 251263 4 524286 2 0 [(13,5),(61,21),(127,5),(8191,41)]) else 
  if tag=9001 then (quote s 262111 4 524286 4 0 [(13,15),(61,69),(127,15),(8191,33)]) else 
  if tag=3208 then (quote s 0 12 524286 256 0 [(61,8428),(8191,16068),(251263,1397)]) else 
  if tag=14496 then (quote s 0 12 524286 2 0 [(61,97),(131071,8),(251263,16),(262111,52)]) else 
  if tag=3715 then (quote s 0 2 0 2 0 [(8191,16),(251263,6),(524287,11)]) else none
private def state38 : State := follow initial [151,563,2251,8191]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3951 then (quote s 0 2 524286 2 0 [(13,6),(61,8),(151,5),(2251,6),(8191,15)]) else 
  if tag=2010 then (quote s 524287 2 0 2 0 [(151,5),(2251,5),(8191,25)]) else 
  if tag=336 then (quote s 2719207 2 0 2 0 [(13,10),(151,7),(2251,6),(31231,6),(131071,13)]) else 
  if tag=346 then (quote s 1048447 2 0 2 0 [(13,5),(151,9),(2251,9),(31231,5),(131071,7),(524287,28)]) else 
  if tag=190 then (quote s 0 2 0 2 0 [(8191,17),(251263,6),(524287,12)]) else 
  if tag=72 then (quote s 1048573 2 0 2 0 [(13,7),(151,12),(2251,11),(31231,5),(131071,9),(1048447,19)]) else 
  if tag=1871 then (quote s 2096893 4 0 2 0 [(13,23),(151,37),(2251,30),(31231,13),(131071,28)]) else 
  if tag=3048 then (quote s 2719207 4 0 2 0 [(13,31),(151,25),(2251,15),(31231,17),(131071,37)]) else none
private def state39 : State := follow initial [151,563,3301,8191,9007,18013,131071,144103]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=118 then (quote s 0 4 0 2 0 [(61,45),(151,9),(3301,24),(131071,25),(144103,6)]) else 
  if tag=2704 then (quote s 1048447 2 0 2 0 [(61,10),(3301,8),(131071,7),(524287,27)]) else 
  if tag=610 then (quote s 1048573 2 0 16 0 [(61,110),(151,36),(3301,81),(131071,69),(1048447,146)]) else 
  if tag=1628 then (quote s 2096893 12 0 2 0 [(151,6),(131071,248),(144103,60),(499711,26),(524287,66)]) else 
  if tag=48 then (quote s 1610887 12 0 2 0 [(61,95),(151,23),(3301,11),(131071,83),(144103,20),(1048447,176)]) else 
  if tag=3805 then (quote s 63963007 4 0 2 0 [(151,22),(131071,61),(144103,14),(499711,22)]) else 
  if tag=3857 then (quote s 127926013 2 2147483646 2 0 [(144103,23),(67108351,14)]) else 
  if tag=1952 then (quote s 295122943 4 2147483646 4 0 [(151,16),(3301,13),(2096893,12),(67108351,127)]) else none
private def state40 : State := follow initial [151,563,3301,8191,9007,18013]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1656 then (quote s 0 4 524286 2 0 [(61,28),(262111,15)]) else 
  if tag=3327 then (quote s 0 4 0 2 0 [(131071,12),(294751,34),(524287,51)]) else 
  if tag=2758 then (quote s 1048573 12 0 2 0 [(131071,89),(294751,251),(524287,24)]) else none
private def state41 : State := follow initial [151,563,3301,8191,9007]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2840 then (quote s 262111 2 524286 2 0 [(61,13),(8191,6)]) else 
  if tag=3329 then (quote s 0 2 524286 2 0 [(61,9),(8191,17)]) else 
  if tag=1330 then (quote s 0 12 524286 2 0 [(61,92),(151,5),(262111,49)]) else 
  if tag=2911 then (quote s 1048573 4 0 2 0 [(16381,6),(131071,26),(294751,73),(524287,7)]) else 
  if tag=1850 then (quote s 0 4 0 2 0 [(8191,43),(131071,7),(294751,19),(524287,29)]) else 
  if tag=3547 then (quote s 1048573 2 0 2 0 [(131071,10),(294751,29)]) else 
  if tag=2093 then (quote s 0 4 0 2 0 [(9007,6),(131071,96),(499711,11)]) else none
private def state42 : State := follow initial [151,563,4831,6343]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3824 then (quote s 524287 2 0 2 0 [(8191,15),(154591,13)]) else 
  if tag=3721 then (quote s 1048447 2 0 2 0 [(127,8),(9007,8),(131071,6),(524287,22)]) else 
  if tag=3391 then (quote s 1048447 2 0 2 0 [(127,6),(9007,6),(154591,20),(524287,16)]) else 
  if tag=3779 then (quote s 0 12 0 2 0 [(127,59),(4831,5),(9007,58),(131071,40),(524287,169),(1048447,85)]) else 
  if tag=1652 then (quote s 1048573 2 0 2 0 [(127,7),(9007,7),(154591,24),(1048447,10)]) else 
  if tag=3226 then (quote s 0 4 0 2 0 [(127,27),(4831,27),(6343,8),(9007,15),(4194271,34)]) else 
  if tag=1509 then (quote s 16777183 4 0 2 0 [(127,31),(4831,31),(6343,9),(9007,17),(4194271,38)]) else 
  if tag=3136 then (quote s 0 12 0 2 0 [(127,49),(9007,49),(154591,180),(1048447,71)]) else 
  if tag=621 then (quote s 19633183 4 0 2 0 [(4831,6),(6343,14),(9007,27),(4194271,63)]) else none
private def state43 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1048447,1048573,1178641,18301207]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2631 then (quote s 109051903 4 2147483646 2 0 [(13,16),(1048573,16),(1178641,52),(18301207,15)]) else none
private def state44 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287,1048447,1048573]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1644 then (quote s 2096893 2 0 16 0 [(13,34),(61,174),(131071,207)]) else 
  if tag=2302 then (quote s 33292033 2 0 2 0 [(13,13),(18013,6),(131071,19),(1048447,6),(1178641,8)]) else 
  if tag=3772 then (quote s 7995391 2 0 2 0 [(13,11),(61,7),(127,7),(9661,8),(18013,7),(131071,8)]) else 
  if tag=2708 then (quote s 16075903 4 0 2 0 [(13,11),(61,30),(127,31),(9661,5),(18013,27),(4194271,31)]) else 
  if tag=3325 then (quote s 13631383 12 0 2 0 [(13,67),(127,62),(9661,58),(18013,48),(131071,41),(7995391,188)]) else 
  if tag=303 then (quote s 18301207 2 0 2 0 [(61,19),(127,6),(4194271,20),(16075903,6)]) else 
  if tag=757 then (quote s 127602487 2 0 2 0 [(13,10),(127,9),(18013,8),(1048573,10),(2096893,5)]) else 
  if tag=1796 then (quote s 128607223 2 0 2 0 [(127,8),(18013,8),(2096893,5),(7995391,30)]) else 
  if tag=3564 then (quote s 0 12 2147483646 2 0 [(13,185),(1048573,37),(4194271,9),(7995391,127),(18301207,35)]) else 
  if tag=3466 then (quote s 0 2 0 2 0 [(13,18),(127,9),(9661,9),(18013,7),(7995391,13)]) else 
  if tag=3766 then (quote s 532610821 2 2147483646 2 0 [(127,5),(1048573,7),(511705021,15)]) else none
private def state45 : State := follow initial [151,563,4831,8191,9007,9661,18013,131071,524287]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2474 then (quote s 1178641 2 0 2 0 [(61,11),(131071,13),(1048447,28)]) else 
  if tag=3180 then (quote s 0 12 0 2 0 [(61,155),(127,26),(18013,20),(131071,184)]) else 
  if tag=2375 then (quote s 0 2 0 2 0 [(131071,24),(524287,7),(1178641,10)]) else 
  if tag=2073 then (quote s 2096893 12 0 2 0 [(61,123),(127,20),(18013,16),(131071,147),(524287,40),(1004743,70)]) else 
  if tag=2770 then (quote s 0 4 0 2 0 [(61,41),(127,6),(18013,6),(131071,49),(1004743,24)]) else 
  if tag=2309 then (quote s 2096893 2 0 2 0 [(131071,21),(524287,6),(1178641,9)]) else 
  if tag=3143 then (quote s 7995391 4 0 2 0 [(61,14),(127,14),(18013,13),(131071,9),(524287,29),(1004743,51)]) else 
  if tag=1633 then (quote s 4194271 2 0 2 0 [(13,7),(127,5),(18013,5),(131071,7),(524287,11),(1178641,17)]) else 
  if tag=2608 then (quote s 18301207 2 0 2 0 [(61,16),(127,5),(4194271,18)]) else 
  if tag=1971 then (quote s 9429127 2 0 2 0 [(127,9),(18013,9),(524287,19),(4194271,10)]) else 
  if tag=137 then (quote s 15990781 2 0 2 0 [(127,10),(18013,10),(131071,6),(524287,21)]) else 
  if tag=2896 then (quote s 18301207 4 0 2 0 [(61,50),(127,15),(4194271,55)]) else 
  if tag=3997 then (quote s 255852511 2 2147483646 2 0 [(127,16),(18013,13),(2096893,8),(33554167,9)]) else 
  if tag=3379 then (quote s 0 2 2147483646 2 0 [(61,7),(127,15),(18013,12),(2096893,8),(33554167,9)]) else 
  if tag=1560 then (quote s 0 4 0 2 0 [(131071,61),(7995391,26),(18301207,7)]) else 
  if tag=2584 then (quote s 1023410041 4 2147483646 2 0 [(127,11),(33554167,44)]) else none
private def state46 : State := follow initial [151,563,4831,8191,9007,9661,18013,144103,499711,524287,1048447,2096893]
private def pick46 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2600 then (quote s 18445183 4 0 2 0 [(13,34),(127,9),(9661,9),(144103,22),(499711,52)]) else 
  if tag=170 then (quote s 63963007 2 0 2 0 [(144103,11),(16075903,27)]) else 
  if tag=1810 then (quote s 128607223 4 2147483646 16 0 [(127,119),(144103,454),(2096893,117),(63963007,70)]) else 
  if tag=2301 then (quote s 127926013 2 2147483646 2 0 [(127,7),(144103,26),(2096893,7)]) else 
  if tag=2765 then (quote s 127926013 2 2147483646 2 0 [(127,10),(2096893,10),(18445183,5),(63963007,6)]) else none
private def state47 : State := follow initial [151,563,4831,8191,9007,9661,18013,144103]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10619 then (quote s 805687 4 0 2 0 [(13,9),(61,21),(8191,45),(9661,24)]) else 
  if tag=2570 then (quote s 0 4 0 2 0 [(61,46),(144103,14),(1004743,26)]) else 
  if tag=9808 then (quote s 1048573 2 0 2 0 [(61,11),(1004743,6),(1048447,26)]) else 
  if tag=14217 then (quote s 1178641 2 0 2 0 [(61,12),(1048447,29)]) else 
  if tag=2659 then (quote s 2096893 4 0 2 0 [(61,52),(144103,16),(1004743,30)]) else 
  if tag=12139 then (quote s 295122943 2 2147483646 2 0 [(127,7),(2096893,7),(255852511,24)]) else 
  if tag=8042 then (quote s 532610821 2 2147483646 2 0 [(1048573,7),(511705021,14)]) else none
private def state48 : State := follow initial [151,563,4831,8191,9007,9661,18013]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=167 then (quote s 805687 12 0 2 0 [(13,29),(61,87),(8191,174),(9661,93),(131071,28)]) else 
  if tag=3603 then (quote s 0 2 0 2 0 [(13,6),(61,7),(127,6),(8191,14),(9661,6),(524287,9)]) else 
  if tag=1995 then (quote s 1178641 2 0 2 0 [(61,20),(131071,24)]) else 
  if tag=1242 then (quote s 0 2 0 2 0 [(13,6),(8191,17),(9661,6),(524287,11)]) else 
  if tag=3386 then (quote s 0 2 0 2 0 [(13,5),(9661,5),(131071,29),(524287,8)]) else 
  if tag=1225 then (quote s 18301207 4 0 2 0 [(13,21),(127,21),(18013,10),(131071,50),(1178641,14)]) else 
  if tag=1313 then (quote s 2096893 2 0 2 0 [(131071,25),(1004743,12)]) else 
  if tag=2664 then (quote s 4194271 4 0 2 0 [(127,17),(18013,14),(131071,11),(499711,13),(1004743,59)]) else none
private def state49 : State := follow initial [151,563,4831,8191,9007]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=330 then (quote s 16381 4 131070 2 0 [(13,5),(61,28),(4831,7),(8191,6),(9007,52)]) else 
  if tag=2970 then (quote s 18013 2 131070 2 0 [(61,22),(4831,5)]) else 
  if tag=319 then (quote s 1004743 4 0 2 0 [(8191,65),(15493,20)]) else 
  if tag=2844 then (quote s 131071 2 524286 2 0 [(4831,9),(8191,9),(18013,9)]) else 
  if tag=42 then (quote s 0 2 524286 2 0 [(4831,12),(8191,12),(18013,12)]) else 
  if tag=719 then (quote s 0 4 524286 2 0 [(13,22),(8191,39),(9007,22)]) else 
  if tag=132 then (quote s 805687 4 0 2 0 [(13,10),(61,27),(127,13),(9007,13),(9661,29),(524287,38)]) else 
  if tag=3455 then (quote s 0 2 0 2 0 [(16381,8),(234181,9),(524287,10),(7995391,16)]) else 
  if tag=1258 then (quote s 0 2 0 2 0 [(154591,20),(524287,15)]) else 
  if tag=1975 then (quote s 2473453 4 0 2 0 [(13,31),(16381,9),(31231,28),(131071,45),(144103,11)]) else 
  if tag=501 then (quote s 3248023 12 0 2 0 [(13,37),(127,13),(16381,47),(131071,232),(144103,57)]) else 
  if tag=1420 then (quote s 4194271 2 0 2 0 [(127,5),(16381,16),(131071,6),(144103,19)]) else none
private def state50 : State := follow initial [151,563]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=369 then (quote s 0 12 131070 2 0 [(13,5),(61,47),(127,22),(563,175),(8191,96)]) else 
  if tag=2448 then (quote s 16381 2 131070 4 0 [(61,23),(3301,46)]) else 
  if tag=29 then (quote s 18013 2 0 2 0 [(61,10),(3301,19)]) else 
  if tag=3211 then (quote s 15493 2 131070 2 0 [(61,12),(9007,21)]) else 
  if tag=747 then (quote s 0 4 131070 2 0 [(61,35),(18013,8),(26407,20)]) else none
private def state51 : State := follow initial [151,751,1523,4831,6091,91621,131071]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1409 then (quote s 1236727 2 0 2 0 [(13,5),(6091,11),(91621,5),(131071,20),(524287,6)]) else 
  if tag=784 then (quote s 0 2 0 2 0 [(13,5),(4831,5),(131071,21),(194911,6),(524287,6)]) else none
private def state52 : State := follow initial [151,751,1523,4831,6091]
private def pick52 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1331 then (quote s 499711 4 524286 2 0 [(13,10),(6091,10),(154591,16)]) else 
  if tag=101 then (quote s 0 2 0 2 0 [(13,7),(6091,7),(91621,12),(154591,11),(524287,9)]) else 
  if tag=3835 then (quote s 0 4 0 2 0 [(751,7),(131071,10),(154591,50),(524287,39)]) else 
  if tag=3684 then (quote s 1236727 2 0 2 0 [(751,13),(6091,10),(131071,18)]) else 
  if tag=2188 then (quote s 2473453 2 0 2 0 [(751,11),(6091,9),(131071,16),(524287,5)]) else 
  if tag=3216 then (quote s 0 12 0 2 0 [(751,96),(6091,76),(131071,141),(524287,38)]) else 
  if tag=642 then (quote s 12474367 2 0 2 0 [(131071,12),(6152191,26)]) else none
private def state53 : State := follow initial [151,751,1523,4831]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=30543 then (quote s 131071 2 524286 256 0 [(13,553),(61,1122),(1523,553),(4831,2266)]) else 
  if tag=29283 then (quote s 31231 4 131070 2 0 [(13,10),(61,17),(751,9),(4831,15),(8191,14)]) else 
  if tag=21548 then (quote s 131071 2 524286 2 0 [(4831,14),(8191,13)]) else 
  if tag=31044 then (quote s 154591 4 524286 4 0 [(13,32),(61,58),(1523,25),(6007,16)]) else 
  if tag=13273 then (quote s 0 4 0 2 0 [(13,6),(61,36),(751,23),(1523,6),(4831,20),(16381,7),(131071,34)]) else 
  if tag=10013 then (quote s 524287 4 0 256 0 [(61,1669),(751,1355),(154591,10785)]) else 
  if tag=11399 then (quote s 0 4 524286 4 0 [(13,19),(1523,19),(4831,77),(8191,73)]) else 
  if tag=17529 then (quote s 0 4 0 2 0 [(13,10),(751,58),(1523,13),(16381,17),(154591,10),(499711,9)]) else 
  if tag=21031 then (quote s 6152191 12 0 2 0 [(13,32),(61,197),(751,5),(1523,37),(16381,47),(154591,25),(524287,63)]) else 
  if tag=7355 then (quote s 0 2 0 2 0 [(13,11),(6007,11),(154591,16),(524287,13)]) else 
  if tag=27430 then (quote s 0 2 0 2 0 [(13,7),(1523,8),(16381,11),(154591,7),(524287,14)]) else 
  if tag=14781 then (quote s 7995391 2 0 16 0 [(13,53),(61,55),(1523,69),(16381,89),(154591,53),(524287,119),(6152191,61)]) else 
  if tag=29071 then (quote s 0 12 0 2 0 [(1523,37),(6007,22),(131071,235)]) else 
  if tag=31776 then (quote s 16077463 12 0 2 0 [(13,19),(1523,76),(16381,99),(524287,132),(6152191,68),(7995391,13)]) else 
  if tag=19987 then (quote s 16777183 4 0 2 0 [(13,9),(1523,34),(16381,44),(6152191,30)]) else 
  if tag=7076 then (quote s 16777183 4 0 2 0 [(1523,30),(16381,39),(6152191,27),(7995391,6)]) else 
  if tag=23946 then (quote s 24952831 4 0 2 0 [(1523,6),(16381,56),(6152191,38)]) else 
  if tag=30881 then (quote s 24952831 4 0 2 0 [(13,12),(1523,7),(16381,62),(6152191,42)]) else 
  if tag=25414 then (quote s 24952831 4 0 2 0 [(1523,6),(16381,55),(6152191,38),(7995391,8)]) else 
  if tag=31558 then (quote s 33548287 2 0 2 0 [(1523,5),(16381,5),(6152191,34)]) else 
  if tag=25384 then (quote s 33548287 2 0 2 0 [(13,9),(6152191,30)]) else none
private def state54 : State := follow initial [151,751,1523,6091,8191,16381]
private def pick54 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2785 then (quote s 2010103 2 0 2 0 [(751,14),(16381,5),(131071,21),(194911,6),(524287,6)]) else 
  if tag=1593 then (quote s 4194271 4 0 2 0 [(751,51),(16381,15),(131071,5),(194911,21),(524287,20)]) else 
  if tag=3201 then (quote s 6152191 4 0 2 0 [(16381,26),(194911,35),(524287,35),(4194271,18)]) else 
  if tag=866 then (quote s 24948607 4 0 2 0 [(16381,50),(4194271,34),(6152191,34)]) else 
  if tag=3774 then (quote s 33548287 4 0 2 0 [(4194271,51),(6152191,52)]) else 
  if tag=3770 then (quote s 33548287 2 0 16 0 [(4194271,173),(6152191,177)]) else none
private def state55 : State := follow initial [151,751,1663,3623,6007,131071,499711,524287,4194271]
private def pick55 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=6 then (quote s 0 12 2147483646 2 0 [(127,30),(3623,58),(6007,27),(524287,15),(33554167,117)]) else 
  if tag=709 then (quote s 319668511 2 2147483646 2 0 [(3623,6),(33554167,13),(63963007,7)]) else 
  if tag=2713 then (quote s 1073733343 2 2147483646 4 0 [(127,10),(3623,17),(63963007,20)]) else 
  if tag=1550 then (quote s 2147483647 2 0 2 0 [(127,14),(1663,8),(3623,23),(524287,7)]) else 
  if tag=2824 then (quote s 0 2 0 2 0 [(127,12),(1663,6),(3623,20),(524287,6)]) else none
private def state56 : State := follow initial [151,751,1663,3623,8191,31231]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5579 then (quote s 231871 4 524286 2 0 [(8191,46)]) else 
  if tag=13650 then (quote s 262111 4 524286 16 0 [(8191,173)]) else 
  if tag=7184 then (quote s 463741 4 524286 2 0 [(127,7),(1663,7),(8191,23)]) else 
  if tag=3973 then (quote s 0 12 524286 2 0 [(127,13),(751,5),(1663,17),(231871,104),(262111,52)]) else 
  if tag=12578 then (quote s 524287 2 0 2 0 [(1663,5),(8191,26)]) else 
  if tag=9377 then (quote s 0 4 0 2 0 [(1663,10),(8191,54),(131071,9),(524287,36)]) else 
  if tag=14785 then (quote s 0 2 0 2 0 [(127,6),(1663,6),(8191,19),(524287,13)]) else 
  if tag=9607 then (quote s 1048573 2 0 2 0 [(1663,19),(131071,17),(524287,5)]) else 
  if tag=15478 then (quote s 1048447 2 0 4 0 [(1663,17),(131071,15),(524287,63)]) else 
  if tag=8822 then (quote s 0 2 0 2 0 [(127,10),(1663,12),(131071,6),(524287,24)]) else 
  if tag=5937 then (quote s 0 2 0 2 0 [(127,10),(1663,12),(131071,6),(524287,23)]) else 
  if tag=10123 then (quote s 1048573 2 0 16 0 [(127,130),(751,53),(1663,179),(131071,78),(463741,36)]) else 
  if tag=8635 then (quote s 1048573 2 0 4 0 [(1663,25),(131071,22),(463741,10),(1048447,47)]) else 
  if tag=13051 then (quote s 1689607 2 0 16 0 [(127,63),(751,87),(1663,143),(131071,127),(463741,58)]) else 
  if tag=10296 then (quote s 2096893 4 0 2 0 [(1663,47),(131071,42),(463741,19)]) else 
  if tag=7141 then (quote s 0 4 0 2 0 [(751,32),(131071,47),(463741,22)]) else 
  if tag=9282 then (quote s 3405823 4 0 2 0 [(1663,7),(131071,77),(463741,35)]) else none
private def state57 : State := follow initial [151,751,1663,3623]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9855 then (quote s 0 2 524286 2 0 [(3623,15),(8191,13)]) else 
  if tag=9137 then (quote s 1048573 4 0 2 0 [(61,16),(127,32),(1663,44),(131071,19),(524287,5)]) else 
  if tag=16039 then (quote s 6758431 2 0 2 0 [(127,6),(1663,7),(6007,8),(131071,6),(499711,8),(524287,20)]) else 
  if tag=15884 then (quote s 1689607 2 0 4 0 [(127,17),(1663,37),(131071,33),(524287,9)]) else 
  if tag=6888 then (quote s 1689607 4 0 2 0 [(61,27),(127,16),(1663,37),(6007,5),(131071,33)]) else 
  if tag=4353 then (quote s 6758431 2 0 2 0 [(127,7),(1663,8),(6007,10),(131071,8),(884011,6)]) else 
  if tag=518 then (quote s 0 4 0 2 0 [(61,43),(6007,8),(131071,52)]) else 
  if tag=8460 then (quote s 16777183 2 0 2 0 [(6007,13),(131071,9),(499711,14)]) else 
  if tag=9574 then (quote s 49209343 2 0 2 0 [(131071,18),(884011,17)]) else 
  if tag=8151 then (quote s 49209343 4 0 2 0 [(3623,12),(6007,12),(131071,29),(499711,48)]) else 
  if tag=7224 then (quote s 0 12 0 2 0 [(127,53),(6007,101),(499711,88),(14839711,111)]) else none
private def state58 : State := follow initial [151,751,1663,4831,6007,15493,131071]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3863 then (quote s 1983103 2 0 2 0 [(1663,11),(131071,10),(144167,16)]) else 
  if tag=3891 then (quote s 1236727 2 0 2 0 [(1663,10),(15493,17),(131071,9)]) else 
  if tag=56 then (quote s 0 2 0 2 19 [(6007,10),(15493,7),(524287,14)]) else 
  if tag=401 then (quote s 5949311 2 0 2 0 [(1663,7),(6007,7),(131071,5),(524287,21)]) else 
  if tag=2367 then (quote s 1236727 12 0 2 0 [(1663,86),(15493,147),(131071,76),(1153343,5)]) else 
  if tag=1494 then (quote s 2473453 2 0 2 5 [(1663,16),(15493,5),(131071,14)]) else 
  if tag=2044 then (quote s 0 12 0 2 0 [(1663,93),(131071,83),(144167,135)]) else 
  if tag=3613 then (quote s 0 2 0 2 0 [(1663,15),(6007,16),(131071,11)]) else 
  if tag=784 then (quote s 3405823 12 0 2 0 [(1663,23),(6007,26),(131071,277)]) else 
  if tag=3018 then (quote s 49209343 4 0 2 14 [(1663,82),(6007,10),(15493,6)]) else 
  if tag=995 then (quote s 2473453 4 0 2 0 [(1663,50),(131071,44)]) else 
  if tag=2383 then (quote s 0 4 0 16 114 [(1663,353),(15493,93),(131071,313),(2473453,54)]) else 
  if tag=3173 then (quote s 16777183 2 0 2 0 [(1663,14),(6007,16),(131071,11)]) else 
  if tag=3706 then (quote s 0 2 0 2 0 [(1663,13),(131071,10),(1153343,9)]) else 
  if tag=1672 then (quote s 3405823 12 0 2 42 [(1663,20),(6007,23),(131071,243),(2473453,42)]) else 
  if tag=3573 then (quote s 319668511 2 2147483646 2 13 [(1663,8),(6007,5),(15493,8),(33554167,7)]) else 
  if tag=2458 then (quote s 0 4 0 2 37 [(6007,20),(131071,14),(2473453,37)]) else 
  if tag=3736 then (quote s 1610600063 4 2147483646 2 9 [(524287,9),(4194271,5),(51529717,28)]) else 
  if tag=2141 then (quote s 805304831 2 2147483646 2 9 [(15493,7),(4194271,6)]) else 
  if tag=3939 then (quote s 380755967 2 2147483646 2 5 [(524287,5),(33554167,8),(319668511,20)]) else none
private def state59 : State := follow initial [151,751,1663,4831,6007]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=699 then (quote s 48767 2 131070 2 7 [(1663,7),(4831,7)]) else 
  if tag=3622 then (quote s 154591 2 524286 2 6 [(15493,5)]) else 
  if tag=3791 then (quote s 1236727 2 0 2 0 [(1663,6),(15493,10),(144167,9)]) else 
  if tag=1426 then (quote s 0 2 0 2 15 [(6007,7),(15493,5),(154591,14),(524287,11)]) else 
  if tag=3031 then (quote s 1983103 12 0 2 0 [(1663,116),(144167,169),(524287,28)]) else 
  if tag=2882 then (quote s 0 12 0 2 0 [(1663,47),(15493,81),(144167,68),(1236727,75)]) else none
private def state60 : State := follow initial [151,751,1663,4831,6143,24571,31231,131071,524287,786271,1048573,54493183,67108351]
private def pick60 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1730 then (quote s 2147477503 4 2147483646 2 0 [(127,16),(751,7),(4831,8),(31231,5),(786271,9),(1048573,5)]) else 
  if tag=2692 then (quote s 2147483647 2 0 2 0 [(127,19),(751,8),(4831,10),(31231,6),(786271,10),(1048573,6)]) else 
  if tag=256 then (quote s 2147483647 12 0 2 0 [(127,171),(751,43),(4831,100),(31231,33),(786271,112)]) else 
  if tag=91 then (quote s 4261412863 2 0 4 0 [(751,25),(4831,34),(31231,16),(786271,33),(1048573,19)]) else 
  if tag=594 then (quote s 0 4 0 2 0 [(127,12),(786271,54),(1048573,11),(54493183,5),(1574961151,44)]) else none
private def state61 : State := follow initial [151,751,1663,4831,6143]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=2390 then (quote s 31231 2 131070 2 0 [(61,6),(751,6),(4831,7)]) else 
  if tag=2019 then (quote s 0 2 524286 2 0 [(61,8),(127,6),(751,6),(4831,17),(24571,6)]) else 
  if tag=5446 then (quote s 0 2 524286 4 0 [(4831,41),(24571,13),(91621,10)]) else 
  if tag=5810 then (quote s 524287 2 0 2 0 [(6143,14),(15493,7),(154591,18)]) else 
  if tag=1945 then (quote s 1048573 4 0 2 0 [(127,36),(751,15),(1663,49),(24571,5),(131071,22),(524287,6)]) else 
  if tag=4653 then (quote s 1048573 12 0 2 0 [(127,64),(751,26),(1663,86),(24571,7),(154591,205),(524287,11)]) else 
  if tag=4104 then (quote s 0 2 0 2 0 [(127,13),(751,6),(1663,17),(131071,8)]) else 
  if tag=5626 then (quote s 1236727 2 0 2 0 [(1663,7),(6143,24),(15493,11),(131071,6)]) else 
  if tag=4631 then (quote s 3405823 12 0 2 0 [(127,75),(751,99),(1663,70),(4831,14),(131071,145),(524287,39)]) else 
  if tag=622 then (quote s 1236727 2 0 2 0 [(127,17),(751,7),(1663,23)]) else 
  if tag=5586 then (quote s 1689607 4 0 2 0 [(127,21),(751,25),(1663,42),(24571,7),(131071,37)]) else 
  if tag=64 then (quote s 1236727 2 0 2 0 [(127,15),(751,6),(1663,20)]) else 
  if tag=7015 then (quote s 1236727 12 0 2 0 [(751,30),(1663,49),(6143,183),(15493,83),(131071,43)]) else 
  if tag=5725 then (quote s 1572607 2 0 2 0 [(751,5),(1663,8),(15493,14),(131071,7),(1236727,13)]) else 
  if tag=4031 then (quote s 1689607 2 0 2 0 [(127,9),(751,13),(1663,21)]) else 
  if tag=2811 then (quote s 2473453 2 0 2 0 [(127,8),(751,11),(1663,18),(524287,5)]) else 
  if tag=2593 then (quote s 4194271 4 0 2 0 [(751,74),(131071,7),(524287,29)]) else 
  if tag=895 then (quote s 1689607 4 0 2 0 [(127,14),(751,18),(1663,30),(24571,5),(1236727,47)]) else 
  if tag=6061 then (quote s 0 12 0 2 0 [(127,25),(751,141),(4831,20),(131071,206),(524287,55)]) else 
  if tag=3008 then (quote s 1572607 12 0 2 0 [(751,40),(1663,66),(6143,16),(15493,113),(131071,59),(1236727,106)]) else 
  if tag=4661 then (quote s 0 2 0 256 0 [(751,743),(1663,1227),(15493,2106),(131071,1089),(1236727,1970)]) else 
  if tag=3370 then (quote s 0 4 0 2 0 [(127,23),(751,32),(1663,52),(524287,13)]) else 
  if tag=1064 then (quote s 1983103 12 0 2 0 [(751,56),(1663,93),(131071,83),(1236727,149)]) else 
  if tag=7776 then (quote s 159860863 2 2147483646 2 0 [(751,9),(786271,10),(1048573,6)]) else 
  if tag=3610 then (quote s 2473453 4 0 2 0 [(751,28),(1663,46),(131071,41)]) else 
  if tag=601 then (quote s 3405823 4 0 2 0 [(751,45),(1663,6),(131071,66)]) else none
private def state62 : State := follow initial [151,751,1663,4831,8191,9011,131071,262111]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4080 then (quote s 576703 2 0 2 0 [(61,8),(127,13),(1663,18),(4831,6),(131071,8)]) else 
  if tag=4065 then (quote s 4194271 4 0 2 0 [(61,41),(127,24),(1663,24),(4831,16),(9011,5)]) else 
  if tag=3207 then (quote s 4194271 4 0 2 0 [(61,45),(127,27),(1663,27),(4831,18),(9011,6),(524287,15)]) else 
  if tag=1237 then (quote s 3405823 4 0 16 0 [(61,272),(127,156),(1663,165),(4831,107),(131071,323)]) else 
  if tag=2483 then (quote s 9430111 2 0 2 0 [(61,9),(131071,5),(524287,20)]) else 
  if tag=3252 then (quote s 0 4 0 2 0 [(127,13),(4831,9),(9011,7),(131071,86),(499711,9)]) else 
  if tag=3856 then (quote s 4194271 2 0 16 0 [(61,242),(127,33),(4831,101),(9011,33)]) else 
  if tag=979 then (quote s 4194271 4 0 2 0 [(61,68),(127,12),(4831,28),(9011,7),(131071,6),(524287,22)]) else 
  if tag=384 then (quote s 0 12 0 2 0 [(61,141),(127,21),(4831,57),(131071,168)]) else 
  if tag=861 then (quote s 6758431 2 0 2 0 [(61,28),(1663,5),(4831,12),(4194271,5)]) else 
  if tag=640 then (quote s 6758431 4 0 2 0 [(61,62),(127,11),(1663,10),(4831,24),(9011,7),(524287,20),(4194271,10)]) else 
  if tag=2411 then (quote s 6758431 12 0 2 0 [(127,65),(1663,47),(9011,65),(524287,152),(4194271,76)]) else 
  if tag=125 then (quote s 7995391 12 0 2 0 [(61,134),(127,61),(4831,124),(9011,22),(4194271,49)]) else 
  if tag=3663 then (quote s 9430111 2 0 2 0 [(61,9),(127,10),(4831,8),(9011,7),(524287,18),(4194271,9)]) else 
  if tag=3486 then (quote s 0 12 0 2 0 [(61,215),(4831,78),(524287,69),(4194271,35)]) else 
  if tag=3321 then (quote s 15990781 2 0 2 0 [(127,14),(4831,10),(9011,8),(4194271,13)]) else 
  if tag=3638 then (quote s 16777183 2 0 2 0 [(127,16),(4831,11),(9011,9),(4194271,14)]) else 
  if tag=3742 then (quote s 16777183 2 0 2 0 [(127,10),(9011,10),(4194271,12),(9430111,19)]) else 
  if tag=1491 then (quote s 16777183 4 0 2 0 [(127,46),(4831,30),(9011,20),(4194271,38)]) else 
  if tag=238 then (quote s 0 12 0 2 0 [(127,77),(9011,77),(4194271,90),(9430111,149)]) else none
private def state63 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,576703,1048447,63963007]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3786 then (quote s 6975114247 4 0 2 0 [(127,26),(1663,12),(4831,9),(131071,19),(576703,24),(1048447,52)]) else 
  if tag=2734 then (quote s 137422045183 2 0 2 0 [(127,17),(1663,9),(131071,9),(576703,10),(1048447,12)]) else 
  if tag=2501 then (quote s 8588877823 2 0 2 0 [(1663,12),(4831,9),(131071,10),(576703,10),(1048447,6)]) else 
  if tag=3861 then (quote s 20586885545983 2 0 2 0 [(63963007,8),(892706488831,31)]) else none
private def state64 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,576703,1048573,63963007]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=36 then (quote s 5065052287 2 0 16 0 [(127,183),(1663,128),(4831,41),(8191,41),(131071,53),(576703,64)]) else 
  if tag=344 then (quote s 20262528031 2 0 2 0 [(1663,20),(131071,11),(576703,20)]) else 
  if tag=506 then (quote s 20262528031 4 0 2 0 [(127,7),(1663,49),(8191,7),(131071,23),(576703,39),(1048573,15)]) else 
  if tag=2002 then (quote s 0 2 0 2 0 [(127,5),(8191,5),(131071,17),(30689826847,21)]) else none
private def state65 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711,524287,1048447,1048573,2096893]
private def pick65 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1102 then (quote s 6758431 2 0 2 0 [(127,11),(1663,7),(4831,8),(9011,7),(131071,6),(499711,8)]) else 
  if tag=1434 then (quote s 63963007 4 2147483646 65536 0 [(127,221521),(131071,3767385),(2096893,221521)]) else 
  if tag=904 then (quote s 33554167 4 0 2 0 [(1663,49),(499711,62)]) else 
  if tag=1835 then (quote s 0 12 2147483646 2 0 [(127,33),(9011,14),(1048573,15),(2096893,29),(33554167,35),(63963007,289)]) else 
  if tag=3593 then (quote s 292965613 4 2147483646 2 0 [(1048573,19),(63963007,24)]) else 
  if tag=1217 then (quote s 16374529663 4 0 2 0 [(4831,19),(131071,30),(532610821,63)]) else 
  if tag=3052 then (quote s 0 2 0 2 0 [(127,18),(9011,28),(127926013,5)]) else none
private def state66 : State := follow initial [151,751,1663,4831,8191,9011,131071,499711]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=485 then (quote s 576703 4 0 2 0 [(127,16),(1663,22),(8191,60),(131071,10)]) else 
  if tag=1570 then (quote s 1048573 2 0 2 0 [(127,15),(1663,21),(131071,9)]) else 
  if tag=2994 then (quote s 1689607 12 0 2 0 [(127,76),(1663,167),(4831,15),(131071,148),(499711,16),(524287,40)]) else 
  if tag=445 then (quote s 1689607 4 0 2 0 [(127,14),(1663,31),(131071,28),(524287,8),(1048447,59)]) else 
  if tag=2035 then (quote s 1689607 4 0 2 0 [(127,12),(1663,26),(131071,23),(1048447,48)]) else 
  if tag=706 then (quote s 3405823 4 0 2 0 [(127,32),(1663,29),(4831,7),(9011,6),(131071,60),(499711,7)]) else 
  if tag=421 then (quote s 0 4 0 2 0 [(127,15),(4831,10),(9011,8),(131071,95),(499711,10)]) else 
  if tag=2904 then (quote s 16777183 2 0 2 0 [(499711,17),(4194271,21)]) else 
  if tag=3284 then (quote s 2147483647 4 0 2 0 [(127,42),(1663,25),(4831,10),(524287,25),(576703,9),(1048447,21)]) else 
  if tag=2045 then (quote s 6920634367 4 0 2 0 [(127,13),(1663,36),(524287,32),(576703,17),(1048447,37)]) else none
private def state67 : State := follow initial [151,751,1663,4831,8191,9011,131071,524287]
private def pick67 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14379 then (quote s 1048447 2 0 2 0 [(61,5),(127,10),(1663,11),(4831,5),(131071,6),(524287,22)]) else 
  if tag=6236 then (quote s 1048573 2 0 2 0 [(61,9),(127,14),(1663,19),(4831,6),(131071,9)]) else 
  if tag=4922 then (quote s 1048573 2 0 2 0 [(61,6),(127,12),(1663,15),(4831,5),(131071,7),(1048447,14)]) else 
  if tag=16105 then (quote s 2096893 2 0 2 0 [(61,13),(127,6),(1663,14),(4831,7),(131071,12)]) else 
  if tag=15553 then (quote s 1689607 2 0 2 0 [(61,13),(127,6),(1663,14),(4831,7),(131071,12)]) else 
  if tag=12922 then (quote s 1689607 2 0 2 0 [(61,9),(127,5),(1663,10),(4831,6),(131071,9),(1048447,19)]) else 
  if tag=13360 then (quote s 3405823 12 0 2 0 [(61,113),(127,67),(1663,68),(4831,44),(131071,135)]) else 
  if tag=2776 then (quote s 2096893 2 0 2 0 [(61,17),(4831,9),(131071,16),(524287,5)]) else 
  if tag=14643 then (quote s 0 4 0 2 0 [(61,34),(127,16),(1663,35),(4831,19),(131071,31),(524287,9)]) else 
  if tag=13424 then (quote s 0 2 0 2 0 [(61,11),(4831,6),(131071,10),(1048447,21)]) else 
  if tag=15519 then (quote s 6758431 4 0 2 0 [(61,69),(127,10),(1663,11),(4831,27),(131071,7)]) else 
  if tag=2999 then (quote s 0 12 0 2 0 [(61,149),(4831,77),(131071,136),(524287,37)]) else 
  if tag=13103 then (quote s 0 12 0 2 0 [(61,156),(127,23),(4831,64),(131071,186)]) else 
  if tag=16156 then (quote s 7995391 12 0 2 0 [(61,183),(127,63),(4831,165),(131071,41)]) else 
  if tag=5289 then (quote s 7995391 12 0 2 0 [(61,161),(127,50),(1663,52),(4831,132),(4194271,55)]) else 
  if tag=5975 then (quote s 15990781 2 0 2 0 [(127,12),(1663,9),(4831,12),(4194271,15)]) else 
  if tag=8591 then (quote s 2046820351 2 2147483646 2 0 [(1048573,11)]) else 
  if tag=9535 then (quote s 0 2 2147483646 2 0 [(1048573,5),(33554167,10),(63463423,18)]) else none
private def state68 : State := follow initial [151,751,1663,4831,8191,9011,154591,262111]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2154 then (quote s 576703 4 0 2 0 [(61,9),(127,17),(1663,23),(154591,53)]) else 
  if tag=1152 then (quote s 16777183 12 0 2 0 [(61,111),(127,117),(1663,74),(9011,90)]) else 
  if tag=2900 then (quote s 7995391 2 0 2 0 [(61,12),(1663,9),(524287,19)]) else 
  if tag=3374 then (quote s 1689607 4 0 2 0 [(61,33),(127,20),(1663,45),(9011,5)]) else 
  if tag=1383 then (quote s 2473453 2 0 2 0 [(61,13),(127,8),(1663,18)]) else 
  if tag=1955 then (quote s 2473453 2 0 2 0 [(61,15),(127,9),(1663,20),(524287,5)]) else 
  if tag=1904 then (quote s 1689607 12 0 2 0 [(61,68),(127,38),(1663,92),(1236727,147)]) else 
  if tag=1630 then (quote s 7995391 2 0 2 0 [(61,13),(127,9),(1663,10),(9011,9)]) else 
  if tag=3447 then (quote s 0 12 0 2 0 [(61,115),(127,68),(1663,154),(9011,16)]) else 
  if tag=3532 then (quote s 3405823 4 0 2 0 [(61,43),(127,26),(1663,26),(9011,6),(524287,14)]) else 
  if tag=2999 then (quote s 0 4 0 2 0 [(61,67),(127,10),(9011,10),(524287,22)]) else none
private def state69 : State := follow initial [151,751,1663,4831,8191,9011,154591]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=590 then (quote s 524287 4 0 256 0 [(61,528),(127,1150),(1663,1346),(8191,4021),(9011,4874),(154591,3409)]) else 
  if tag=4252 then (quote s 576703 4 0 2 0 [(127,12),(1663,15),(8191,43),(154591,36)]) else 
  if tag=6907 then (quote s 1048447 2 0 2 0 [(127,8),(1663,8),(154591,20),(524287,16)]) else 
  if tag=10796 then (quote s 1048573 4 0 2 0 [(127,19),(1663,26),(154591,61)]) else 
  if tag=3742 then (quote s 1048447 4 0 2 0 [(127,16),(1663,22),(154591,52)]) else 
  if tag=1756 then (quote s 1048573 4 0 2 0 [(61,9),(127,18),(1663,24),(154591,57)]) else 
  if tag=9235 then (quote s 1048573 2 0 4 0 [(127,17),(1663,19),(154591,48),(1048447,19)]) else 
  if tag=8527 then (quote s 1236727 2 0 2 0 [(127,13),(1663,17),(1048447,16)]) else 
  if tag=6412 then (quote s 1236727 2 0 2 0 [(127,11),(1663,14),(1048447,14)]) else 
  if tag=12342 then (quote s 1236727 2 0 2 0 [(61,6),(127,12),(1663,16),(1048447,15)]) else 
  if tag=9029 then (quote s 0 12 0 2 0 [(61,28),(127,55),(1663,76),(154591,177),(1048447,70)]) else 
  if tag=8151 then (quote s 1689607 4 0 2 0 [(127,17),(1663,37),(524287,9),(1236727,59)]) else 
  if tag=6265 then (quote s 1689607 2 0 2 0 [(127,6),(1663,13),(1048447,24)]) else 
  if tag=6536 then (quote s 1689607 2 0 2 0 [(61,9),(127,5),(1663,11),(1048447,21)]) else 
  if tag=7521 then (quote s 1689607 4 0 2 0 [(127,11),(1663,23),(524287,6),(1048447,44),(1236727,37)]) else 
  if tag=15234 then (quote s 1689607 2 0 4 0 [(127,9),(1663,19),(1048447,36),(1236727,31)]) else 
  if tag=16263 then (quote s 1689607 4 0 2 0 [(61,16),(127,9),(1663,21),(524287,5),(1048447,39),(1236727,33)]) else 
  if tag=16027 then (quote s 0 4 0 2 0 [(61,16),(127,31),(1663,42),(1236727,33)]) else 
  if tag=12703 then (quote s 2096893 12 0 2 0 [(127,58),(1663,127),(9011,13),(499711,12),(1236727,203)]) else 
  if tag=10460 then (quote s 2096893 12 0 2 0 [(61,77),(127,42),(1663,103),(1236727,165)]) else 
  if tag=15906 then (quote s 0 4 0 2 0 [(61,19),(524287,6),(1048447,46),(1236727,39)]) else 
  if tag=13401 then (quote s 2473453 4 0 2 0 [(61,39),(127,22),(1663,52)]) else none
private def state70 : State := follow initial [151,751,1663,4831,8191,9011]
private def pick70 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14071 then (quote s 499711 4 524286 2 0 [(127,6),(1663,6),(8191,18),(9011,21)]) else 
  if tag=12394 then (quote s 524287 4 0 16 0 [(61,49),(127,90),(1663,117),(4831,38),(8191,333),(9011,403),(131071,52)]) else 
  if tag=13570 then (quote s 18310351 2 0 4 0 [(61,37),(127,16),(1663,25),(131071,25)]) else 
  if tag=831 then (quote s 0 2 0 2 0 [(127,6),(1663,6),(9011,20),(524287,11)]) else 
  if tag=9928 then (quote s 0 2 0 2 0 [(127,5),(1663,5),(8191,14),(9011,17),(524287,9)]) else 
  if tag=7718 then (quote s 0 2 0 256 0 [(127,825),(1663,825),(9011,3223),(524287,1773)]) else 
  if tag=15819 then (quote s 31981567 2 0 2 0 [(1663,18),(8191,5),(131071,14),(18310351,10)]) else 
  if tag=6170 then (quote s 536866807 12 2147483646 4 0 [(127,72),(1663,34),(8191,91),(9011,111),(154591,91),(7995391,28)]) else 
  if tag=2071 then (quote s 54493183 4 0 2 0 [(1663,13),(8191,13),(131071,42),(18310351,31)]) else 
  if tag=11704 then (quote s 1023410041 2 2147483646 2 0 [(127,6),(9011,9)]) else 
  if tag=9744 then (quote s 0 2 0 2 0 [(127,22),(1663,10),(9011,5),(7995391,9),(2532509761,5)]) else none
private def state71 : State := follow initial [151,751,1663,4831,8191,9661,79823,131071,1048447,4194271]
private def pick71 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=47 then (quote s 7995391 2 0 2 0 [(61,14),(4194271,15),(6152191,15)]) else 
  if tag=954 then (quote s 33554167 4 0 2 0 [(79823,13),(6152191,83),(7995391,16)]) else 
  if tag=1756 then (quote s 49217527 2 0 2 0 [(79823,11),(6152191,12),(7995391,14)]) else 
  if tag=2611 then (quote s 98435053 4 2147483646 2 0 [(79823,43),(7995391,55),(33554167,9)]) else 
  if tag=370 then (quote s 1023410041 4 2147483646 2 0 [(127,10),(1048447,5),(33554167,40)]) else 
  if tag=753 then (quote s 4261412863 4 0 2 0 [(127,24),(1048447,47),(33554167,24),(1023410041,12)]) else none
private def state72 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,524287,1048447,4194271]
private def pick72 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1744 then (quote s 799014911 4 2147483646 4 30 [(127,23),(1663,40),(9661,12),(91621,34),(1048447,12),(4194271,27)]) else 
  if tag=814 then (quote s 6975114247 2 0 2 0 [(127,10),(1663,5),(91621,5),(1048447,19),(33554167,10)]) else 
  if tag=3290 then (quote s 70364927 2 2147483646 16 177 [(1048447,75),(33554167,123),(54493183,61)]) else 
  if tag=1710 then (quote s 0 12 2147483646 2 0 [(127,46),(1048447,23),(653918207,75)]) else none
private def state73 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071,524287,1048573,4194271]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3742 then (quote s 1500935221 2 2147483646 256 0 [(127,771),(1048573,1291)]) else none
private def state74 : State := follow initial [151,751,1663,4831,8191,9661,91621,131071]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=10558 then (quote s 1048447 2 0 2 8 [(127,12),(1663,16),(9661,8),(131071,7)]) else 
  if tag=22421 then (quote s 1854911 12 0 2 61 [(127,56),(1663,129),(8191,5),(9661,10),(91621,5),(131071,114),(524287,82)]) else 
  if tag=11388 then (quote s 1689607 4 0 2 26 [(127,12),(1663,27),(9661,26),(131071,24)]) else 
  if tag=13936 then (quote s 1689607 12 0 2 71 [(127,29),(1663,66),(9661,53),(131071,59),(1048447,125)]) else 
  if tag=30736 then (quote s 6758431 2 0 2 7 [(127,5),(1663,7),(9661,7),(131071,6),(524287,22)]) else 
  if tag=20323 then (quote s 2096893 4 0 16 0 [(127,182),(1663,412),(131071,366)]) else 
  if tag=10805 then (quote s 3145721 2 0 2 0 [(131071,33),(524287,9)]) else 
  if tag=28646 then (quote s 1854911 2 0 2 5 [(131071,12),(1048447,26)]) else 
  if tag=15953 then (quote s 402603647 2 2147483646 2 15 [(127,6),(131071,11),(524287,7)]) else 
  if tag=8048 then (quote s 0 2 2147483646 2 14 [(127,7),(8191,6),(91621,6),(131071,12),(1048573,5)]) else 
  if tag=13224 then (quote s 16777183 2 0 2 0 [(127,8),(1663,13),(131071,13)]) else 
  if tag=30498 then (quote s 29678591 4 0 2 29 [(127,30),(131071,48),(732967,16)]) else 
  if tag=29113 then (quote s 29678591 2 0 2 7 [(127,7),(1663,14),(732967,5),(4194271,22)]) else 
  if tag=10703 then (quote s 33292033 4 0 2 0 [(127,5),(131071,58),(732967,5),(29678591,35)]) else none
private def state75 : State := follow initial [151,751,1663,4831,8191,9661,91621]
private def pick75 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3499 then (quote s 524287 2 0 2 9 [(8191,12),(91621,11)]) else 
  if tag=656 then (quote s 524287 4 0 2 0 [(1663,7),(8191,38),(91621,36)]) else 
  if tag=3786 then (quote s 524287 2 0 2 14 [(127,6),(1663,6),(91621,17)]) else 
  if tag=1706 then (quote s 0 4 0 2 25 [(127,9),(1663,11),(8191,31),(9661,6),(91621,30),(524287,21)]) else 
  if tag=2457 then (quote s 732967 2 0 16 0 [(127,74),(1663,87),(196583,49),(524287,172)]) else 
  if tag=913 then (quote s 524287 12 0 2 113 [(127,38),(1663,52),(9661,24),(91621,138)]) else 
  if tag=1116 then (quote s 732967 4 0 2 43 [(127,15),(1663,20),(9661,9),(524287,37)]) else 
  if tag=1774 then (quote s 1048573 2 0 2 8 [(127,12),(1663,16),(9661,8),(524287,5)]) else 
  if tag=384 then (quote s 1048573 2 0 2 0 [(127,14),(1663,18),(196583,10)]) else 
  if tag=1029 then (quote s 786431 4 0 2 14 [(127,20),(1663,27),(9661,11),(524287,50)]) else 
  if tag=2846 then (quote s 1689607 2 0 2 15 [(127,6),(1663,14),(9661,11),(524287,8)]) else 
  if tag=2327 then (quote s 0 4 0 2 22 [(127,33),(1663,45),(9661,20),(1048573,7)]) else 
  if tag=2388 then (quote s 1048573 4 0 2 0 [(1663,30),(195071,10),(524287,8),(1048447,57)]) else none
private def state76 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,4194271,6152191,7419583,33554167]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2170 then (quote s 4261412863 4 0 2 0 [(127,25),(1663,22),(524287,22),(1048447,24),(6152191,14),(7419583,17),(33554167,12),(127926013,12)]) else 
  if tag=3710 then (quote s 2147483647 2 0 2 0 [(127,24),(1048447,12),(7419583,9),(33554167,6)]) else 
  if tag=3176 then (quote s 1073733343 4 2147483646 2 0 [(127,14),(1663,7),(524287,7),(1048447,7),(7419583,6),(63963007,28)]) else 
  if tag=3632 then (quote s 2147483647 2 0 2 0 [(127,16),(1663,9),(524287,7),(1048447,8)]) else 
  if tag=940 then (quote s 7538296327 4 0 2 0 [(127,24),(1663,6),(1048447,47),(6152191,27),(33554167,24),(127926013,24)]) else 
  if tag=4040 then (quote s 0 2 0 2 0 [(127,14),(1663,8),(524287,6),(1048447,7)]) else 
  if tag=1827 then (quote s 0 2 0 16 0 [(1663,113),(524287,113),(1048447,122),(6152191,71),(127926013,60)]) else 
  if tag=1479 then (quote s 0 2 0 256 0 [(127,3001),(1663,1813),(524287,1373),(1048447,1492)]) else 
  if tag=739 then (quote s 0 2 0 2 0 [(127,12),(1663,6),(524287,6),(1048447,6),(7419583,5)]) else 
  if tag=3168 then (quote s 8588877823 2 0 2 0 [(1663,5),(1048447,5),(6152191,23),(127926013,20)]) else 
  if tag=2866 then (quote s 8522758417 4 0 2 0 [(1048447,57),(6152191,33),(127926013,28)]) else 
  if tag=3055 then (quote s 0 2 0 2 0 [(127,15),(1663,7),(524287,7),(1048447,8),(7419583,7)]) else none
private def state77 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447,4194271,6152191]
private def pick77 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3935 then (quote s 16777183 4 0 2 0 [(1663,21),(499711,27),(4194271,34),(6152191,35)]) else 
  if tag=2481 then (quote s 59356663 4 0 2 0 [(499711,93),(6152191,19)]) else 
  if tag=3792 then (quote s 33554167 4 0 2 0 [(1663,31),(499711,39),(6152191,51)]) else 
  if tag=673 then (quote s 49217527 2 0 2 0 [(1663,20),(499711,26),(6152191,6)]) else 
  if tag=3222 then (quote s 0 12 2147483646 2 0 [(127,7),(1663,148),(115931,7),(499711,190),(33554167,8),(49217527,77)]) else 
  if tag=1185 then (quote s 2147483647 2 0 2 0 [(127,17),(1663,10),(524287,8),(1048447,9)]) else 
  if tag=3652 then (quote s 0 4 2147483646 4 0 [(127,29),(1048447,15),(6152191,9),(63963007,61)]) else 
  if tag=1919 then (quote s 2147483647 4 0 2 0 [(127,50),(1663,30),(524287,23),(1048447,25),(49217527,9)]) else 
  if tag=966 then (quote s 0 4 0 2 0 [(127,54),(1663,33),(524287,25),(1048447,27),(49217527,10)]) else 
  if tag=2221 then (quote s 8588877823 12 0 2 0 [(1663,49),(1048447,75),(4194271,34),(98435053,7),(127926013,261)]) else none
private def state78 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048447]
private def pick78 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=6382 then (quote s 6758431 2 0 2 0 [(115931,25),(499711,5),(524287,11)]) else 
  if tag=11462 then (quote s 16777183 12 0 2 0 [(127,48),(751,17),(1663,104),(115931,8),(131071,123),(499711,133),(2096893,5)]) else 
  if tag=13486 then (quote s 7419583 2 0 2 0 [(127,5),(131071,6),(499711,9),(524287,22)]) else 
  if tag=5804 then (quote s 7419583 2 0 2 0 [(1663,6),(499711,8),(524287,19),(4194271,10)]) else 
  if tag=8063 then (quote s 6758431 12 0 2 0 [(127,15),(1663,28),(115931,202),(131071,31),(499711,36),(524287,90),(6152191,46)]) else 
  if tag=9687 then (quote s 16777183 4 0 2 0 [(127,15),(131071,34),(499711,38),(6152191,49)]) else 
  if tag=8132 then (quote s 16777183 2 0 2 0 [(127,8),(131071,13),(499711,16),(7419583,12)]) else 
  if tag=7305 then (quote s 7419583 4 0 2 0 [(499711,23),(524287,57),(4194271,29)]) else 
  if tag=2358 then (quote s 0 12 0 2 0 [(751,8),(1663,55),(499711,70),(524287,176),(4194271,88),(7419583,50)]) else 
  if tag=14362 then (quote s 7419583 2 0 2 0 [(131071,5),(499711,9),(524287,21),(6152191,11)]) else 
  if tag=9781 then (quote s 33554167 4 0 2 0 [(499711,66),(7419583,47)]) else 
  if tag=7946 then (quote s 16777183 4 0 2 0 [(131071,19),(499711,32),(6152191,41),(7419583,23)]) else 
  if tag=2136 then (quote s 49217527 4 0 2 0 [(131071,41),(499711,68),(6152191,14)]) else 
  if tag=10600 then (quote s 0 12 2147483646 2 0 [(127,53),(131071,136),(499711,148),(7419583,106)]) else 
  if tag=11854 then (quote s 63963007 2 0 4 0 [(751,9),(115931,9),(131071,85)]) else 
  if tag=2998 then (quote s 67108351 2 0 2 0 [(751,8),(1663,8),(63963007,22)]) else 
  if tag=2300 then (quote s 49217527 12 2147483646 2 0 [(131071,95),(499711,159),(6152191,33),(7419583,114)]) else 
  if tag=15495 then (quote s 63963007 2 0 2 0 [(131071,28),(49217527,19)]) else 
  if tag=29 then (quote s 159860863 2 2147483646 16 0 [(751,142),(115931,121),(63963007,48)]) else 
  if tag=15721 then (quote s 67108351 4 2147483646 256 0 [(127,1447),(751,1704),(115931,2055),(2096893,848),(63963007,10913)]) else 
  if tag=395 then (quote s 127926013 2 0 2 0 [(751,14),(1663,12),(115931,7),(67108351,9)]) else 
  if tag=12233 then (quote s 942287167 12 2147483646 2 0 [(127,32),(751,74),(1048447,16),(33554167,126),(127926013,8)]) else 
  if tag=9475 then (quote s 942287167 4 2147483646 2 0 [(127,11),(751,25),(63963007,23)]) else 
  if tag=9577 then (quote s 159860863 2 2147483646 2 0 [(127,7),(751,9),(115931,11),(2096893,5),(67108351,14)]) else 
  if tag=13054 then (quote s 63963007 4 0 2 0 [(131071,56),(49217527,39)]) else 
  if tag=5916 then (quote s 0 2 2147483646 2 0 [(751,8),(33554167,14),(63963007,8)]) else 
  if tag=9370 then (quote s 2147483647 2 0 2 0 [(127,24),(1048447,12),(127926013,6)]) else none
private def state79 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,4194271,6152191,7419583,33554167]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=460 then (quote s 0 12 2147483646 2 0 [(127,35),(1663,10),(1048573,59),(7419583,12),(33554167,139),(49217527,6)]) else 
  if tag=3870 then (quote s 196870111 2 2147483646 2 0 [(1048573,7),(33554167,16)]) else 
  if tag=2252 then (quote s 2147483647 2 0 2 0 [(127,22),(1663,8),(6152191,7),(7419583,9),(33554167,6),(127926013,6)]) else 
  if tag=2534 then (quote s 1073733343 12 2147483646 2 0 [(127,39),(1663,11),(1048573,65),(7419583,14),(33554167,10),(63963007,81)]) else 
  if tag=2490 then (quote s 7538296327 4 0 2 0 [(1663,8),(8191,7),(1048573,8),(6152191,62),(127926013,53)]) else 
  if tag=3328 then (quote s 6920634367 2 0 2 0 [(127,18),(6152191,11),(7419583,13),(33554167,9),(127926013,9)]) else 
  if tag=1183 then (quote s 4261412863 12 0 2 0 [(127,170),(1663,50),(8191,8),(1048573,8),(6152191,68),(7419583,73),(33554167,60),(127926013,58)]) else 
  if tag=3573 then (quote s 8522758417 4 0 2 0 [(8191,8),(6152191,68),(127926013,58)]) else none
private def state80 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573,4194271,6152191,7419583]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=549 then (quote s 59356663 12 2147483646 2 0 [(1663,51),(8191,51),(499711,276),(1048573,5),(6152191,57)]) else 
  if tag=3277 then (quote s 108973063 4 2147483646 256 0 [(6152191,5928),(63963007,9731)]) else 
  if tag=625 then (quote s 0 12 2147483646 2 0 [(127,42),(1048573,71),(6152191,12),(63963007,88)]) else 
  if tag=3022 then (quote s 136348565503 4 0 2 0 [(127,18),(1663,15),(1048573,18),(4194271,71),(98435053,15)]) else 
  if tag=1468 then (quote s 2147483647 2 0 2 0 [(127,23),(7419583,10),(108973063,7),(127926013,6)]) else 
  if tag=3016 then (quote s 0 2 0 2 0 [(127,25),(7419583,11),(49217527,5),(108973063,8),(127926013,7)]) else 
  if tag=3352 then (quote s 4261412863 12 0 2 0 [(127,140),(4194271,9),(7419583,97),(49217527,48),(108973063,85),(127926013,68)]) else none
private def state81 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,499711,524287,1048573]
private def pick81 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1031 then (quote s 6758431 4 0 16 0 [(751,74),(1663,90),(8191,74),(115931,654),(499711,114),(4194271,145)]) else 
  if tag=7808 then (quote s 6758431 2 0 2 0 [(1663,5),(115931,34),(499711,6),(6152191,8)]) else 
  if tag=12680 then (quote s 0 4 0 2 0 [(127,15),(131071,34),(499711,38),(6152191,49)]) else 
  if tag=8015 then (quote s 0 4 0 2 0 [(127,13),(751,21),(8191,21),(131071,28),(499711,31),(7419583,23)]) else 
  if tag=5530 then (quote s 7419583 4 0 2 0 [(1663,21),(8191,5),(499711,27),(4194271,34),(6152191,35)]) else 
  if tag=12962 then (quote s 49211527 4 0 2 0 [(499711,66),(7419583,47)]) else 
  if tag=7457 then (quote s 0 4 0 2 0 [(131071,19),(499711,32),(6152191,41),(7419583,23)]) else 
  if tag=11460 then (quote s 0 2 2147483646 2 0 [(127,10),(115931,10),(1048573,5),(33554167,12)]) else 
  if tag=3937 then (quote s 942287167 12 2147483646 16 0 [(127,247),(751,572),(1048573,413),(33554167,979),(127926013,61)]) else 
  if tag=13479 then (quote s 1073733343 12 2147483646 2 0 [(1048573,63),(63963007,78)]) else 
  if tag=1367 then (quote s 0 2 2147483646 2 0 [(751,8),(1048573,6),(33554167,14),(63963007,7)]) else 
  if tag=15491 then (quote s 1073733343 4 2147483646 2 0 [(751,28),(1048573,20)]) else none
private def state82 : State := follow initial [151,751,1663,4831,8191,9661,115931,131071,524287,1048447,1048573,1689607,2096893,4194271]
private def pick82 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2029 then (quote s 7995391 4 0 2 0 [(61,32),(4194271,35),(6152191,35)]) else 
  if tag=2557 then (quote s 7995391 2 0 2 0 [(61,14),(4194271,15),(7419583,9)]) else 
  if tag=3265 then (quote s 196870111 4 2147483646 16 0 [(1048573,47),(7995391,697),(33554167,111)]) else 
  if tag=2784 then (quote s 0 4 2147483646 2 0 [(1048573,7),(7995391,92)]) else 
  if tag=669 then (quote s 511705021 12 2147483646 2 0 [(1048573,58),(33554167,136)]) else none
private def state83 : State := follow initial [151,751,1663,4831,8191,9661,115931]
private def pick83 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=25369 then (quote s 524287 2 0 2 0 [(127,8),(1663,9),(8191,26)]) else 
  if tag=6003 then (quote s 1689607 4 0 2 0 [(61,23),(127,14),(751,18),(1663,30),(115931,16),(131071,27)]) else 
  if tag=23541 then (quote s 1048447 12 0 2 0 [(61,34),(127,68),(751,28),(1663,94),(115931,25),(131071,41),(524287,173)]) else 
  if tag=3848 then (quote s 0 2 0 2 0 [(127,5),(1663,5),(8191,15),(524287,10)]) else 
  if tag=26608 then (quote s 1689607 4 0 2 0 [(127,16),(751,22),(1663,35),(115931,19),(131071,31),(524287,9)]) else 
  if tag=14207 then (quote s 0 12 0 2 0 [(1663,33),(8191,187),(115931,18),(524287,125)]) else 
  if tag=18031 then (quote s 0 12 0 2 0 [(61,92),(751,75),(115931,67),(131071,110)]) else 
  if tag=16556 then (quote s 1689607 2 0 2 0 [(127,5),(751,6),(1663,10),(115931,6),(131071,9),(1048447,19)]) else 
  if tag=10483 then (quote s 1689607 2 0 2 0 [(61,8),(127,5),(751,7),(1663,11),(115931,6),(131071,10),(1048447,20)]) else 
  if tag=14993 then (quote s 54493183 2 0 2 0 [(1663,5),(8191,5),(131071,16),(7419583,20)]) else 
  if tag=5019 then (quote s 15990781 2 0 2 0 [(1663,19),(8191,5),(131071,15),(7995391,6)]) else 
  if tag=11583 then (quote s 7995391 4 0 2 0 [(61,31),(1663,23),(524287,49)]) else 
  if tag=16303 then (quote s 0 2 0 2 0 [(61,14),(1663,19),(115931,10)]) else 
  if tag=27707 then (quote s 0 4 0 2 0 [(127,21),(751,9),(1663,29),(115931,8),(524287,54)]) else 
  if tag=21832 then (quote s 0 4 0 2 0 [(751,31),(115931,28),(131071,46),(499711,5),(524287,13)]) else 
  if tag=21658 then (quote s 2096893 4 0 2 0 [(61,25),(127,15),(751,20),(1663,33),(115931,18),(131071,30)]) else 
  if tag=18409 then (quote s 0 2 0 2 0 [(751,7),(115931,7),(131071,11),(1048447,22)]) else 
  if tag=17276 then (quote s 0 4 0 2 0 [(61,19),(751,15),(115931,13),(131071,22),(524287,6),(1048447,46)]) else 
  if tag=8938 then (quote s 59356663 2 0 16 0 [(1663,67),(8191,67),(131071,218)]) else 
  if tag=5049 then (quote s 2096893 12 0 2 0 [(61,104),(751,84),(115931,75),(131071,124)]) else 
  if tag=29338 then (quote s 4194271 4 0 2 0 [(61,35),(127,20),(751,29),(1663,22),(115931,25)]) else 
  if tag=17790 then (quote s 6152191 4 0 2 0 [(61,64),(115931,46),(131071,5)]) else 
  if tag=19760 then (quote s 4194271 4 0 2 0 [(61,47),(127,6),(751,38),(115931,34)]) else 
  if tag=4261 then (quote s 6152191 4 0 2 0 [(61,44),(127,25),(751,5),(1663,27),(115931,32),(4194271,7)]) else 
  if tag=25149 then (quote s 7419583 4 0 2 0 [(61,89),(131071,7),(6152191,15)]) else 
  if tag=16437 then (quote s 6152191 4 0 2 0 [(61,64),(127,7),(751,7),(115931,46),(4194271,11)]) else 
  if tag=24817 then (quote s 6758431 2 0 4 0 [(61,53),(1663,10),(115931,38),(4194271,9),(6152191,9)]) else 
  if tag=2101 then (quote s 7995391 2 0 2 0 [(61,10),(131071,5),(6152191,11),(7419583,6)]) else 
  if tag=22303 then (quote s 7419583 4 0 2 0 [(61,86),(4194271,14),(6152191,14)]) else 
  if tag=11376 then (quote s 0 4 0 2 0 [(61,59),(115931,43),(4194271,10),(6152191,10)]) else 
  if tag=11682 then (quote s 15990781 2 0 2 0 [(131071,10),(6152191,20),(7419583,12)]) else 
  if tag=31095 then (quote s 7995391 2 0 2 0 [(61,9),(4194271,10),(6152191,10),(7419583,6)]) else 
  if tag=29725 then (quote s 15990781 2 0 2 0 [(4194271,16),(6152191,16),(7419583,9)]) else 
  if tag=12264 then (quote s 49217527 2 0 2 0 [(131071,16),(6152191,6),(7419583,20)]) else 
  if tag=3688 then (quote s 0 4 0 2 0 [(4194271,45),(6152191,46),(7419583,26)]) else none
private def state84 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111,524221,524287]
private def pick84 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=542 then (quote s 3145721 12 0 2 30 [(61,100),(1663,134),(9661,11),(131071,119),(190753,24),(524287,32)]) else 
  if tag=1237 then (quote s 9156143 2 0 2 9 [(61,16),(1663,12),(9661,9),(131071,6)]) else 
  if tag=261 then (quote s 9156143 2 0 2 0 [(1663,5),(524287,17),(1178641,25)]) else 
  if tag=2265 then (quote s 4194271 2 0 2 0 [(61,28),(1663,5),(524287,9)]) else 
  if tag=702 then (quote s 3405823 4 0 2 0 [(61,41),(1663,7),(131071,49)]) else 
  if tag=1939 then (quote s 54493183 4 0 2 0 [(131071,61),(1178641,25),(3145721,22)]) else 
  if tag=2063 then (quote s 16777183 4 0 2 30 [(131071,43),(190753,24),(1178641,24)]) else 
  if tag=1869 then (quote s 163479551 2 2147483646 2 12 [(61,15),(1663,11),(9661,10),(524221,6),(1048573,6)]) else 
  if tag=3230 then (quote s 16777183 4 0 2 17 [(1663,30),(190753,12),(1178641,13),(4194271,49)]) else 
  if tag=1484 then (quote s 4194271 12 0 2 0 [(61,290),(131071,22),(524287,93)]) else 
  if tag=3695 then (quote s 12984703 12 2147483646 2 0 [(61,170),(1663,114),(9661,10),(131071,87),(524221,5),(6291437,16)]) else 
  if tag=3002 then (quote s 0 12 0 4 0 [(61,505),(1663,76),(524287,161),(4194271,81)]) else 
  if tag=2118 then (quote s 15990781 4 0 2 37 [(1663,31),(9661,27),(131071,24),(190753,13),(7995391,10)]) else 
  if tag=2064 then (quote s 9429127 2 0 2 0 [(1663,7),(131071,5),(524287,21)]) else 
  if tag=3200 then (quote s 67108351 4 2147483646 2 0 [(1048573,5),(7995391,64),(9156143,28)]) else 
  if tag=247 then (quote s 54493183 2 0 2 18 [(1663,6),(190753,11),(1178641,12),(16777183,8)]) else 
  if tag=175 then (quote s 54493183 2 0 2 14 [(1663,6),(131071,24),(190753,12)]) else 
  if tag=4033 then (quote s 301732351 2 2147483646 2 0 [(61,15),(9661,6),(524221,7),(1048573,7)]) else 
  if tag=386 then (quote s 100663097 2 0 2 14 [(1663,9),(1178641,19),(33554167,9)]) else 
  if tag=1767 then (quote s 0 12 2147483646 2 127 [(131071,195),(190753,88),(1048573,6),(15990781,23),(54493183,13)]) else 
  if tag=3035 then (quote s 326959097 4 2147483646 2 9 [(33554167,46),(150866047,10)]) else none
private def state85 : State := follow initial [151,751,1663,4831,8191,9661,131071,190753,262111]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10663 then (quote s 524287 2 0 4 43 [(61,24),(1663,10),(9661,25),(131071,9)]) else 
  if tag=6713 then (quote s 524287 4 0 2 71 [(1663,17),(9661,15),(131071,15)]) else 
  if tag=14369 then (quote s 786431 4 0 2 15 [(61,38),(1663,16),(9661,41),(131071,14)]) else 
  if tag=13744 then (quote s 1048573 12 0 2 61 [(61,132),(1663,52),(9661,130),(131071,46),(190753,11),(524287,30)]) else 
  if tag=14486 then (quote s 1854911 2 0 2 5 [(1663,22),(131071,20),(190753,5)]) else 
  if tag=15257 then (quote s 3145721 4 0 2 10 [(1663,49),(131071,43),(190753,10),(499711,5),(524287,12)]) else 
  if tag=7142 then (quote s 1178641 2 0 2 0 [(61,10),(1663,14),(131071,12)]) else 
  if tag=16053 then (quote s 1178641 2 0 2 0 [(61,11),(1663,15),(131071,13)]) else 
  if tag=9418 then (quote s 1178641 2 0 2 12 [(61,10),(1663,13),(9661,12),(131071,12)]) else 
  if tag=517 then (quote s 9156143 4 0 2 30 [(1663,25),(9661,22),(131071,19),(190753,9),(262111,8),(499711,32)]) else 
  if tag=3532 then (quote s 3405823 4 0 2 0 [(61,46),(1663,7),(131071,54)]) else 
  if tag=4573 then (quote s 3405823 4 0 2 0 [(1663,7),(131071,75),(499711,8),(524287,20)]) else 
  if tag=13733 then (quote s 0 4 0 2 0 [(1663,49),(131071,44),(524287,12),(1178641,18)]) else 
  if tag=3717 then (quote s 0 2 0 2 6 [(1663,19),(131071,17),(1048573,6),(1178641,7)]) else 
  if tag=8993 then (quote s 5996527 2 0 2 0 [(1663,8),(374783,17),(4194271,13)]) else 
  if tag=87 then (quote s 5996527 12 0 2 0 [(1663,52),(374783,109),(524287,167),(4194271,84)]) else 
  if tag=7339 then (quote s 54493183 4 0 2 0 [(131071,68),(1178641,28)]) else 
  if tag=12248 then (quote s 0 12 0 2 0 [(61,203),(131071,241)]) else 
  if tag=12445 then (quote s 0 4 2147483646 2 0 [(9661,5),(131071,5),(1048573,11),(9156143,67)]) else none
private def state86 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,499711,524287]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=54 then (quote s 1048573 4 0 2 0 [(751,27),(1663,44),(131071,39),(195071,14),(499711,5),(524287,11)]) else 
  if tag=380 then (quote s 6152191 2 0 2 0 [(1663,8),(131071,6),(195071,32),(499711,10)]) else 
  if tag=1026 then (quote s 49217527 4 0 2 0 [(1663,35),(131071,27),(499711,45),(6152191,10)]) else 
  if tag=3479 then (quote s 63963007 4 2147483646 2 0 [(131071,94),(6152191,32)]) else 
  if tag=630 then (quote s 0 2 2147483646 2 0 [(751,10),(1048573,7),(33554167,16)]) else 
  if tag=3945 then (quote s 54493183 4 0 2 0 [(131071,33),(499711,55),(49217527,23)]) else 
  if tag=3464 then (quote s 0 12 2147483646 2 0 [(131071,123),(499711,205),(49217527,84)]) else 
  if tag=2429 then (quote s 0 2 0 2 0 [(1663,8),(499711,12),(2147477503,8)]) else none
private def state87 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111,524221,524287,1048573]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3582 then (quote s 7995391 2 0 2 0 [(61,11),(1663,9),(131071,5),(195071,24)]) else 
  if tag=2411 then (quote s 12984703 4 0 2 0 [(61,46),(751,8),(1663,31),(4194271,50)]) else 
  if tag=2304 then (quote s 12484543 4 0 2 0 [(61,39),(1663,30),(131071,15),(6152191,32)]) else 
  if tag=3741 then (quote s 255852511 2 2147483646 2 0 [(751,13),(1048573,10)]) else 
  if tag=3485 then (quote s 49217527 4 0 2 0 [(1663,49),(131071,38),(6152191,13),(7995391,16)]) else 
  if tag=2786 then (quote s 31981567 4 0 2 0 [(61,5),(1663,32),(131071,24),(6152191,52)]) else 
  if tag=1425 then (quote s 0 4 0 2 0 [(1663,6),(9661,6),(131071,11),(1048573,6),(6152191,49),(7995391,66)]) else 
  if tag=3729 then (quote s 49217527 2 0 2 0 [(131071,28),(6152191,10)]) else 
  if tag=2716 then (quote s 93820927 2 0 2 0 [(61,9),(751,15),(1663,15),(9661,9),(1048573,5),(33554167,6)]) else 
  if tag=2210 then (quote s 54493183 4 0 2 0 [(131071,50),(7995391,21),(49217527,34)]) else 
  if tag=1779 then (quote s 0 12 2147483646 2 0 [(1663,125),(131071,96),(6152191,208)]) else 
  if tag=3253 then (quote s 67108351 2 0 2 0 [(7995391,15),(49217527,25)]) else 
  if tag=3659 then (quote s 0 12 2147483646 2 0 [(1048573,10),(7995391,140),(49217527,228),(67108351,45)]) else none
private def state88 : State := follow initial [151,751,1663,4831,8191,9661,131071,195071,262111]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2510 then (quote s 524287 4 0 2 0 [(61,42),(751,10),(1663,15),(9661,35),(131071,14),(195071,5)]) else 
  if tag=2826 then (quote s 1048573 4 0 2 0 [(61,47),(751,11),(1663,17),(9661,38),(131071,15),(195071,6)]) else 
  if tag=3411 then (quote s 0 4 0 2 0 [(751,24),(1663,40),(131071,35),(195071,13)]) else 
  if tag=3568 then (quote s 1178641 12 0 2 0 [(61,91),(751,74),(1663,122),(131071,109),(195071,39),(524287,29)]) else 
  if tag=786 then (quote s 1178641 2 0 2 0 [(61,9),(751,8),(1663,12),(131071,11)]) else 
  if tag=1401 then (quote s 6152191 2 0 4 0 [(195071,33),(524287,25),(1178641,38)]) else 
  if tag=2206 then (quote s 0 2 0 4 0 [(751,21),(1663,34),(131071,31),(195071,11),(1178641,13)]) else 
  if tag=919 then (quote s 12484543 2 0 2 0 [(1663,8),(524287,25),(4194271,13)]) else 
  if tag=99 then (quote s 9429127 4 0 2 0 [(1663,12),(131071,9),(195071,50),(524287,37),(6152191,19)]) else 
  if tag=2072 then (quote s 49217527 2 0 2 0 [(1663,25),(1178641,8),(6152191,7)]) else 
  if tag=1249 then (quote s 12484543 4 0 2 0 [(1663,18),(131071,14),(524287,56),(6152191,29)]) else 
  if tag=2061 then (quote s 16777183 4 0 2 0 [(1663,29),(131071,22),(6152191,47)]) else 
  if tag=3601 then (quote s 0 4 0 2 0 [(751,6),(1663,38),(1178641,12),(4194271,61)]) else 
  if tag=3745 then (quote s 49217527 4 0 2 0 [(1663,55),(131071,42),(6152191,15)]) else 
  if tag=3473 then (quote s 54493183 4 0 2 0 [(131071,61),(49217527,41)]) else none
private def state89 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383,499711,524221,524287,1048573]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1093 then (quote s 146498563 2 2147483646 2 0 [(1048573,6)]) else 
  if tag=507 then (quote s 2147483647 2 0 2 0 [(127,14),(1663,6),(9661,10),(131071,10),(288383,7)]) else 
  if tag=2116 then (quote s 2147483647 2 0 2 0 [(127,19),(1663,7),(9661,12),(131071,12),(288383,8)]) else 
  if tag=2351 then (quote s 0 2 0 4 0 [(127,41),(1663,16),(9661,27),(131071,27),(288383,16),(127926013,9)]) else 
  if tag=1764 then (quote s 2147483647 2 0 2 0 [(127,26),(288383,10),(127926013,6)]) else 
  if tag=181 then (quote s 2343977023 4 0 256 0 [(127,5895),(1663,2357),(9661,4503),(131071,4796),(288383,951),(127926013,1439)]) else none
private def state90 : State := follow initial [151,751,1663,4831,8191,9661,131071,262111,288383]
private def pick90 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4048 then (quote s 524287 2 0 2 0 [(127,9),(1663,10),(131071,5),(288383,16)]) else 
  if tag=2484 then (quote s 524287 4 0 2 0 [(61,27),(127,15),(1663,21),(9661,24),(131071,9),(288383,30)]) else 
  if tag=2588 then (quote s 1048573 4 0 2 0 [(61,30),(127,17),(1663,23),(9661,26),(131071,10),(288383,34)]) else 
  if tag=2107 then (quote s 524287 12 0 2 0 [(127,75),(1663,103),(131071,45),(288383,152),(499711,5)]) else 
  if tag=3230 then (quote s 1048573 12 0 2 0 [(127,83),(1663,115),(131071,50),(288383,169),(499711,6),(524287,14)]) else 
  if tag=1796 then (quote s 1178641 2 0 2 0 [(61,7),(127,14),(1663,19),(131071,8)]) else 
  if tag=2901 then (quote s 1153531 4 0 2 0 [(61,38),(127,21),(1663,28),(9661,32),(131071,13)]) else 
  if tag=660 then (quote s 1689607 12 0 2 0 [(127,71),(1663,165),(131071,147),(499711,16),(524287,39)]) else 
  if tag=2871 then (quote s 1153531 4 0 2 0 [(127,42),(1663,57),(131071,25)]) else 
  if tag=2785 then (quote s 1689607 2 0 2 0 [(61,10),(127,6),(1663,14),(131071,12)]) else 
  if tag=145 then (quote s 1178641 4 0 2 0 [(61,19),(127,38),(1663,52),(131071,23),(524287,7)]) else 
  if tag=1031 then (quote s 0 4 0 2 0 [(127,34),(1663,47),(131071,21),(524287,6),(1178641,9)]) else 
  if tag=3809 then (quote s 16777183 12 0 2 0 [(127,48),(1663,105),(131071,124),(499711,134)]) else 
  if tag=2039 then (quote s 1689607 4 0 2 0 [(127,23),(1663,51),(131071,45),(499711,5)]) else 
  if tag=414 then (quote s 1689607 12 0 2 0 [(61,104),(127,57),(1663,139),(131071,124)]) else 
  if tag=2859 then (quote s 1689607 4 0 2 0 [(127,19),(1663,42),(131071,37),(1178641,16)]) else 
  if tag=3823 then (quote s 1689607 4 0 2 0 [(127,17),(1663,39),(131071,34),(524287,10),(1178641,15)]) else 
  if tag=2193 then (quote s 6758431 2 0 2 0 [(127,5),(1663,6),(131071,5),(1178641,29)]) else 
  if tag=3704 then (quote s 0 4 0 2 0 [(131071,57),(524287,16),(1178641,24)]) else 
  if tag=2822 then (quote s 16777183 2 0 2 0 [(499711,16),(4194271,20)]) else 
  if tag=544 then (quote s 536866807 4 2147483646 2 0 [(127,17),(524221,8),(63963007,27)]) else none
private def state91 : State := follow initial [151,751,1663,4831,8191,9661,131071]
private def pick91 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11212 then (quote s 524287 2 0 2 9 [(61,5),(8191,11),(9661,5)]) else 
  if tag=2895 then (quote s 524287 2 0 2 13 [(61,7),(8191,16),(9661,7)]) else 
  if tag=4370 then (quote s 524287 2 0 2 12 [(61,7),(127,5),(1663,5),(9661,7)]) else 
  if tag=2892 then (quote s 524287 2 0 2 0 [(61,6),(127,5),(1663,5),(8191,13),(9661,6),(288383,7)]) else 
  if tag=375 then (quote s 0 2 0 2 11 [(61,7),(127,5),(1663,5),(8191,14),(9661,7),(524287,10)]) else 
  if tag=15464 then (quote s 524287 2 0 2 0 [(61,15),(1663,6),(9661,15),(131071,6),(196583,7)]) else 
  if tag=8092 then (quote s 524287 2 0 2 16 [(8191,21)]) else 
  if tag=12929 then (quote s 786431 4 0 2 8 [(61,19),(1663,8),(8191,45),(9661,21),(131071,7),(524287,30)]) else 
  if tag=10460 then (quote s 0 2 0 16 0 [(61,78),(8191,174),(9661,78),(524287,116)]) else 
  if tag=4125 then (quote s 0 2 0 2 0 [(61,10),(127,7),(1663,7),(9661,10),(196583,5),(524287,15)]) else 
  if tag=12063 then (quote s 524287 2 0 2 15 [(61,9),(127,6),(1663,6),(9661,9)]) else 
  if tag=5625 then (quote s 0 2 0 2 16 [(61,9),(127,7),(1663,7),(9661,9),(524287,14)]) else 
  if tag=16011 then (quote s 524287 2 0 2 0 [(127,5),(1663,5),(8191,16),(288383,9)]) else 
  if tag=12644 then (quote s 0 2 0 2 0 [(61,8),(127,6),(1663,6),(8191,18),(9661,8),(288383,10),(524287,12)]) else 
  if tag=11026 then (quote s 0 2 0 2 0 [(127,5),(1663,5),(8191,17),(524287,11)]) else 
  if tag=9366 then (quote s 0 2 0 2 13 [(127,6),(1663,6),(8191,17),(524287,12)]) else 
  if tag=11171 then (quote s 1178641 2 0 2 0 [(61,10),(1663,14),(131071,12),(196583,15)]) else 
  if tag=4083 then (quote s 1048447 2 0 2 0 [(1663,6),(131071,6),(374783,6),(524287,22)]) else 
  if tag=15214 then (quote s 786431 12 0 2 38 [(1663,33),(8191,186),(9661,24),(131071,30),(190753,7),(524287,124)]) else 
  if tag=12913 then (quote s 0 4 0 2 0 [(751,7),(1663,11),(8191,61),(131071,10),(524287,41)]) else 
  if tag=4740 then (quote s 0 2 0 2 0 [(127,9),(1663,10),(131071,5),(196583,6),(524287,21)]) else 
  if tag=9442 then (quote s 0 2 0 2 21 [(127,8),(1663,9),(9661,5),(131071,5),(524287,18)]) else 
  if tag=15696 then (quote s 0 12 0 2 122 [(61,70),(127,43),(751,19),(1663,57),(9661,70),(131071,25),(524287,105)]) else 
  if tag=13993 then (quote s 0 4 0 2 0 [(127,13),(1663,17),(8191,46),(131071,8),(288383,25),(524287,31)]) else 
  if tag=14175 then (quote s 1048447 2 0 2 0 [(61,12),(1663,5),(9661,12),(131071,5),(524287,18)]) else 
  if tag=14551 then (quote s 3405823 4 0 2 0 [(61,41),(1663,7),(131071,49)]) else 
  if tag=9479 then (quote s 3145327 4 0 2 0 [(1663,44),(131071,39),(524287,11),(1178641,16)]) else 
  if tag=13058 then (quote s 0 4 0 2 0 [(127,22),(751,9),(1663,30),(131071,13),(374783,15),(524287,54)]) else 
  if tag=11722 then (quote s 786431 4 0 2 16 [(127,22),(751,10),(1663,28),(9661,11),(131071,12),(524287,51)]) else 
  if tag=11514 then (quote s 0 4 0 2 0 [(1663,15),(131071,13),(374783,15),(524287,56),(1048447,28)]) else 
  if tag=13310 then (quote s 1048447 2 0 2 0 [(1663,8),(131071,7),(524287,28)]) else 
  if tag=8451 then (quote s 0 12 0 2 0 [(61,98),(1663,35),(9661,76),(131071,31),(524287,130),(1048447,65)]) else 
  if tag=6002 then (quote s 54493183 4 0 2 0 [(131071,61),(196583,6),(1178641,25)]) else 
  if tag=12673 then (quote s 0 2 0 2 0 [(751,6),(1663,9),(131071,8),(524287,33)]) else 
  if tag=5384 then (quote s 0 12 0 2 0 [(127,83),(751,34),(1663,115),(131071,50),(499711,6),(524287,212)]) else 
  if tag=3099 then (quote s 0 12 0 2 0 [(1663,60),(131071,53),(499711,6),(524287,226),(1048447,113)]) else 
  if tag=4344 then (quote s 3405823 4 0 2 0 [(1663,5),(131071,57),(524287,16),(1178641,24)]) else 
  if tag=3189 then (quote s 536866807 2 2147483646 2 0 [(196583,18),(1048573,6)]) else 
  if tag=14316 then (quote s 301732351 2 2147483646 2 0 [(61,13),(9661,6),(1048573,8),(3145327,8),(33554167,12)]) else 
  if tag=10451 then (quote s 0 12 2147483646 2 0 [(1048573,43),(3145327,67),(33554167,101)]) else none
private def state92 : State := follow initial [151,751,1663,4831,8191,9661]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=865 then (quote s 262111 4 524286 2 21 [(61,27),(751,15),(8191,13),(9661,6)]) else 
  if tag=997 then (quote s 3121087 2 0 2 0 [(61,14),(751,11),(1663,18)]) else 
  if tag=236 then (quote s 262111 12 524286 4 70 [(61,187),(1663,16),(8191,89),(9661,42)]) else 
  if tag=2490 then (quote s 262111 4 524286 2 0 [(61,31),(8191,15),(9661,7)]) else 
  if tag=2466 then (quote s 288383 4 524286 16 96 [(61,258),(127,39),(1663,39),(9661,55),(262111,139)]) else 
  if tag=946 then (quote s 1178641 2 0 2 0 [(61,12),(751,10),(131071,14)]) else 
  if tag=1832 then (quote s 0 2 0 2 0 [(61,9),(8191,19),(9661,9),(524287,13)]) else 
  if tag=687 then (quote s 524221 4 524286 2 16 [(61,9),(9661,9)]) else 
  if tag=2982 then (quote s 499711 4 524286 16 0 [(61,69),(9661,69),(262111,173)]) else 
  if tag=1914 then (quote s 499711 2 524286 16 0 [(262111,77),(288383,36)]) else 
  if tag=24 then (quote s 0 12 0 2 0 [(61,109),(751,89),(1663,147),(8191,9)]) else 
  if tag=2823 then (quote s 4194271 4 0 2 0 [(61,61),(127,7),(751,50),(131071,6)]) else 
  if tag=3884 then (quote s 0 12 0 2 0 [(127,8),(751,112),(8191,12),(131071,164),(1178641,68)]) else 
  if tag=2800 then (quote s 0 12 524286 2 0 [(127,16),(1663,22),(262111,67),(288383,32)]) else 
  if tag=2292 then (quote s 31981567 4 0 2 0 [(61,6),(1663,37),(48767,6),(6152191,61)]) else 
  if tag=960 then (quote s 1178641 12 0 2 0 [(61,90),(524287,29),(1048447,227)]) else 
  if tag=3131 then (quote s 11635993 2 0 2 0 [(61,22),(127,10),(131071,15)]) else none
private def state93 : State := follow initial [151,751,1663,4831,8191,16381]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=11439 then (quote s 79823 4 131070 2 8 [(61,17),(127,7),(751,15),(4831,19)]) else 
  if tag=25317 then (quote s 131071 2 524286 2 8 [(127,7),(751,7),(4831,19)]) else 
  if tag=32082 then (quote s 154591 2 524286 2 13 [(127,10),(751,10),(16381,5),(31231,5)]) else 
  if tag=14404 then (quote s 195071 4 524286 4 63 [(127,11),(751,30),(1663,11),(16381,18),(31231,13),(154591,29)]) else 
  if tag=17581 then (quote s 1048573 2 0 2 0 [(751,8),(1663,13),(48767,14),(131071,12)]) else 
  if tag=30610 then (quote s 393143 4 524286 2 17 [(154591,19)]) else 
  if tag=16051 then (quote s 1048573 4 0 2 0 [(751,9),(1663,15),(48767,16),(154591,72)]) else 
  if tag=2972 then (quote s 0 12 0 2 0 [(751,27),(16381,8),(131071,40),(154591,215),(524287,169)]) else 
  if tag=25829 then (quote s 3121087 4 0 2 0 [(751,29),(1663,47),(16381,9),(131071,42)]) else 
  if tag=17151 then (quote s 1236727 2 0 2 0 [(751,7),(1663,11),(48767,12)]) else 
  if tag=3214 then (quote s 2473453 2 0 2 0 [(751,10),(1663,17),(48767,18)]) else 
  if tag=10711 then (quote s 3405823 4 0 2 0 [(751,40),(1663,5),(16381,12),(131071,58)]) else 
  if tag=21937 then (quote s 0 12 0 2 0 [(751,80),(1663,132),(16381,24),(48767,142)]) else 
  if tag=11142 then (quote s 33548287 2 0 2 0 [(4194271,24),(6152191,24)]) else none
private def state94 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447,16777183]
private def pick94 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=23 then (quote s 97649791 2 0 2 0 [(61,6),(127,6),(1663,8),(6007,12),(6143,28)]) else 
  if tag=2546 then (quote s 2147483647 2 0 2 0 [(127,13),(151,11),(1663,6),(6007,6),(6143,11),(1048447,7)]) else 
  if tag=1212 then (quote s 0 2 2147483646 2 0 [(61,16),(151,5),(6143,5)]) else 
  if tag=3951 then (quote s 0 4 0 4 0 [(127,76),(151,68),(1663,35),(6007,26),(6143,59),(1048447,38),(31981567,17)]) else none
private def state95 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447,25161727]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3385 then (quote s 2147483647 2 0 2 0 [(127,18),(1663,10),(524287,8),(1048447,9)]) else 
  if tag=3692 then (quote s 0 12 0 2 0 [(127,165),(151,36),(1663,113),(524287,73),(1048447,82),(31981567,37)]) else none
private def state96 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048447]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1875 then (quote s 49209343 4 0 2 0 [(61,8),(127,29),(151,14),(1663,43),(6007,20),(6143,21)]) else 
  if tag=235 then (quote s 63782701 2 0 2 0 [(127,13),(1663,5),(6007,15),(6143,16)]) else 
  if tag=1577 then (quote s 49209343 4 0 2 0 [(61,17),(127,33),(6007,27),(6143,28),(32142463,13)]) else 
  if tag=1445 then (quote s 0 12 2147483646 2 0 [(61,40),(127,100),(151,67),(1663,163),(6143,77)]) else 
  if tag=2839 then (quote s 97649791 4 2147483646 2 0 [(6007,22),(6143,55),(32142463,25)]) else 
  if tag=1259 then (quote s 49930303 12 2147483646 2 0 [(61,113),(127,107),(6143,122),(32142463,55)]) else none
private def state97 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048573,25161727]
private def pick97 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1194 then (quote s 257139703 2 2147483646 2 0 [(1048573,6),(63463423,23)]) else none
private def state98 : State := follow initial [151,751,1663,6007,6143,8191,524287,1048573]
private def pick98 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1380 then (quote s 49209343 4 0 2 0 [(61,9),(127,28),(151,13),(1663,43),(6007,20),(6143,21),(8191,10)]) else 
  if tag=835 then (quote s 54493183 2 0 2 0 [(151,8),(1663,8),(6143,20),(8191,8)]) else 
  if tag=2865 then (quote s 54493183 2 0 4 0 [(61,26),(127,26),(1663,15),(6143,29),(8191,15)]) else 
  if tag=1319 then (quote s 63782701 2 0 2 0 [(127,13),(1663,8),(6007,15),(6143,16),(8191,8)]) else 
  if tag=735 then (quote s 49209343 4 0 2 0 [(61,17),(127,33),(6007,27),(6143,28),(32142463,13)]) else 
  if tag=2537 then (quote s 54493183 4 0 2 0 [(61,16),(127,32),(151,20),(1663,29),(6143,26),(8191,13)]) else 
  if tag=747 then (quote s 97649791 4 2147483646 2 0 [(6007,22),(6143,55),(32142463,25)]) else 
  if tag=1977 then (quote s 63782701 2 0 2 0 [(1663,12),(6143,23),(8191,12)]) else 
  if tag=239 then (quote s 49930303 12 2147483646 4 0 [(61,229),(127,209),(6143,242),(1048573,19),(32142463,108)]) else 
  if tag=3330 then (quote s 0 4 2147483646 2 0 [(61,16),(1048573,11),(32142463,61)]) else 
  if tag=1480 then (quote s 2147483647 2 0 2 0 [(151,6),(23982271,11),(24412447,10),(108973063,9)]) else 
  if tag=654 then (quote s 0 2 0 2 0 [(151,7),(23982271,12),(24412447,12),(108973063,10)]) else 
  if tag=3872 then (quote s 2147483647 2 0 2 0 [(24412447,7),(100646911,6),(108973063,6)]) else 
  if tag=1888 then (quote s 0 2 0 2 0 [(151,5),(24412447,7),(31981567,5),(100646911,6),(108973063,7)]) else 
  if tag=3488 then (quote s 0 2 0 2 0 [(151,8),(24412447,12),(31981567,8),(100646911,11),(108973063,11)]) else none
private def state99 : State := follow initial [151,751,1663,6007,6143,8191,524287]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3908 then (quote s 3405823 4 0 2 0 [(61,50),(127,22),(151,16),(1663,24),(6007,6),(6143,13),(524287,13)]) else 
  if tag=6481 then (quote s 7995391 2 0 2 0 [(61,12),(127,5),(1663,8),(6007,8),(524287,16)]) else 
  if tag=16009 then (quote s 7995391 2 0 2 0 [(61,9),(6007,7),(6143,13),(524287,13)]) else 
  if tag=14916 then (quote s 3405823 4 0 2 0 [(61,65),(151,20),(1663,8),(6007,8),(524287,16)]) else 
  if tag=640 then (quote s 0 4 0 2 0 [(61,70),(127,5),(151,21),(6007,10),(6143,17),(524287,17)]) else 
  if tag=3459 then (quote s 16777183 4 0 4 0 [(61,100),(127,51),(151,21),(6007,99),(1572607,9)]) else 
  if tag=9775 then (quote s 9432061 4 0 2 0 [(127,14),(1663,18),(6007,26),(8191,5),(524287,58)]) else 
  if tag=8806 then (quote s 9432061 4 0 2 0 [(6007,15),(6143,42),(524287,42)]) else 
  if tag=6077 then (quote s 7995391 4 0 2 0 [(61,29),(151,6),(6007,25),(524287,44)]) else 
  if tag=7238 then (quote s 4716031 12 0 2 0 [(61,250),(151,9),(6007,46),(524287,80)]) else 
  if tag=13485 then (quote s 15990781 2 0 2 0 [(127,6),(151,5),(1663,8),(6007,10),(524287,23)]) else 
  if tag=12718 then (quote s 15990781 2 0 2 0 [(6007,6),(6143,18),(524287,18)]) else 
  if tag=1781 then (quote s 24412447 12 2147483646 2 0 [(127,43),(1663,115),(6007,127),(8191,22),(9432061,83)]) else 
  if tag=15336 then (quote s 18864121 12 0 2 0 [(6007,77),(6143,224),(9432061,50)]) else 
  if tag=12149 then (quote s 15990781 12 0 2 0 [(151,22),(6007,103),(524287,250),(7995391,25)]) else 
  if tag=14558 then (quote s 0 4 0 2 0 [(127,15),(151,10),(1663,21),(6007,25),(8191,5),(524287,57)]) else 
  if tag=15280 then (quote s 0 4 0 2 0 [(151,6),(6007,16),(6143,43),(524287,43)]) else 
  if tag=7034 then (quote s 16777183 12 0 2 0 [(6007,91),(9432061,223)]) else 
  if tag=2159 then (quote s 25161727 4 0 2 0 [(6007,45),(6143,20),(9432061,30)]) else 
  if tag=3622 then (quote s 25161727 2 0 2 0 [(6007,21),(6143,9),(18864121,11)]) else 
  if tag=10180 then (quote s 2147483647 4 0 2 0 [(127,32),(6007,12),(1572607,19),(75456487,48)]) else none
private def state100 : State := follow initial [151,751,1663,6007,6143]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2730 then (quote s 1689607 4 0 16 0 [(61,179),(127,143),(151,67),(1663,194),(6143,104),(1048447,367)]) else 
  if tag=3922 then (quote s 2096893 2 0 2 0 [(61,16),(127,8),(151,7),(1663,18)]) else 
  if tag=2655 then (quote s 3405823 4 0 2 0 [(61,53),(127,24),(151,17),(1663,25),(6007,7)]) else 
  if tag=3908 then (quote s 0 4 0 2 0 [(61,80),(127,6),(151,24),(6007,12)]) else none
private def state101 : State := follow initial [151,751,1663]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=15084 then (quote s 9011 2 0 2 0 [(61,12),(127,8),(8191,27)]) else 
  if tag=4279 then (quote s 31231 2 131070 2 10 [(127,9),(1663,5),(4831,5),(8191,5)]) else 
  if tag=11448 then (quote s 15493 2 131070 2 7 [(61,17),(127,7)]) else 
  if tag=6909 then (quote s 131071 2 524286 16 0 [(61,74),(7247,54),(8191,141)]) else 
  if tag=10571 then (quote s 92957 4 131070 2 6 [(751,6),(4831,18),(8191,17)]) else 
  if tag=9719 then (quote s 24571 2 131070 2 0 [(61,25),(751,5)]) else 
  if tag=21529 then (quote s 0 4 131070 2 28 [(127,20),(751,5),(1663,13),(4831,13),(8191,12)]) else 
  if tag=13292 then (quote s 48767 2 131070 2 9 [(1663,8),(6007,5)]) else 
  if tag=26940 then (quote s 262111 4 524286 2 0 [(61,29),(127,5),(1663,5),(7247,21),(8191,14)]) else 
  if tag=29207 then (quote s 463807 12 524286 2 0 [(61,107),(127,14),(1663,19),(131071,8),(262111,57)]) else 
  if tag=8947 then (quote s 1983103 2 0 2 0 [(751,12),(1663,20),(524287,5)]) else 
  if tag=16442 then (quote s 499711 4 524286 2 0 [(127,7),(1663,7),(262111,22)]) else 
  if tag=9350 then (quote s 6152191 2 0 2 0 [(151,5),(1663,7),(16381,17)]) else 
  if tag=3823 then (quote s 3405823 2 0 2 0 [(751,21),(16381,6),(524287,8)]) else 
  if tag=22330 then (quote s 33548287 12 0 2 0 [(151,53),(1663,103),(15493,5),(16381,53),(6152191,170)]) else 
  if tag=15662 then (quote s 0 4 0 2 0 [(151,5),(751,70),(16381,21),(524287,28)]) else 
  if tag=7433 then (quote s 49217527 2 0 2 0 [(1663,30),(6152191,8)]) else 
  if tag=4706 then (quote s 0 12 2147483646 2 0 [(1663,146),(15493,7),(6152191,238)]) else none
private def state102 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903,131071,499711,524287,1048447]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1291 then (quote s 4194271 2 0 2 0 [(751,31),(499711,5),(524287,12)]) else 
  if tag=2255 then (quote s 6152191 2 0 2 0 [(499711,10),(524287,24),(4194271,12)]) else 
  if tag=4042 then (quote s 49217527 2 0 2 0 [(52813,10),(115903,5),(499711,27),(6152191,6)]) else 
  if tag=375 then (quote s 0 12 2147483646 2 0 [(751,84),(52813,89),(131071,7),(499711,25),(2096893,5)]) else 
  if tag=318 then (quote s 63963007 2 0 2 0 [(52813,15),(115903,7),(6152191,9)]) else 
  if tag=3861 then (quote s 0 12 2147483646 2 0 [(52813,72),(115903,33),(499711,213),(49217527,87)]) else 
  if tag=753 then (quote s 196870111 12 2147483646 2 0 [(52813,39),(115903,237),(1048447,8),(6152191,5),(63963007,33)]) else 
  if tag=2 then (quote s 63963007 12 2147483646 2 0 [(52813,136),(115903,61),(33554167,16),(49217527,163)]) else 
  if tag=3145 then (quote s 0 4 0 2 0 [(52813,40),(115903,18),(6152191,24),(33554167,5),(63963007,40)]) else 
  if tag=3484 then (quote s 2147483647 4 0 2 0 [(115903,51),(1048447,27),(6152191,15),(127926013,13)]) else 
  if tag=1274 then (quote s 1730576383 4 2147483646 2 0 [(115903,13),(1048447,7),(63963007,27)]) else 
  if tag=2108 then (quote s 237369343 2 2147483646 2 0 [(52813,7),(33554167,12),(63963007,6)]) else 
  if tag=3702 then (quote s 127926013 12 2147483646 16 0 [(115903,1838),(1048447,61),(33554167,482),(63963007,253)]) else 
  if tag=942 then (quote s 0 4 2147483646 2 0 [(52813,11),(115903,66),(33554167,18)]) else 
  if tag=1043 then (quote s 8588877823 2 0 2 0 [(6152191,23),(127926013,20)]) else 
  if tag=3037 then (quote s 3797909503 4 0 4 0 [(1048447,127),(6152191,73),(127926013,63)]) else 
  if tag=251 then (quote s 2147483647 2 0 2 0 [(115903,20),(1048447,11),(127926013,6)]) else 
  if tag=51 then (quote s 1073733343 12 2147483646 2 0 [(52813,88),(1048447,18),(63963007,75)]) else 
  if tag=3292 then (quote s 12599687167 4 0 2 0 [(1048447,12),(4194271,12),(127926013,95)]) else none
private def state103 : State := follow initial [151,751,1811,3301,8191,26407,52813,115903]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1591 then (quote s 524287 4 0 2 0 [(751,8),(8191,73),(131071,12)]) else 
  if tag=2275 then (quote s 1048447 2 0 2 0 [(61,6),(751,5),(131071,7),(524287,27)]) else 
  if tag=710 then (quote s 1048573 2 0 2 0 [(61,8),(751,6),(131071,9),(1048447,19)]) else 
  if tag=2874 then (quote s 0 12 0 2 0 [(61,71),(751,58),(52813,5),(131071,85),(1048447,180)]) else 
  if tag=3859 then (quote s 49217527 2 0 2 0 [(52813,10),(115903,5),(499711,27),(6152191,6)]) else 
  if tag=496 then (quote s 63963007 2 0 2 0 [(52813,15),(115903,7),(6152191,9)]) else 
  if tag=2547 then (quote s 0 12 2147483646 2 0 [(52813,72),(115903,33),(499711,213),(49217527,87)]) else 
  if tag=1213 then (quote s 63963007 12 2147483646 2 0 [(52813,135),(115903,61),(1048573,7),(33554167,16),(49217527,162)]) else 
  if tag=2151 then (quote s 0 4 0 2 0 [(52813,40),(115903,18),(6152191,24),(33554167,5),(63963007,39)]) else 
  if tag=1486 then (quote s 237369343 2 2147483646 2 0 [(52813,7),(1048573,5),(33554167,12),(63963007,6)]) else 
  if tag=2396 then (quote s 0 4 2147483646 2 0 [(52813,11),(115903,66),(1048573,8),(33554167,18)]) else 
  if tag=234 then (quote s 1730576383 4 2147483646 2 0 [(1048573,20),(63963007,25)]) else 
  if tag=1607 then (quote s 0 4 2147483646 256 0 [(1048573,2005),(33554167,4753),(63963007,2494)]) else none
private def state104 : State := follow initial [151,751,1811,3301,8191,26407]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=426 then (quote s 131071 4 524286 16 0 [(61,166),(8191,317)]) else 
  if tag=3121 then (quote s 0 2 0 4 0 [(751,30),(26407,15),(131071,43)]) else 
  if tag=2417 then (quote s 131071 2 524286 4 0 [(8191,35),(91621,9)]) else 
  if tag=3690 then (quote s 0 2 524286 4 0 [(8191,39),(91621,10)]) else 
  if tag=1757 then (quote s 0 4 524286 2 0 [(61,22),(8191,41)]) else 
  if tag=407 then (quote s 262111 4 524286 2 0 [(8191,16),(91621,16)]) else 
  if tag=133 then (quote s 0 4 0 2 0 [(1811,28),(52813,7),(131071,12),(524287,52)]) else none
private def state105 : State := follow initial [151,751,1811,3301]
private def pick105 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1045 then (quote s 31231 2 131070 2 0 [(61,5),(751,5),(1811,9),(8191,6)]) else 
  if tag=666 then (quote s 1610887 2 0 4 0 [(61,29),(751,24),(131071,35)]) else 
  if tag=858 then (quote s 33554167 12 2147483646 2 0 [(115903,30),(6152191,255)]) else none
private def state106 : State := follow initial [151,751,1811,6007,7243,8191,15493]
private def pick106 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1654 then (quote s 624727 2 0 2 0 [(8191,27),(15493,8),(131071,5)]) else 
  if tag=3480 then (quote s 0 2 0 2 0 [(13,7),(6007,7),(8191,12),(524287,8)]) else 
  if tag=3160 then (quote s 1048447 4 0 2 0 [(15493,31),(131071,16),(524287,68)]) else 
  if tag=143 then (quote s 0 12 0 2 0 [(8191,213),(15493,65),(131071,34)]) else 
  if tag=651 then (quote s 0 4 0 2 0 [(8191,43),(15493,13),(524287,29)]) else 
  if tag=1560 then (quote s 1048573 12 0 2 0 [(15493,201),(131071,104),(524287,28)]) else 
  if tag=1391 then (quote s 1983103 2 0 2 0 [(131071,13),(1048447,27)]) else 
  if tag=2551 then (quote s 0 12 0 2 0 [(13,23),(6007,17),(131071,104),(524287,28),(1048447,221)]) else 
  if tag=3503 then (quote s 33554167 4 0 2 0 [(13,37),(6007,70),(1048447,11),(1048573,6)]) else 
  if tag=2726 then (quote s 824970847 2 2147483646 2 0 [(1048573,7),(33554167,15)]) else none
private def state107 : State := follow initial [151,751,1811,6007,7243,8191,16381,131071,188317,376633]
private def pick107 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3596 then (quote s 31981567 4 0 256 0 [(61,712),(127,2008),(6007,3018),(16381,6641),(131071,2454)]) else 
  if tag=3354 then (quote s 33548287 2 0 2 0 [(127,7),(6007,15),(16381,5),(131071,11)]) else 
  if tag=871 then (quote s 0 4 0 2 0 [(127,37),(16381,26),(131071,29),(376633,13),(7995391,15)]) else 
  if tag=2649 then (quote s 6249586687 4 0 2 0 [(127,18),(16381,18),(376633,49),(1023410041,18)]) else none
private def state108 : State := follow initial [151,751,1811]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1240 then (quote s 188317 4 524286 16 0 [(13,81),(61,261),(127,54),(6007,59)]) else 
  if tag=719 then (quote s 0 2 524286 2 0 [(13,11),(7243,11),(8191,15)]) else 
  if tag=2463 then (quote s 0 4 524286 2 0 [(13,8),(6007,8),(8191,56)]) else 
  if tag=1993 then (quote s 0 4 0 2 0 [(61,41),(127,5),(6007,8),(16381,10),(131071,48),(524287,13)]) else none
private def state109 : State := follow initial [151,751,1951,3301,6007,15607]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3481 then (quote s 0 2 0 2 16 [(151,5),(3301,6),(6007,7),(524287,11)]) else 
  if tag=1992 then (quote s 0 4 0 2 45 [(151,9),(3301,13),(6007,15),(499423,6),(524287,29)]) else 
  if tag=1159 then (quote s 29025823 12 0 2 0 [(6007,82),(633791,94),(4194271,121)]) else 
  if tag=2705 then (quote s 805300211 4 2147483646 2 21 [(151,18),(3301,9),(6007,7),(15607,13),(524287,19)]) else 
  if tag=1654 then (quote s 2147483647 2 0 2 7 [(151,6),(3301,7),(6007,5),(15607,5),(524287,6)]) else 
  if tag=509 then (quote s 0 2 0 2 8 [(151,7),(3301,9),(6007,7),(15607,7),(524287,7)]) else none
private def state110 : State := follow initial [151,751,1951,3301,6007,26407,52813,131071]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=298 then (quote s 524287 2 0 2 0 [(1951,13),(131071,8),(144167,13)]) else 
  if tag=924 then (quote s 0 2 0 2 18 [(151,6),(1951,5),(6007,9),(524287,13)]) else 
  if tag=3837 then (quote s 63798103 4 2147483646 2 0 [(1951,41),(52813,55),(33554167,7)]) else none
private def state111 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,499423,524287]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2116 then (quote s 4194271 2 0 2 10 [(151,6),(751,23),(26407,12),(524287,9)]) else 
  if tag=1342 then (quote s 6152191 12 0 16 0 [(26407,894),(131071,169),(524287,720),(2996537,1511)]) else 
  if tag=2061 then (quote s 4194271 4 0 2 0 [(751,74),(26407,36),(131071,7),(499423,7)]) else 
  if tag=421 then (quote s 6152191 4 0 16 267 [(151,112),(751,170),(26407,265),(499423,48),(524287,214),(4194271,107)]) else 
  if tag=349 then (quote s 13520383 2 0 2 0 [(131071,7),(524287,27),(6152191,14)]) else 
  if tag=1546 then (quote s 13520383 4 0 4 52 [(151,41),(26407,19),(499423,18),(524287,81),(4194271,41),(6152191,42)]) else 
  if tag=1396 then (quote s 0 12 2147483646 2 0 [(151,5),(262111,5),(499423,90),(3145721,34),(4194271,202),(13520383,63)]) else 
  if tag=606 then (quote s 16777183 2 0 2 0 [(131071,10),(6152191,22)]) else 
  if tag=2710 then (quote s 16777183 2 0 2 0 [(131071,10),(6152191,21),(13520383,7)]) else 
  if tag=3162 then (quote s 14843903 4 0 2 5 [(262111,5),(499423,12),(524287,53),(4194271,27),(6152191,28),(13520383,9)]) else 
  if tag=2629 then (quote s 108163063 2 2147483646 2 0 [(151,7),(751,6),(262111,5),(2996537,13),(4194271,6)]) else 
  if tag=1070 then (quote s 49217527 2 0 2 0 [(131071,22),(6152191,8),(13520383,15)]) else 
  if tag=448 then (quote s 0 12 2147483646 2 0 [(151,5),(131071,95),(2996537,9),(6152191,206),(13520383,63)]) else 
  if tag=1088 then (quote s 16777183 2 0 2 0 [(499423,8),(4194271,17),(6152191,17),(13520383,6)]) else 
  if tag=2539 then (quote s 33554167 2 0 2 0 [(499423,12),(6152191,26),(13520383,8)]) else 
  if tag=1577 then (quote s 67108351 2 0 4 0 [(13520383,43),(49217527,45)]) else 
  if tag=3189 then (quote s 0 12 2147483646 2 0 [(499423,91),(6152191,210),(13520383,64),(33554167,7)]) else none
private def state112 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,499423]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1149 then (quote s 786431 4 0 2 39 [(151,29),(751,17),(26407,6),(131071,17),(499423,14)]) else 
  if tag=4049 then (quote s 4194271 2 0 2 9 [(151,5),(751,21),(26407,10)]) else 
  if tag=1353 then (quote s 6152191 2 0 2 14 [(151,7),(751,11),(26407,15),(4194271,7)]) else 
  if tag=1245 then (quote s 5070133 2 0 2 0 [(751,32),(4194271,7)]) else 
  if tag=898 then (quote s 11986147 4 0 2 0 [(26407,58),(131071,11),(6152191,24)]) else 
  if tag=788 then (quote s 0 4 0 16 183 [(151,147),(26407,362),(499423,65),(4194271,146),(6152191,150)]) else 
  if tag=736 then (quote s 49217527 2 0 2 0 [(131071,20),(6152191,7),(13520383,13)]) else 
  if tag=2064 then (quote s 67108351 2 0 2 0 [(13520383,20),(49217527,20)]) else 
  if tag=1379 then (quote s 196870111 2 2147483646 2 0 [(151,9),(262111,7),(6152191,6),(33554167,12)]) else none
private def state113 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111,524287,633767]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2445 then (quote s 2535067 2 0 2 0 [(751,13),(131071,19),(524287,6)]) else 
  if tag=172 then (quote s 4194271 4 0 2 0 [(751,40),(524287,16),(2535067,48)]) else 
  if tag=2897 then (quote s 5070133 2 0 2 0 [(751,29),(524287,12),(4194271,6)]) else 
  if tag=467 then (quote s 196870111 2 2147483646 2 0 [(151,7),(262111,7),(1048573,5),(6152191,5),(67108351,21)]) else 
  if tag=2123 then (quote s 16777183 2 0 2 0 [(4194271,20),(6152191,20)]) else 
  if tag=3648 then (quote s 12599687167 2 0 2 0 [(151,12),(6152191,12),(162244351,23)]) else 
  if tag=2320 then (quote s 12599687167 2 0 16 0 [(151,106),(6152191,106),(162244351,202)]) else none
private def state114 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,262111]
private def pick114 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2088 then (quote s 524287 2 0 4 56 [(151,19),(751,9),(26407,18),(131071,10)]) else 
  if tag=2923 then (quote s 786431 2 0 2 17 [(151,17),(751,9),(131071,8)]) else 
  if tag=1569 then (quote s 927743 12 0 2 57 [(151,31),(751,59),(26407,18),(131071,53),(524287,225)]) else 
  if tag=2120 then (quote s 4194271 2 0 2 9 [(151,5),(751,21),(26407,10),(524287,8)]) else 
  if tag=1715 then (quote s 1048573 2 0 2 0 [(751,12),(26407,6),(131071,17),(524287,5)]) else 
  if tag=2215 then (quote s 4194271 4 0 2 0 [(751,67),(26407,33),(131071,7)]) else 
  if tag=3023 then (quote s 0 12 0 2 0 [(751,128),(26407,63),(131071,188)]) else 
  if tag=298 then (quote s 6152191 2 0 2 13 [(151,7),(751,11),(26407,14),(524287,12),(4194271,6)]) else 
  if tag=4079 then (quote s 0 4 0 2 20 [(151,16),(26407,39),(524287,32),(4194271,16),(6152191,16)]) else 
  if tag=3866 then (quote s 13520383 12 2147483646 2 0 [(151,8),(15607,5),(26407,5),(262111,5),(786431,7),(4194271,209),(6152191,214)]) else 
  if tag=586 then (quote s 33554167 2 0 2 0 [(3145721,6),(6152191,33)]) else 
  if tag=1548 then (quote s 108163063 12 2147483646 2 0 [(151,26),(3145721,166),(4194271,14),(6152191,159)]) else 
  if tag=3510 then (quote s 196870111 2 2147483646 2 0 [(151,16),(262111,6),(786431,10),(1048573,6),(4194271,8),(6152191,6)]) else none
private def state115 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,288383,499423,524287]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2388 then (quote s 13520383 2 0 2 0 [(131071,7),(499423,7),(524287,30)]) else 
  if tag=1866 then (quote s 16777183 2 0 2 0 [(131071,11),(499423,11),(13520383,8)]) else 
  if tag=2619 then (quote s 696733327 2 2147483646 2 0 [(1048573,8)]) else none
private def state116 : State := follow initial [151,751,1951,3301,8191,15607,26407,131071,499423,524287]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1841 then (quote s 1048447 2 0 2 6 [(151,5),(751,5),(131071,6),(499423,5),(524287,23)]) else 
  if tag=2188 then (quote s 1048447 12 0 2 0 [(751,30),(131071,44),(524287,187),(633767,116)]) else 
  if tag=2581 then (quote s 1048447 2 0 2 0 [(751,5),(131071,8),(524287,32)]) else 
  if tag=1708 then (quote s 0 4 0 4 35 [(151,15),(751,25),(26407,9),(131071,27),(499423,18),(524287,114),(1048447,57)]) else 
  if tag=2419 then (quote s 2096893 2 0 2 0 [(751,8),(131071,11),(633767,29)]) else 
  if tag=3873 then (quote s 1048573 2 0 2 0 [(751,8),(131071,11),(1048447,23)]) else 
  if tag=559 then (quote s 1048573 2 0 2 0 [(751,6),(131071,9),(1048447,19)]) else 
  if tag=3606 then (quote s 0 12 0 2 0 [(751,73),(26407,36),(131071,106),(499423,7),(1048447,226)]) else 
  if tag=1963 then (quote s 0 4 0 2 0 [(751,19),(26407,10),(131071,28),(1048447,60)]) else 
  if tag=2941 then (quote s 0 12 0 2 0 [(751,58),(131071,85),(499423,5),(524287,23),(633767,224)]) else 
  if tag=2808 then (quote s 2535067 12 0 2 0 [(751,155),(131071,227),(499423,14),(633767,10)]) else 
  if tag=3574 then (quote s 4194271 4 0 2 0 [(751,45),(131071,5),(2535067,55)]) else 
  if tag=2657 then (quote s 5070133 2 0 2 0 [(751,36),(4194271,7)]) else 
  if tag=3641 then (quote s 0 2 2147483646 2 0 [(151,11),(131071,11),(1048573,7)]) else 
  if tag=2989 then (quote s 196870111 2 2147483646 2 0 [(151,6),(1048573,6),(6152191,6),(33554167,13)]) else 
  if tag=1678 then (quote s 2147483647 2 0 2 0 [(151,5),(1048447,11),(5070133,10),(63926143,11)]) else 
  if tag=1457 then (quote s 2147483647 2 0 2 0 [(151,5),(1048447,8),(5070133,7),(63926143,8)]) else 
  if tag=406 then (quote s 0 2 0 2 0 [(151,5),(1048447,8),(5070133,7),(63926143,9)]) else 
  if tag=117 then (quote s 2147483647 12 0 2 0 [(151,33),(1048447,108),(5070133,118),(63926143,113),(196870111,14)]) else 
  if tag=3575 then (quote s 0 12 0 2 0 [(151,37),(1048447,120),(5070133,131),(63926143,126),(196870111,16)]) else 
  if tag=2970 then (quote s 0 2 0 2 0 [(151,6),(1048447,12),(5070133,11),(63926143,12)]) else none
private def state117 : State := follow initial [151,751,1951,3301,8191,15607,26407]
private def pick117 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=470 then (quote s 288383 4 524286 2 14 [(151,5),(8191,16),(15607,22),(26407,6)]) else 
  if tag=3720 then (quote s 524287 2 0 2 15 [(151,6),(8191,17),(26407,6)]) else 
  if tag=1056 then (quote s 524221 4 524286 2 19 [(151,7),(26407,7)]) else 
  if tag=315 then (quote s 499423 4 524286 2 0 [(8191,17),(288383,9)]) else 
  if tag=1274 then (quote s 524287 2 0 2 0 [(8191,25),(288383,14)]) else 
  if tag=4023 then (quote s 524287 4 0 2 42 [(151,13),(751,6),(8191,43),(26407,12),(131071,7),(499423,6)]) else 
  if tag=396 then (quote s 633767 4 0 16 291 [(151,117),(751,58),(8191,374),(131071,59),(524287,250)]) else 
  if tag=3949 then (quote s 0 2 0 2 0 [(751,10),(26407,5),(131071,15),(196583,18)]) else 
  if tag=2101 then (quote s 1048573 2 0 2 0 [(751,11),(26407,5),(131071,15),(196583,19)]) else 
  if tag=875 then (quote s 1048447 12 0 2 0 [(26407,14),(131071,43),(288383,143),(524287,180)]) else 
  if tag=1251 then (quote s 0 12 0 2 0 [(751,18),(8191,167),(131071,26),(524287,111),(633767,69)]) else 
  if tag=2580 then (quote s 0 2 0 2 20 [(151,7),(26407,7),(524287,15)]) else 
  if tag=3939 then (quote s 1153531 12 0 2 0 [(26407,37),(131071,112),(1048447,238)]) else 
  if tag=1638 then (quote s 0 12 0 2 0 [(26407,35),(131071,104),(524287,28),(1048447,221)]) else 
  if tag=1414 then (quote s 13520383 12 2147483646 2 0 [(151,9),(196583,12),(4194271,188),(6152191,193)]) else 
  if tag=3861 then (quote s 108163063 2 0 2 0 [(151,8),(196583,11),(6152191,27)]) else 
  if tag=3058 then (quote s 633335071 2 2147483646 2 0 [(151,6),(15607,10),(26407,9),(131071,5),(1048573,6),(3145327,9)]) else 
  if tag=386 then (quote s 474944527 2 2147483646 2 0 [(151,8),(196583,15),(1048573,5),(4194271,7),(6152191,5)]) else 
  if tag=1889 then (quote s 0 12 2147483646 2 0 [(15607,61),(26407,61),(1048573,40),(3145327,62)]) else none
private def state118 : State := follow initial [151,751,1951,3301,8191,16381,26407]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=16504 then (quote s 249727 2 524286 2 10 [(751,8),(16381,5)]) else 
  if tag=9 then (quote s 288383 2 524286 2 8 [(16381,6)]) else 
  if tag=11852 then (quote s 0 2 0 2 15 [(151,6),(1951,5),(26407,6),(524287,11)]) else 
  if tag=6470 then (quote s 63918661 4 0 2 0 [(151,27),(1951,17),(16381,27),(52813,22)]) else 
  if tag=15294 then (quote s 33548287 2 0 2 8 [(151,10),(16381,10),(52813,8),(11721607,8)]) else 
  if tag=8031 then (quote s 0 4 0 2 54 [(151,12),(751,6),(26407,15),(131071,9),(249727,14),(524287,37)]) else 
  if tag=27342 then (quote s 1048573 4 0 2 0 [(16381,5),(26407,7),(131071,21),(288383,70),(524287,6)]) else 
  if tag=24458 then (quote s 4194271 2 0 16 0 [(16381,129),(26407,213),(131071,41)]) else none
private def state119 : State := follow initial [151,751,1951,3301]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1051 then (quote s 9011 2 0 2 0 [(1951,18),(3301,18)]) else 
  if tag=15652 then (quote s 131071 2 524286 2 5 [(751,5),(1951,10),(4831,14)]) else 
  if tag=9362 then (quote s 524287 2 0 2 0 [(8191,16),(9011,19)]) else 
  if tag=10362 then (quote s 0 2 131070 16 0 [(1951,35),(8191,49),(26407,137)]) else 
  if tag=15995 then (quote s 154591 2 524286 2 7 [(751,7),(1951,14)]) else 
  if tag=9344 then (quote s 144167 4 524286 16 93 [(151,33),(1951,285),(6007,46)]) else 
  if tag=13574 then (quote s 0 2 524286 4 22 [(1951,25),(6007,22)]) else 
  if tag=4816 then (quote s 576703 4 0 2 0 [(1951,13),(8191,48),(524287,32)]) else 
  if tag=3857 then (quote s 249727 2 524286 2 10 [(751,9),(154591,6)]) else 
  if tag=15893 then (quote s 0 4 0 2 0 [(751,8),(6143,50),(131071,12),(524287,50)]) else 
  if tag=10620 then (quote s 288383 2 524286 2 7 [(154591,7)]) else 
  if tag=148 then (quote s 1572607 4 0 2 0 [(751,40),(6143,16),(131071,58)]) else none
private def state120 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071,231871,405781,463741,524287]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3074 then (quote s 1048573 2 0 2 0 [(751,11),(131071,17),(463741,8),(524287,5)]) else 
  if tag=2228 then (quote s 6152191 2 0 2 0 [(16381,12),(463741,26)]) else 
  if tag=1070 then (quote s 14839711 4 0 2 0 [(127,12),(16381,59),(405781,6),(463741,6),(4194271,39)]) else 
  if tag=1104 then (quote s 14839711 2 0 2 0 [(127,6),(16381,20),(131071,8),(6152191,14)]) else 
  if tag=1703 then (quote s 66572383 2 0 2 0 [(127,9),(131071,29),(463741,9)]) else 
  if tag=2123 then (quote s 29679421 12 0 2 0 [(127,47),(16381,166),(131071,65),(405781,20),(6152191,113)]) else 
  if tag=607 then (quote s 33548287 2 0 2 0 [(127,6),(16381,6),(131071,11),(6152191,24)]) else 
  if tag=1448 then (quote s 0 4 0 2 0 [(127,11),(131071,30),(405781,11),(6152191,64)]) else 
  if tag=3949 then (quote s 2147483647 2 0 2 0 [(127,11),(463741,18)]) else 
  if tag=3936 then (quote s 0 2 0 2 0 [(127,11),(751,8),(463741,19),(811561,8)]) else 
  if tag=3091 then (quote s 0 2 2147483646 2 0 [(751,8),(1048573,6),(33554167,13)]) else none
private def state121 : State := follow initial [151,751,1951,3623,8191,15607,16381,131071]
private def pick121 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1010 then (quote s 4194271 4 0 2 0 [(13,27),(15607,22),(16381,17),(131071,11),(190753,5),(463741,37)]) else 
  if tag=1598 then (quote s 0 4 0 2 0 [(13,12),(16381,13),(131071,62),(190753,6),(231871,14)]) else 
  if tag=3005 then (quote s 0 12 0 2 0 [(13,61),(15607,46),(16381,36),(131071,180),(190753,8),(231871,41),(524287,48)]) else 
  if tag=2946 then (quote s 0 12 0 2 0 [(751,26),(16381,8),(131071,37),(231871,9),(405781,178),(524287,158)]) else 
  if tag=1132 then (quote s 0 2 0 2 0 [(13,6),(127,6),(751,6),(131071,7),(524287,27)]) else 
  if tag=3733 then (quote s 14839711 4 0 2 0 [(13,26),(15607,19),(16381,34),(190753,7),(463741,7),(4194271,23)]) else 
  if tag=1397 then (quote s 2479801 12 0 2 0 [(13,26),(127,9),(751,116),(16381,34),(131071,169),(463741,77),(499423,10)]) else 
  if tag=2244 then (quote s 25970047 12 0 2 0 [(13,28),(16381,141),(4194271,94),(14839711,93)]) else 
  if tag=812 then (quote s 14839711 2 0 2 0 [(16381,19),(499423,6),(4194271,13)]) else 
  if tag=123 then (quote s 29679421 4 0 65536 0 [(16381,1803907),(499423,532511),(4194271,1202394)]) else none
private def state122 : State := follow initial [151,751,1951,4831,6007,6143]
private def pick122 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2828 then (quote s 7928863 4 0 2 0 [(13,25),(127,9),(6007,24),(6143,34),(154591,15)]) else 
  if tag=3309 then (quote s 624727 2 0 2 0 [(1951,8),(6143,19),(524287,19)]) else 
  if tag=2687 then (quote s 1572607 2 0 16 0 [(13,51),(127,133),(4831,45),(6007,39),(6143,154),(524287,54)]) else 
  if tag=1361 then (quote s 97649791 2 0 2 0 [(13,17),(6007,8),(6143,14),(3995647,7)]) else 
  if tag=1088 then (quote s 24412447 2 0 4 0 [(127,17),(4831,15),(6007,45),(249727,18)]) else 
  if tag=2274 then (quote s 9995647 4 0 16 0 [(13,66),(127,193),(4831,143),(6007,186),(249727,54),(524287,408)]) else 
  if tag=3198 then (quote s 16777183 2 0 2 0 [(127,13),(6007,23),(249727,7)]) else none
private def state123 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591,262111]
private def pick123 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3935 then (quote s 633967 2 0 2 0 [(1951,8),(131071,5),(154591,24)]) else 
  if tag=1203 then (quote s 1236727 2 0 2 0 [(1951,12),(131071,7),(633967,25)]) else 
  if tag=953 then (quote s 3995647 4 0 2 0 [(6007,8),(131071,86),(524287,23)]) else 
  if tag=1639 then (quote s 1267933 4 0 2 0 [(1951,34),(131071,20),(1236727,36)]) else 
  if tag=628 then (quote s 49209343 2 0 2 0 [(1951,12),(131071,28)]) else 
  if tag=2915 then (quote s 49209343 2 0 2 0 [(1951,13),(131071,31)]) else 
  if tag=1771 then (quote s 255721471 2 2147483646 2 0 [(1951,10),(154591,6),(262111,8),(67108351,20)]) else none
private def state124 : State := follow initial [151,751,1951,4831,6007,8191,39623,131071,154591]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3294 then (quote s 524287 12 0 2 0 [(1951,24),(8191,91),(39623,149),(131071,15),(154591,77)]) else 
  if tag=1877 then (quote s 633967 12 0 2 0 [(8191,178),(131071,28),(154591,151)]) else 
  if tag=958 then (quote s 633967 12 0 2 0 [(1951,35),(8191,133),(131071,21),(154591,113),(524287,89)]) else 
  if tag=2616 then (quote s 1048573 12 0 2 0 [(6007,6),(131071,58),(154591,315),(524287,16)]) else 
  if tag=581 then (quote s 1048573 4 0 2 0 [(1951,16),(131071,10),(154591,51),(633967,33)]) else 
  if tag=1680 then (quote s 1236727 4 0 2 0 [(131071,34),(524287,10),(1048447,73)]) else 
  if tag=2889 then (quote s 1236727 2 0 2 0 [(1951,10),(131071,6),(633967,21),(1048447,13)]) else 
  if tag=2421 then (quote s 0 12 0 2 0 [(1951,59),(131071,35),(154591,190),(633967,123)]) else 
  if tag=421 then (quote s 2473453 12 0 2 0 [(6007,26),(131071,281),(249727,10),(524287,75)]) else 
  if tag=3958 then (quote s 1236727 12 0 2 0 [(1951,79),(6007,5),(131071,47),(633967,166),(1048447,101)]) else 
  if tag=1813 then (quote s 1267933 2 0 2 0 [(1951,13),(131071,8),(1048447,16),(1236727,14)]) else 
  if tag=3511 then (quote s 2096893 4 0 2 0 [(1951,38),(131071,23),(1236727,41)]) else 
  if tag=2753 then (quote s 2096893 2 0 2 0 [(1951,18),(131071,11),(1236727,19)]) else none
private def state125 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287,1236727,2473453,67108351]
private def pick125 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3765 then (quote s 3489654271 2 0 2 0 [(13,5),(6007,22),(48767,8),(249727,6),(524287,17),(536866807,5)]) else none
private def state126 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111,524221,524287,1236727]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4037 then (quote s 4194271 2 0 2 0 [(13,13),(6007,9),(131071,10),(524287,16)]) else 
  if tag=2507 then (quote s 16777183 2 0 2 0 [(13,10),(6007,22),(131071,15),(249727,9)]) else 
  if tag=1722 then (quote s 9995647 12 0 2 0 [(13,31),(6007,71),(249727,28),(524287,209),(1236727,6),(4194271,105)]) else 
  if tag=1227 then (quote s 67108351 4 0 2 0 [(13,44),(6007,22),(249727,40),(1236727,8),(3121087,5)]) else 
  if tag=452 then (quote s 514478431 12 2147483646 2 0 [(13,48),(249727,48),(16777183,37),(49209343,15),(67108351,182)]) else 
  if tag=3744 then (quote s 68718952447 2 0 2 0 [(6007,22),(524221,11),(2473453,22)]) else none
private def state127 : State := follow initial [151,751,1951,4831,6007,8191,48767,131071,154591,249727,262111]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3296 then (quote s 524287 4 0 4 0 [(13,61),(6007,61),(48767,21),(131071,18),(154591,93)]) else 
  if tag=1117 then (quote s 624727 4 0 2 0 [(48767,17),(131071,14),(154591,75)]) else 
  if tag=1724 then (quote s 1048573 4 0 2 0 [(48767,19),(131071,16),(154591,83),(524287,5)]) else 
  if tag=2139 then (quote s 1236727 2 0 2 0 [(48767,24),(131071,20),(524287,6)]) else 
  if tag=3228 then (quote s 4194271 2 0 4 0 [(13,42),(6007,25),(131071,24),(154591,21)]) else 
  if tag=575 then (quote s 0 12 0 2 0 [(13,24),(6007,17),(48767,126),(131071,104),(1236727,189)]) else 
  if tag=3064 then (quote s 49209343 4 0 2 0 [(13,48),(6007,24),(249727,44),(1048573,10)]) else 
  if tag=397 then (quote s 436206367 2 2147483646 2 0 [(249727,7),(1048573,5),(33554167,12)]) else none
private def state128 : State := follow initial [151,751,1951,4831,6007,8191]
private def pick128 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2626 then (quote s 131071 2 524286 2 8 [(127,5),(1951,9),(4831,13),(6007,7),(8191,12)]) else 
  if tag=1845 then (quote s 249727 4 524286 2 0 [(8191,39),(39623,16)]) else 
  if tag=358 then (quote s 154591 4 524286 2 0 [(13,6),(1951,26),(6007,6),(8191,37)]) else 
  if tag=3890 then (quote s 144167 4 524286 2 14 [(13,6),(127,12),(1951,22),(4831,33),(6007,5),(8191,31)]) else 
  if tag=3369 then (quote s 262111 4 524286 16 0 [(1951,36),(8191,134),(39623,222)]) else 
  if tag=3783 then (quote s 262111 4 524286 2 0 [(8191,14),(39623,23),(154591,12)]) else 
  if tag=1266 then (quote s 249727 12 524286 2 0 [(13,24),(1951,12),(6007,24),(8191,171),(48767,9),(131071,7)]) else 
  if tag=2125 then (quote s 249727 4 524286 16 0 [(13,54),(6007,54),(8191,382),(154591,81)]) else 
  if tag=3142 then (quote s 0 4 524286 2 0 [(1951,24),(4831,36),(8191,34)]) else 
  if tag=3725 then (quote s 524287 2 0 2 0 [(8191,10),(39623,16),(154591,8)]) else 
  if tag=2876 then (quote s 262111 2 524286 4 0 [(13,11),(6007,11),(8191,18)]) else 
  if tag=146 then (quote s 262111 2 524286 2 0 [(13,5),(6007,5),(8191,8),(154591,7)]) else 
  if tag=1260 then (quote s 0 12 524286 2 0 [(39623,74),(262111,51)]) else 
  if tag=1591 then (quote s 524287 2 0 2 0 [(13,9),(6007,9),(8191,16),(154591,14)]) else 
  if tag=2883 then (quote s 524287 2 0 2 0 [(39623,23),(154591,12)]) else 
  if tag=2749 then (quote s 524221 4 524286 4 0 [(13,22),(6007,22),(154591,33)]) else 
  if tag=1355 then (quote s 0 2 0 2 0 [(13,8),(6007,8),(8191,14),(154591,12),(524287,10)]) else 
  if tag=2519 then (quote s 0 4 0 2 0 [(8191,32),(39623,53),(131071,5),(524287,22)]) else 
  if tag=2311 then (quote s 0 4 0 2 0 [(8191,25),(39623,41),(154591,22),(524287,17)]) else 
  if tag=2939 then (quote s 0 2 0 2 0 [(39623,21),(154591,11),(524287,9)]) else 
  if tag=3589 then (quote s 624727 4 0 2 0 [(8191,44),(48767,9),(131071,7),(154591,38),(524287,30)]) else 
  if tag=2609 then (quote s 0 4 0 2 0 [(13,24),(1951,12),(6007,24),(48767,9),(131071,7),(154591,37),(524287,29)]) else 
  if tag=1172 then (quote s 524287 4 0 2 0 [(39623,59),(154591,31)]) else 
  if tag=2552 then (quote s 0 4 0 2 0 [(1951,8),(39623,50),(154591,26),(524287,21)]) else 
  if tag=267 then (quote s 624727 4 0 2 0 [(1951,16),(48767,12),(131071,10),(154591,50),(524287,39)]) else 
  if tag=3896 then (quote s 1048447 2 0 2 0 [(48767,5),(131071,5),(154591,22),(524287,18)]) else 
  if tag=2739 then (quote s 633967 4 0 2 0 [(154591,51),(524287,40)]) else 
  if tag=3308 then (quote s 0 12 0 2 0 [(154591,140),(524287,110),(633967,91)]) else 
  if tag=3340 then (quote s 0 2 0 2 0 [(13,9),(6007,9),(154591,14),(524287,11)]) else 
  if tag=80 then (quote s 1048573 4 0 2 0 [(1951,20),(48767,15),(131071,12),(154591,65)]) else 
  if tag=1000 then (quote s 0 12 0 2 0 [(48767,36),(131071,30),(154591,159),(524287,125),(1048447,63)]) else 
  if tag=3898 then (quote s 1236727 2 0 2 0 [(1951,14),(48767,10),(131071,9)]) else 
  if tag=3445 then (quote s 0 4 0 2 0 [(6007,7),(131071,72),(524287,20)]) else 
  if tag=1888 then (quote s 0 12 0 2 0 [(1951,116),(48767,84),(131071,69),(1236727,125)]) else none
private def state129 : State := follow initial [151,751,1951,4831,6007,9661,15607,524287]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=971 then (quote s 49209343 4 0 2 21 [(13,28),(127,34),(6007,27),(9661,11),(15607,7),(524287,6)]) else 
  if tag=2598 then (quote s 3000039967 4 0 2 18 [(127,33),(6007,23),(15607,5),(524287,31)]) else 
  if tag=1254 then (quote s 1744827031 2 2147483646 16 0 [(13,58),(127,47),(6007,60),(15607,34)]) else 
  if tag=661 then (quote s 49938431 2 0 16 44 [(13,177),(127,91),(9661,68),(15607,58),(524287,39)]) else 
  if tag=3533 then (quote s 805304831 4 2147483646 2 7 [(127,9),(524287,7),(25970047,45)]) else 
  if tag=604 then (quote s 590512127 2 2147483646 2 11 [(127,7),(6007,5),(524287,8)]) else 
  if tag=4000 then (quote s 0 4 2147483646 2 7 [(127,13),(6007,13),(15607,8)]) else 
  if tag=2408 then (quote s 4261412863 2 0 2 0 [(127,10),(6007,21),(524287,15)]) else none
private def state130 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071,786271,1048447]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3530 then (quote s 4194271 12 0 2 0 [(13,63),(127,55),(751,163),(1951,72),(4831,52),(131071,45),(1048447,5)]) else 
  if tag=1417 then (quote s 13631383 12 0 2 0 [(13,49),(127,140),(1951,31),(4831,116),(131071,112),(2096893,5)]) else 
  if tag=2956 then (quote s 8038783 2 0 2 0 [(13,13),(127,10),(4831,9),(131071,15)]) else 
  if tag=376 then (quote s 6152191 2 0 2 0 [(13,19),(127,8),(4831,15),(131071,12)]) else 
  if tag=4010 then (quote s 8038783 2 0 2 0 [(127,8),(751,13),(1951,13),(4831,8),(4194271,9)]) else 
  if tag=717 then (quote s 19633183 2 0 2 0 [(13,10),(1048447,5),(3995647,5),(4194271,29)]) else 
  if tag=3471 then (quote s 13631383 4 0 2 0 [(13,12),(127,31),(4831,25),(131071,23),(1048447,5),(3995647,5),(6152191,35)]) else 
  if tag=2641 then (quote s 8038783 4 0 2 0 [(13,11),(127,27),(1951,7),(4831,27),(1048447,5),(4194271,32),(6152191,33)]) else 
  if tag=3557 then (quote s 33554167 12 2147483646 2 0 [(13,86),(4831,28),(786271,5),(1048447,23),(4194271,9),(6152191,239)]) else 
  if tag=2159 then (quote s 33554167 4 0 2 0 [(1951,15),(6152191,78)]) else 
  if tag=1416 then (quote s 49217527 2 0 2 0 [(13,23),(4831,9),(1048447,8),(6152191,11)]) else 
  if tag=2644 then (quote s 0 12 2147483646 256 0 [(127,686),(1951,17133),(786271,1814),(33554167,2721),(49217527,27818)]) else none
private def state131 : State := follow initial [151,751,1951,4831,6143,8191,24571,131071]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3375 then (quote s 1048447 2 0 2 0 [(13,8),(127,8),(751,9),(1951,15),(131071,9)]) else 
  if tag=3330 then (quote s 4194271 2 0 4 0 [(13,15),(127,24),(751,39),(1951,17),(4831,13),(24571,18),(131071,10),(524287,16)]) else 
  if tag=819 then (quote s 2479801 2 0 16 0 [(127,33),(751,84),(1951,207),(131071,123)]) else 
  if tag=3914 then (quote s 0 2 0 2 0 [(127,5),(751,9),(1951,22),(24571,5),(131071,13)]) else 
  if tag=3707 then (quote s 2479801 2 0 2 0 [(127,5),(751,9),(1951,22),(24571,5),(131071,13)]) else 
  if tag=3412 then (quote s 3995647 4 0 2 0 [(131071,84),(524287,23)]) else 
  if tag=3519 then (quote s 4194271 4 0 2 0 [(13,22),(127,33),(4831,18),(24571,27),(131071,15),(524287,23)]) else 
  if tag=575 then (quote s 6152191 2 0 2 0 [(13,11),(127,15),(4831,9),(24571,14),(131071,7),(524287,11)]) else 
  if tag=2331 then (quote s 2479801 12 0 16 0 [(13,214),(127,372),(751,560),(1951,1378),(4831,178),(24571,217),(131071,820)]) else 
  if tag=1974 then (quote s 6152191 4 0 16 0 [(13,131),(127,275),(751,123),(1951,187),(4831,164),(8191,43),(24571,168),(524287,165),(4194271,83)]) else 
  if tag=2034 then (quote s 7928863 2 0 2 0 [(127,12),(4831,10),(131071,8),(6152191,14)]) else 
  if tag=3325 then (quote s 8038783 2 0 2 0 [(127,8),(4831,8),(524287,19),(4194271,10)]) else 
  if tag=3807 then (quote s 6241033 2 0 4 0 [(13,27),(127,14),(751,9),(4831,32),(8191,9),(524287,33),(4194271,17)]) else 
  if tag=3599 then (quote s 6241033 2 0 2 0 [(13,14),(127,6),(4831,11),(131071,9),(524287,14),(6152191,8)]) else 
  if tag=2874 then (quote s 6241033 4 0 4 0 [(13,43),(127,61),(1951,47),(4831,54),(8191,10),(524287,55),(4194271,28),(6152191,28)]) else 
  if tag=2492 then (quote s 8038783 4 0 2 0 [(13,10),(4831,5),(524287,64),(4194271,32)]) else 
  if tag=865 then (quote s 16777183 2 0 2 0 [(13,5),(127,11),(4831,11),(8191,5),(4194271,14),(6152191,14)]) else 
  if tag=1397 then (quote s 8038783 2 0 2 0 [(751,7),(8191,7),(524287,24),(4194271,12)]) else 
  if tag=2413 then (quote s 0 12 0 2 0 [(13,128),(4831,70),(131071,72),(524287,111),(3995647,8),(6152191,57),(6241033,5)]) else 
  if tag=3593 then (quote s 0 4 0 2 0 [(13,33),(4831,32),(524287,36),(4194271,18),(6152191,19)]) else 
  if tag=2544 then (quote s 33554167 2 0 2 0 [(13,10),(3995647,5),(6152191,31)]) else 
  if tag=2804 then (quote s 16777183 2 0 2 0 [(4194271,23),(6152191,23)]) else 
  if tag=3798 then (quote s 0 4 0 2 0 [(13,17),(127,30),(4831,25),(8191,10),(3995647,6),(4194271,34),(6152191,35)]) else 
  if tag=339 then (quote s 49217527 2 0 2 0 [(13,24),(4831,8),(3995647,9),(6152191,11),(6241033,6)]) else 
  if tag=1954 then (quote s 0 4 0 4 0 [(13,59),(4831,18),(3995647,21),(6152191,168),(6241033,14)]) else 
  if tag=2220 then (quote s 162266857 2 2147483646 16 0 [(13,86),(3995647,86),(6152191,225),(33554167,44)]) else none
private def state132 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,262111]
private def state133 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,109051903]
private def pick133 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1091 then (quote s 4261412863 2 0 4 0 [(1951,35),(1048447,44),(6152191,25)]) else 
  if tag=2694 then (quote s 4261412863 4 0 2 0 [(24571,5),(1048447,76),(6152191,44),(4091543551,8)]) else 
  if tag=298 then (quote s 8588877823 4 0 2 0 [(1951,59),(24571,5),(1048447,5),(6152191,43)]) else 
  if tag=1281 then (quote s 137422045183 4 0 2 0 [(127,14),(1951,31),(24571,59),(1048447,14)]) else 
  if tag=3669 then (quote s 137422045183 4 0 2 0 [(127,22),(1951,34),(24571,64),(1048447,10),(1048573,17)]) else 
  if tag=3049 then (quote s 32732348413 2 0 2 0 [(127,5),(24571,19),(1048447,19),(1048573,5)]) else 
  if tag=4083 then (quote s 206116487167 2 0 2 0 [(127,20),(1048447,9),(1048573,15),(6152191,9)]) else 
  if tag=1089 then (quote s 0 12 0 2 0 [(154591,11),(1048447,306),(1048573,22),(6152191,46),(109051903,12)]) else 
  if tag=1583 then (quote s 206116487167 2 0 2 0 [(127,12),(1951,24),(1048573,12),(137422045183,6)]) else 
  if tag=520 then (quote s 272729643007 2 0 2 0 [(154591,7),(1048573,7),(6152191,18),(109051903,5),(137422045183,15)]) else 
  if tag=3023 then (quote s 0 4 0 2 0 [(127,29),(1951,62),(154591,7),(1048573,31),(109051903,5),(137422045183,15)]) else 
  if tag=3146 then (quote s 0 4 0 2 0 [(24571,6),(154591,37),(1048573,43),(109051903,30)]) else 
  if tag=2603 then (quote s 1296799589143 4 0 2 0 [(24571,7),(154591,7),(1048447,35),(1048573,44),(109051903,32)]) else 
  if tag=2839 then (quote s 806379978751 4 0 2 0 [(127,9),(109051903,26),(32732348413,9),(137422045183,84)]) else 
  if tag=1249 then (quote s 1099376361463 2 0 4 0 [(127,10),(154591,38),(1048573,41),(109051903,29),(32732348413,10)]) else 
  if tag=2578 then (quote s 0 12 0 2 0 [(24571,11),(154591,11),(6152191,198),(109051903,51),(137422045183,166)]) else 
  if tag=782 then (quote s 1296799589143 4 0 2 0 [(127,20),(1048573,25),(109051903,61),(32732348413,20)]) else 
  if tag=3071 then (quote s 1296799589143 2 0 2 0 [(127,8),(1048573,10),(109051903,24),(32732348413,8),(1099376361463,10)]) else 
  if tag=3031 then (quote s 3573412757503 4 0 2 0 [(127,30),(6152191,7),(32732348413,30),(1099376361463,38),(1296799589143,32)]) else 
  if tag=796 then (quote s 8314016496901 12 0 2 0 [(127,7),(6152191,34),(206116487167,16),(1099376361463,196),(1296799589143,166)]) else none
private def state134 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191,196870111,255721471]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3150 then (quote s 8167351711 4 0 2 0 [(13,23),(24571,6),(154591,7),(1048447,96),(196870111,13)]) else 
  if tag=3378 then (quote s 65853292543 4 0 2 0 [(13,5),(24571,31),(1048447,31),(196870111,62),(4261412863,5)]) else 
  if tag=2256 then (quote s 65853292543 4 0 2 0 [(13,8),(24571,34),(1048447,34),(1048573,8),(196870111,68)]) else 
  if tag=180 then (quote s 1099376361463 4 0 2 0 [(154591,44),(1048573,55),(196870111,30)]) else none
private def state135 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6152191]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1869 then (quote s 4091543551 12 0 2 0 [(127,237),(1951,93),(24571,8),(6152191,68)]) else 
  if tag=33 then (quote s 603214081 4 2147483646 2 0 [(13,20),(127,26),(1951,10),(1048447,6),(1048573,18)]) else 
  if tag=1161 then (quote s 865599487 2 2147483646 4 0 [(127,13),(1048573,22)]) else none
private def state136 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447,1048573,6241033]
private def pick136 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3725 then (quote s 603214081 2 2147483646 2 0 [(751,14),(154591,10),(1048573,6)]) else 
  if tag=3825 then (quote s 436206367 4 2147483646 2 0 [(751,24),(154591,15),(1048573,10),(255721471,41)]) else 
  if tag=826 then (quote s 0 2 2147483646 2 0 [(751,10),(1048573,7)]) else none
private def state137 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591,524287,1048447]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1848 then (quote s 2479801 12 0 2 0 [(13,16),(127,56),(751,87),(1951,214),(24571,36),(154591,15),(524287,34)]) else 
  if tag=2328 then (quote s 6152191 2 0 2 0 [(13,5),(127,16),(751,8),(1951,12),(24571,12),(154591,5),(524287,10)]) else 
  if tag=882 then (quote s 16777183 2 0 2 0 [(13,6),(1951,5),(6152191,21)]) else 
  if tag=1374 then (quote s 6241033 2 0 2 0 [(13,6),(127,13),(1951,13),(154591,6),(524287,14),(6152191,7)]) else 
  if tag=311 then (quote s 6241033 4 0 2 0 [(13,27),(154591,22),(524287,54),(3995647,5),(6152191,28)]) else 
  if tag=1252 then (quote s 514478431 2 2147483646 2 0 [(13,9),(127,6),(751,8),(16777183,7)]) else 
  if tag=3390 then (quote s 0 4 0 2 0 [(13,24),(127,6),(1951,15),(24571,6),(1048447,8),(1236727,6),(6152191,69)]) else 
  if tag=3361 then (quote s 16777183 4 0 2 0 [(13,27),(3995647,10),(6152191,77),(6241033,7)]) else 
  if tag=2290 then (quote s 628257313 4 2147483646 4 0 [(13,39),(751,49),(1048447,11),(16777183,39)]) else none
private def state138 : State := follow initial [151,751,1951,4831,6143,8191,24571,154591]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1848 then (quote s 1048447 2 0 2 0 [(13,5),(127,5),(751,5),(1951,10),(154591,30)]) else 
  if tag=11750 then (quote s 1236727 2 0 2 0 [(13,10),(127,10),(751,13),(1951,20),(24571,5)]) else 
  if tag=12343 then (quote s 0 4 0 16 0 [(127,39),(751,74),(1951,183),(24571,39),(154591,589)]) else 
  if tag=1757 then (quote s 1236727 2 0 2 0 [(13,7),(127,7),(751,7),(1951,12),(1048447,16)]) else 
  if tag=13203 then (quote s 3995647 2 0 2 0 [(127,7),(751,21),(1951,9),(524287,8)]) else 
  if tag=9534 then (quote s 3995647 2 0 2 0 [(127,10),(751,17),(1951,7),(24571,8),(524287,7)]) else 
  if tag=9315 then (quote s 2479801 4 0 2 0 [(13,6),(127,18),(751,29),(1951,72),(24571,13),(154591,6)]) else 
  if tag=6293 then (quote s 2479801 4 0 2 0 [(127,16),(751,26),(1951,64),(24571,12),(524287,11)]) else 
  if tag=13703 then (quote s 2473453 2 0 2 0 [(13,9),(127,9),(751,13),(1951,19)]) else 
  if tag=6070 then (quote s 2096893 4 0 2 0 [(13,14),(127,17),(751,23),(1951,33),(24571,7),(1236727,35)]) else 
  if tag=11477 then (quote s 2479801 4 0 2 0 [(127,10),(751,31),(1951,76)]) else 
  if tag=576 then (quote s 3995647 2 0 2 0 [(127,12),(751,19),(1951,8),(24571,9),(524287,8)]) else 
  if tag=8271 then (quote s 0 2 0 2 0 [(13,6),(751,30),(154591,6),(524287,12)]) else 
  if tag=1243 then (quote s 2479801 2 0 2 0 [(127,5),(751,12),(1951,29)]) else 
  if tag=5224 then (quote s 2479801 2 0 2 0 [(127,5),(751,9),(1951,21),(24571,5)]) else 
  if tag=5749 then (quote s 3995647 2 0 16 0 [(127,69),(751,214),(1951,97)]) else 
  if tag=13065 then (quote s 7928863 2 0 2 0 [(13,9),(127,7),(1951,5),(8191,7),(6152191,21)]) else 
  if tag=11315 then (quote s 0 4 0 2 0 [(127,28),(751,53),(8191,6),(24571,28),(524287,21)]) else 
  if tag=2053 then (quote s 2479801 2 0 2 0 [(127,6),(751,11),(1951,27),(24571,6)]) else 
  if tag=12970 then (quote s 0 4 0 2 0 [(13,6),(751,99)]) else 
  if tag=11584 then (quote s 0 12 2147483646 2 0 [(13,147),(127,30),(786271,9),(1236727,36),(2096893,10),(3995647,48),(49217527,128)]) else none
private def state139 : State := follow initial [151,751,1951,4831,6143,8191,24571,190753]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1452 then (quote s 1048573 2 0 2 0 [(1951,16),(1048447,20)]) else 
  if tag=2089 then (quote s 0 2 0 2 0 [(1951,26),(1048447,14),(8038783,8)]) else none
private def state140 : State := follow initial [151,751,1951,4831,6143,9661,15607]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=153 then (quote s 1004743 12 0 2 0 [(13,23),(127,35),(751,36),(6143,147),(9661,5),(15607,10),(524287,147)]) else 
  if tag=6199 then (quote s 3120643 2 0 2 0 [(751,18),(6143,7),(524287,7),(1004743,13)]) else 
  if tag=5552 then (quote s 0 4 0 2 0 [(127,8),(6143,61),(405781,5),(6152191,32)]) else none
private def state141 : State := follow initial [151,751,1951,4831,6143]
private def pick141 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=533 then (quote s 131071 2 524286 2 0 [(127,5),(751,5),(1951,8),(4831,12),(8191,11)]) else 
  if tag=1648 then (quote s 131071 2 524286 2 0 [(127,7),(751,7),(1951,12),(24571,6)]) else 
  if tag=1519 then (quote s 0 2 524286 2 0 [(127,6),(751,6),(1951,10),(4831,15),(8191,15)]) else 
  if tag=1026 then (quote s 190753 4 524286 2 0 [(13,5),(1951,36),(9661,5),(24571,18)]) else 
  if tag=1703 then (quote s 524287 4 0 2 0 [(13,6),(127,6),(751,7),(8191,43),(24571,57)]) else 
  if tag=1543 then (quote s 0 4 0 2 0 [(13,6),(127,6),(751,6),(1951,10),(8191,36),(24571,48),(524287,24)]) else 
  if tag=1690 then (quote s 249727 2 524286 2 0 [(24571,11)]) else 
  if tag=1462 then (quote s 786271 12 0 2 0 [(13,23),(127,27),(751,37),(4831,8),(8191,202),(24571,12),(524287,135)]) else 
  if tag=2006 then (quote s 2479801 2 0 16 0 [(13,57),(127,85),(751,161),(4831,57),(24571,85)]) else 
  if tag=3250 then (quote s 2479801 4 0 2 0 [(13,15),(127,25),(751,45),(4831,18),(24571,22),(524287,18)]) else 
  if tag=736 then (quote s 786271 12 0 4 0 [(13,69),(127,90),(751,116),(1951,171),(4831,26),(24571,30),(524287,433)]) else 
  if tag=966 then (quote s 1048447 2 0 2 0 [(13,7),(127,7),(751,8),(524287,32)]) else 
  if tag=1480 then (quote s 0 2 0 16 0 [(13,48),(127,48),(751,54),(1951,93),(524287,236)]) else 
  if tag=2558 then (quote s 2479801 2 0 2 0 [(127,5),(751,11),(1951,26),(524287,5)]) else 
  if tag=3324 then (quote s 1048573 2 0 2 0 [(13,9),(127,9),(751,12),(1048447,22)]) else 
  if tag=416 then (quote s 3995647 4 0 2 0 [(13,17),(127,18),(751,55),(1951,25),(4831,22)]) else 
  if tag=2517 then (quote s 8038783 2 0 2 0 [(13,6),(127,15),(4831,15),(6152191,18)]) else none
private def state142 : State := follow initial [151,751,1951,4831,8191,9661]
private def pick142 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=20491 then (quote s 131071 2 524286 2 5 [(127,6),(751,5),(8191,12),(15607,5)]) else 
  if tag=26111 then (quote s 115931 12 131070 2 39 [(13,12),(127,27),(751,26),(1951,47),(9661,6),(16381,8)]) else 
  if tag=14360 then (quote s 131071 2 524286 2 0 [(13,5),(8191,19),(15607,8)]) else 
  if tag=30371 then (quote s 0 2 524286 2 8 [(13,5),(127,7),(751,7),(8191,16),(15607,6)]) else 
  if tag=28128 then (quote s 499423 12 524286 16 0 [(751,47),(8191,435),(39623,719),(131071,68)]) else 
  if tag=29032 then (quote s 262111 4 524286 2 0 [(13,12),(8191,16),(9661,6),(15607,28)]) else 
  if tag=4021 then (quote s 0 4 524286 2 0 [(15607,18),(39623,21),(262111,14)]) else 
  if tag=29913 then (quote s 0 2 524286 16 0 [(13,38),(127,58),(751,58),(8191,147),(15607,57)]) else 
  if tag=16163 then (quote s 499423 4 524286 2 0 [(13,7),(9661,7),(262111,22)]) else 
  if tag=3935 then (quote s 0 12 524286 2 0 [(13,24),(751,8),(9661,24),(48767,13),(131071,11),(262111,75)]) else 
  if tag=6033 then (quote s 0 2 0 16 0 [(8191,115),(39623,190),(524287,77)]) else 
  if tag=30198 then (quote s 0 4 0 4 0 [(751,11),(39623,158),(131071,15),(524287,64)]) else 
  if tag=12609 then (quote s 0 4 0 2 0 [(751,5),(39623,78),(131071,8),(524287,32)]) else 
  if tag=30806 then (quote s 1048573 4 0 2 0 [(751,13),(131071,19),(524287,6),(633967,67)]) else 
  if tag=12902 then (quote s 0 12 0 2 0 [(751,299),(499423,26),(4194271,59)]) else none
private def state143 : State := follow initial [151,751,1951]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2469 then (quote s 9011 2 0 2 6 [(13,6),(151,6),(1951,13),(8191,21)]) else 
  if tag=2981 then (quote s 9661 2 131070 2 6 [(127,6),(1951,28)]) else 
  if tag=1093 then (quote s 48767 2 131070 2 6 [(1951,6),(6007,5),(9661,5)]) else 
  if tag=2602 then (quote s 131071 4 524286 2 0 [(13,16),(151,11),(6007,6),(6143,7),(8191,40),(15607,18)]) else 
  if tag=162 then (quote s 131071 2 524286 2 0 [(13,6),(151,6),(1951,13)]) else 
  if tag=1674 then (quote s 131071 2 524286 2 0 [(4831,14),(8191,13),(15607,5)]) else 
  if tag=4085 then (quote s 231871 2 524286 2 0 [(13,6),(15607,11)]) else 
  if tag=1075 then (quote s 0 4 131070 2 26 [(13,5),(127,26),(751,5),(4831,14),(15607,5)]) else 
  if tag=1783 then (quote s 0 2 524286 2 0 [(13,5),(3623,20),(15607,7)]) else 
  if tag=1610 then (quote s 262111 2 524286 16 0 [(13,54),(6007,35),(6143,41),(8191,62),(15607,105)]) else 
  if tag=3111 then (quote s 0 4 524286 2 0 [(13,20),(151,16),(1951,38),(6007,8),(6143,9)]) else 
  if tag=3496 then (quote s 0 12 524286 16 0 [(13,141),(4831,895),(8191,844),(9011,256),(15607,405),(131071,33)]) else 
  if tag=1259 then (quote s 0 2 524286 2 0 [(1951,12),(4831,17),(9011,5)]) else 
  if tag=1765 then (quote s 0 2 524286 2 0 [(13,5),(151,5),(1951,10),(8191,15),(24571,5)]) else 
  if tag=665 then (quote s 231871 4 524286 16 0 [(13,97),(3623,55),(15607,207)]) else 
  if tag=3254 then (quote s 463741 2 524286 2 0 [(15607,12)]) else 
  if tag=1775 then (quote s 262111 4 524286 2 0 [(6143,12),(8191,18),(15607,25),(251263,6)]) else 
  if tag=2224 then (quote s 499423 4 524286 2 0 [(13,11),(6007,11),(6143,13),(262111,22)]) else 
  if tag=3653 then (quote s 0 12 524286 2 0 [(127,7),(6143,41),(131071,10),(262111,68),(405781,46)]) else 
  if tag=3435 then (quote s 0 12 524286 2 0 [(13,38),(127,8),(151,6),(6007,36),(6143,44),(131071,11),(262111,73)]) else 
  if tag=3996 then (quote s 0 2 0 2 0 [(6143,17),(251263,9),(524287,17)]) else none
private def state144 : State := follow initial [151,751,2927,3301,4831,8191,26407]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1352 then (quote s 131071 12 524286 2 0 [(4831,109),(8191,103)]) else 
  if tag=1557 then (quote s 154591 12 524286 2 0 [(751,5),(8191,169),(131071,7)]) else 
  if tag=1578 then (quote s 0 4 0 2 0 [(751,5),(8191,42),(131071,7),(154591,36),(524287,28)]) else 
  if tag=1230 then (quote s 0 2 0 2 0 [(8191,16),(154591,13),(524287,11)]) else 
  if tag=547 then (quote s 524287 4 0 2 0 [(751,10),(26407,5),(131071,14),(154591,74)]) else 
  if tag=1229 then (quote s 1048573 4 0 2 0 [(751,11),(26407,6),(131071,16),(154591,83),(524287,5)]) else 
  if tag=758 then (quote s 1236727 4 0 2 0 [(751,32),(26407,16),(131071,47),(524287,13)]) else 
  if tag=3112 then (quote s 1048573 2 0 2 0 [(751,5),(131071,7),(154591,35)]) else 
  if tag=2647 then (quote s 0 12 0 2 0 [(751,37),(131071,54),(154591,293)]) else 
  if tag=1172 then (quote s 2473453 2 0 2 0 [(751,14),(26407,7),(131071,21)]) else 
  if tag=3294 then (quote s 0 12 0 2 0 [(751,133),(26407,65),(131071,194)]) else 
  if tag=650 then (quote s 0 12 2147483646 2 0 [(751,41),(46831,80),(13520383,209),(67108351,43)]) else none
private def state145 : State := follow initial [151,751,2927,3301]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=968 then (quote s 0 12 131070 2 0 [(2927,50),(3301,89),(8191,143)]) else 
  if tag=568 then (quote s 13520383 4 0 2 0 [(151,8),(6007,17),(16381,36),(46831,5),(524287,48)]) else 
  if tag=3462 then (quote s 0 2 0 4 0 [(131071,9),(154591,49),(524287,38)]) else 
  if tag=341 then (quote s 16777183 4 0 2 0 [(151,13),(6007,25),(16381,54),(46831,6),(13520383,12)]) else 
  if tag=2 then (quote s 33548287 4 0 2 0 [(151,24),(6007,43),(16381,20),(46831,9),(13520383,20)]) else none
private def state146 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,154591]
private def pick146 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1401 then (quote s 7995391 4 0 2 0 [(61,26),(6007,22),(26407,49),(131071,10)]) else 
  if tag=2818 then (quote s 4194271 2 0 2 0 [(61,30),(6007,6),(26407,12)]) else 
  if tag=3525 then (quote s 2473453 12 0 2 0 [(61,143),(6007,25),(24571,6),(26407,57),(131071,171)]) else 
  if tag=839 then (quote s 13520383 4 0 2 0 [(61,40),(6007,30),(24571,9),(26407,14),(131071,21)]) else 
  if tag=946 then (quote s 7995391 2 0 2 0 [(61,11),(6007,9),(26407,21)]) else 
  if tag=1346 then (quote s 7995391 2 0 2 0 [(61,11),(6007,9),(26407,20),(4194271,8)]) else 
  if tag=1608 then (quote s 31981567 12 0 2 0 [(61,67),(6007,104),(24571,26),(26407,45),(4194271,152)]) else 
  if tag=3278 then (quote s 49209343 2 0 2 0 [(61,5),(131071,23),(13520383,15)]) else 
  if tag=1805 then (quote s 13520383 4 0 2 0 [(6007,16),(4194271,24),(7995391,73)]) else 
  if tag=326 then (quote s 15990781 2 0 2 0 [(6007,21),(131071,15),(7995391,6),(13520383,10)]) else 
  if tag=1304 then (quote s 49209343 4 0 2 0 [(131071,61),(13520383,41),(47962591,5)]) else 
  if tag=2046 then (quote s 67108351 2 0 2 0 [(61,8),(24571,5),(131071,8),(13520383,23)]) else 
  if tag=1761 then (quote s 0 4 2147483646 2 0 [(8191,10),(154591,10),(786271,20),(33554167,30)]) else 
  if tag=2120 then (quote s 0 2 2147483646 16 0 [(786271,66),(67108351,198)]) else none
private def state147 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111,524221,524287,4194271]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=257 then (quote s 16777183 4 0 2 0 [(61,36),(4831,12),(6007,27),(24571,8),(26407,13),(4194271,39)]) else 
  if tag=2453 then (quote s 33554167 4 0 2 0 [(61,20),(4831,22),(6007,48),(24571,24),(13520383,22)]) else 
  if tag=2018 then (quote s 33554167 2 0 2 0 [(61,13),(4831,9),(6007,21),(24571,7),(26407,10)]) else 
  if tag=3178 then (quote s 49209343 2 0 2 0 [(4831,17),(6007,15),(24571,6),(13520383,17)]) else 
  if tag=3966 then (quote s 49209343 2 0 2 0 [(4831,16),(6007,15),(24571,6),(13520383,17)]) else 
  if tag=900 then (quote s 49209343 2 0 2 0 [(61,14),(4831,13),(6007,12),(24571,5),(26407,14)]) else 
  if tag=1495 then (quote s 0 2 0 2 0 [(6007,7),(24571,11),(524221,5),(4194271,11),(13520383,7)]) else 
  if tag=3180 then (quote s 1023410041 4 2147483646 2 0 [(4831,7),(6007,7),(26407,7),(524287,7),(33554167,48)]) else 
  if tag=2667 then (quote s 1073733343 2 2147483646 4 0 [(4831,9),(26407,9)]) else none
private def state148 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,131071,262111]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13801 then (quote s 786271 12 0 2 0 [(61,69),(4831,35),(6007,9),(26407,21),(131071,62),(524287,265)]) else 
  if tag=4594 then (quote s 4194271 2 0 2 0 [(6007,7),(26407,23),(131071,5),(499711,8)]) else 
  if tag=12225 then (quote s 4194271 4 0 2 0 [(4831,6),(6007,14),(26407,51),(131071,10),(499711,17),(524287,42)]) else 
  if tag=7085 then (quote s 9430111 2 0 2 0 [(61,11),(6007,9),(26407,20),(524287,16)]) else 
  if tag=14251 then (quote s 0 12 0 2 0 [(61,138),(4831,69),(6007,18),(26407,42),(131071,124)]) else 
  if tag=11098 then (quote s 2357527 4 0 2 0 [(61,39),(4831,15),(6007,7),(26407,16),(131071,46),(524287,13)]) else 
  if tag=754 then (quote s 49209343 4 0 2 0 [(61,26),(4831,22),(6007,22),(26407,23),(131071,35)]) else 
  if tag=3160 then (quote s 0 4 0 2 0 [(6007,7),(26407,24),(131071,70),(524287,19)]) else 
  if tag=2104 then (quote s 49209343 4 0 2 0 [(4831,26),(6007,21),(24571,9),(499711,64)]) else 
  if tag=8587 then (quote s 49209343 4 0 2 0 [(4831,29),(6007,24),(24571,10),(499711,71)]) else 
  if tag=12563 then (quote s 13520383 12 0 2 0 [(4831,22),(6007,47),(24571,8),(131071,33),(524287,138),(7995391,216)]) else 
  if tag=3547 then (quote s 13520383 2 0 2 0 [(6007,7),(131071,5),(524287,20),(9430111,17)]) else 
  if tag=12963 then (quote s 7596950401 2 0 2 0 [(4831,13),(26407,13),(131071,18),(786271,7)]) else 
  if tag=528 then (quote s 15990781 2 0 4 0 [(4831,9),(6007,22),(131071,15),(524287,63),(13520383,10)]) else 
  if tag=12235 then (quote s 0 12 0 2 0 [(6007,53),(131071,37),(524287,154),(9430111,129),(13520383,24)]) else 
  if tag=4586 then (quote s 16777183 2 0 2 0 [(4831,7),(6007,16),(131071,11),(13520383,7)]) else 
  if tag=11251 then (quote s 0 12 2147483646 2 0 [(4831,8),(786271,48),(1048573,30),(255850591,224)]) else 
  if tag=13004 then (quote s 0 12 2147483646 2 0 [(4831,78),(6007,159),(24571,25),(131071,109),(13520383,73)]) else 
  if tag=14577 then (quote s 237405001 2 2147483646 2 0 [(33554167,17),(63963007,9)]) else 
  if tag=3693 then (quote s 237405001 2 2147483646 2 0 [(33554167,18),(63963007,10)]) else none
private def state149 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571,26407,154591,262111]
private def pick149 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2283 then (quote s 786271 12 0 2 0 [(61,32),(6007,6),(26407,13),(154591,202),(524287,159)]) else 
  if tag=3802 then (quote s 0 4 0 2 0 [(6007,18),(26407,64),(499711,21)]) else 
  if tag=3948 then (quote s 13520383 4 0 2 0 [(6007,20),(499711,23),(524287,58)]) else 
  if tag=3911 then (quote s 7995391 12 0 2 0 [(61,78),(6007,64),(26407,146),(524287,118)]) else 
  if tag=2224 then (quote s 2473453 2 0 2 0 [(61,24),(6007,5),(26407,10),(524287,8)]) else 
  if tag=1091 then (quote s 0 2 0 2 0 [(61,13),(26407,6),(524287,5),(1236727,28)]) else 
  if tag=3736 then (quote s 2473453 12 0 2 0 [(61,247),(6007,43),(26407,98),(1236727,5)]) else 
  if tag=352 then (quote s 0 12 0 2 0 [(6007,46),(26407,166),(499711,53),(524287,134)]) else 
  if tag=216 then (quote s 7995391 4 0 2 0 [(61,22),(6007,18),(24571,5),(26407,41),(524287,33)]) else 
  if tag=1419 then (quote s 16777183 2 0 2 0 [(6007,16),(499711,19),(13520383,8)]) else 
  if tag=2781 then (quote s 49209343 4 0 2 0 [(499711,70),(13520383,28)]) else 
  if tag=953 then (quote s 15990781 4 0 2 0 [(6007,26),(524287,76),(7995391,8),(13520383,12)]) else 
  if tag=2445 then (quote s 49209343 2 0 2 0 [(7995391,17),(13520383,27)]) else 
  if tag=2048 then (quote s 108163063 4 2147483646 2 0 [(786271,9),(7995391,85)]) else none
private def state150 : State := follow initial [151,751,3301,4831,6007,6143,8191,24571]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3894 then (quote s 499711 4 524286 2 0 [(8191,16),(24571,21)]) else 
  if tag=579 then (quote s 154591 4 524286 2 0 [(8191,46),(24571,16)]) else 
  if tag=1560 then (quote s 524287 2 0 2 0 [(8191,18),(24571,23)]) else 
  if tag=3472 then (quote s 524287 2 0 2 0 [(8191,14),(24571,18),(154591,12)]) else 
  if tag=1796 then (quote s 262111 12 524286 2 0 [(8191,60),(24571,80),(131071,10)]) else 
  if tag=2465 then (quote s 262111 12 524286 2 0 [(8191,49),(24571,65),(154591,42)]) else 
  if tag=1039 then (quote s 0 12 524286 2 0 [(8191,54),(24571,72)]) else 
  if tag=874 then (quote s 524287 4 0 16 0 [(8191,297),(24571,396),(131071,47),(154591,252)]) else 
  if tag=473 then (quote s 524287 4 0 2 0 [(8191,46),(24571,61),(131071,8)]) else 
  if tag=3995 then (quote s 786271 2 0 2 0 [(8191,25),(524287,17)]) else 
  if tag=2543 then (quote s 524287 4 0 256 0 [(8191,4346),(24571,5794),(154591,3684)]) else 
  if tag=3644 then (quote s 786271 2 0 2 0 [(8191,19),(154591,16),(524287,13)]) else 
  if tag=3209 then (quote s 786271 12 0 2 0 [(8191,167),(131071,26),(154591,141),(524287,111)]) else 
  if tag=1067 then (quote s 786271 12 0 2 0 [(8191,222),(26407,12),(131071,35),(524287,148)]) else 
  if tag=3928 then (quote s 786271 12 0 2 0 [(8191,156),(26407,9),(154591,133),(524287,104)]) else 
  if tag=260 then (quote s 0 4 0 2 0 [(61,11),(4831,7),(8191,63),(131071,10),(524287,42)]) else 
  if tag=1943 then (quote s 0 4 0 2 0 [(61,6),(8191,46),(154591,39),(524287,31)]) else 
  if tag=1510 then (quote s 1048447 4 0 2 0 [(131071,12),(154591,62),(524287,49)]) else 
  if tag=2285 then (quote s 0 4 0 2 0 [(24571,50),(154591,32),(524287,25)]) else 
  if tag=1106 then (quote s 1048447 4 0 2 0 [(154591,59),(524287,46)]) else 
  if tag=3035 then (quote s 1048573 4 0 2 0 [(131071,15),(154591,79),(1048447,32)]) else 
  if tag=3305 then (quote s 1048573 2 0 2 0 [(26407,5),(131071,13),(1048447,27)]) else 
  if tag=2738 then (quote s 1048573 4 0 2 0 [(26407,5),(154591,77),(1048447,30)]) else 
  if tag=2529 then (quote s 0 12 0 2 0 [(4831,24),(6007,57),(26407,206),(499711,66),(4194271,83)]) else none
private def state151 : State := follow initial [151,751,3301,4831,6007,6143]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3617 then (quote s 24571 2 0 2 0 [(61,10),(3301,20)]) else 
  if tag=1713 then (quote s 26407 4 131070 2 0 [(61,51),(4831,11),(8191,11)]) else 
  if tag=1654 then (quote s 131071 2 524286 2 0 [(61,7),(4831,14),(8191,14)]) else 
  if tag=3414 then (quote s 0 4 524286 2 0 [(61,23),(4831,46),(6143,8)]) else 
  if tag=3033 then (quote s 499711 2 524286 2 0 [(24571,10)]) else 
  if tag=2414 then (quote s 524287 2 0 2 0 [(6143,16),(8191,23)]) else 
  if tag=1596 then (quote s 0 12 524286 2 0 [(61,59),(4831,118),(6143,19),(8191,111),(131071,5)]) else 
  if tag=890 then (quote s 524287 2 0 2 0 [(6143,9),(8191,14),(154591,12)]) else 
  if tag=1705 then (quote s 0 4 524286 16 0 [(6143,93),(154591,118),(262111,157)]) else 
  if tag=1151 then (quote s 0 4 0 2 0 [(6143,25),(8191,37),(131071,6),(154591,32),(524287,25)]) else 
  if tag=3483 then (quote s 524287 4 0 2 0 [(6143,41),(131071,10),(154591,52)]) else 
  if tag=2917 then (quote s 1048573 4 0 2 0 [(6143,46),(131071,11),(154591,58)]) else 
  if tag=820 then (quote s 0 12 0 2 0 [(6143,172),(26407,14),(131071,41),(154591,218)]) else 
  if tag=1947 then (quote s 1572607 2 0 2 0 [(26407,5),(131071,14),(1236727,24)]) else 
  if tag=3696 then (quote s 2473453 2 0 2 0 [(6143,8),(26407,10),(131071,29)]) else 
  if tag=3040 then (quote s 0 12 0 2 0 [(6007,12),(26407,41),(131071,123),(524287,33),(1236727,222)]) else 
  if tag=776 then (quote s 0 4 0 2 0 [(6007,21),(26407,74),(131071,14)]) else 
  if tag=3891 then (quote s 13520383 4 0 2 0 [(6007,21),(6143,62),(4194271,31)]) else 
  if tag=2372 then (quote s 25161727 2 0 2 0 [(6007,17),(6143,7),(4194271,24),(13520383,8)]) else none
private def state152 : State := follow initial [151,751,3301,4831]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=29672 then (quote s 8191 2 0 2 7 [(751,7),(3301,8),(4831,22)]) else 
  if tag=19646 then (quote s 8191 4 131070 16 0 [(61,89),(3301,180),(4831,490)]) else 
  if tag=13023 then (quote s 9661 2 0 2 0 [(61,6),(3301,12),(8191,19)]) else 
  if tag=27231 then (quote s 16381 4 131070 2 0 [(61,19),(3301,38),(6143,40)]) else 
  if tag=25609 then (quote s 0 2 0 4 0 [(61,15),(3301,31),(6143,33)]) else 
  if tag=10586 then (quote s 9661 4 131070 2 0 [(61,14),(3301,28),(8191,44)]) else 
  if tag=26294 then (quote s 0 4 131070 2 0 [(61,15),(3301,31),(8191,49)]) else 
  if tag=28968 then (quote s 16381 2 131070 2 0 [(61,11),(3301,21)]) else 
  if tag=29631 then (quote s 24571 2 131070 2 0 [(61,12),(3301,25)]) else 
  if tag=13976 then (quote s 26407 4 131070 2 9 [(61,52),(6007,7),(9661,6)]) else 
  if tag=15019 then (quote s 0 4 131070 2 7 [(61,42),(6007,6),(8191,9),(9661,6),(26407,24)]) else 
  if tag=3485 then (quote s 0 2 131070 256 0 [(61,2565),(8191,524),(26407,1463)]) else 
  if tag=24049 then (quote s 31231 4 131070 16 0 [(61,99),(751,79),(8191,100),(24571,34),(26407,278)]) else 
  if tag=9628 then (quote s 0 2 131070 16 0 [(61,158),(4831,35),(26407,91)]) else 
  if tag=8948 then (quote s 131071 4 524286 2 0 [(61,30),(9661,7),(24571,19)]) else 
  if tag=29501 then (quote s 131071 4 524286 2 30 [(6007,23),(16381,6),(26407,5),(31231,5)]) else 
  if tag=18392 then (quote s 144167 4 524286 2 24 [(6007,8),(16381,8),(26407,7),(31231,6)]) else 
  if tag=16050 then (quote s 0 2 524286 2 12 [(61,11),(6007,12)]) else 
  if tag=30345 then (quote s 0 12 524286 2 0 [(751,5),(8191,165),(24571,55),(131071,7)]) else none
private def state153 : State := follow initial [151,751]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=792 then (quote s 6143 2 8190 2 6 [(13,6),(61,6),(151,6),(751,5)]) else 
  if tag=1478 then (quote s 6343 4 8190 2 14 [(13,5),(61,7),(127,6),(151,14)]) else 
  if tag=2772 then (quote s 0 4 8190 2 0 [(13,12),(61,15),(127,6),(6143,12)]) else 
  if tag=1080 then (quote s 6343 4 8190 16 0 [(61,72),(127,51),(6143,115)]) else 
  if tag=78 then (quote s 0 2 0 2 7 [(61,5),(127,5),(751,7),(4831,21),(8191,13)]) else 
  if tag=2958 then (quote s 16381 2 131070 2 0 [(61,22),(6091,6),(8191,5)]) else 
  if tag=306 then (quote s 0 2 0 2 0 [(61,6),(3301,11),(6143,12),(8191,17)]) else 
  if tag=2998 then (quote s 8191 2 0 4 0 [(61,12),(127,11),(4831,52),(6143,21)]) else 
  if tag=1944 then (quote s 0 4 0 2 5 [(13,5),(61,15),(127,8),(4831,54),(8191,32)]) else 
  if tag=273 then (quote s 0 4 0 4 0 [(61,28),(127,17),(4831,106),(6143,42),(8191,63)]) else 
  if tag=1509 then (quote s 16381 2 131070 4 0 [(61,23),(3301,46)]) else 
  if tag=385 then (quote s 16381 2 0 2 0 [(61,8),(3301,17),(6143,18)]) else 
  if tag=2711 then (quote s 9661 4 131070 2 0 [(61,21),(127,11),(6143,30),(8191,45)]) else 
  if tag=3465 then (quote s 0 12 131070 2 0 [(61,60),(3301,122),(6143,131)]) else 
  if tag=2904 then (quote s 0 2 524286 2 0 [(13,6),(151,6),(6091,23)]) else none
private def state154 : State := follow initial [151,761]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3498 then (quote s 131071 2 524286 2 0 [(47,8),(61,11),(8191,13)]) else 
  if tag=3909 then (quote s 31231 2 131070 2 0 [(47,5),(61,5),(4831,7)]) else 
  if tag=777 then (quote s 0 4 524286 2 0 [(47,21),(61,29),(761,7),(1663,6),(8191,35)]) else 
  if tag=3871 then (quote s 770047 4 0 2 0 [(761,6),(1663,10),(8191,53),(524287,35)]) else 
  if tag=1179 then (quote s 0 4 0 2 0 [(13,18),(47,33),(761,9),(9661,6),(15607,12),(16381,39),(524287,14)]) else 
  if tag=1897 then (quote s 0 12 0 2 0 [(761,22),(1663,37),(8191,209),(524287,139)]) else 
  if tag=2834 then (quote s 16777183 2 0 2 0 [(761,17),(1663,17),(9661,10)]) else none
private def state155 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,194911]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8875 then (quote s 524287 4 0 2 0 [(47,57),(1663,8),(1951,11),(8191,42),(131071,7)]) else 
  if tag=10940 then (quote s 524287 12 0 2 0 [(1951,56),(8191,213),(131071,34),(194911,9),(312643,60)]) else 
  if tag=2305 then (quote s 524287 2 0 2 0 [(1663,6),(8191,32),(131071,5)]) else 
  if tag=7694 then (quote s 770047 12 0 2 0 [(1663,34),(1951,51),(8191,194),(131071,31),(194911,9),(524287,129)]) else 
  if tag=6524 then (quote s 3405823 2 0 2 0 [(131071,33),(194911,9),(524287,9)]) else 
  if tag=12395 then (quote s 1048447 2 0 256 0 [(1663,999),(1951,1490),(131071,887),(524287,3785)]) else 
  if tag=1043 then (quote s 3995647 4 0 2 0 [(131071,74),(194911,20),(524287,20)]) else 
  if tag=2623 then (quote s 2096893 4 0 2 0 [(1663,46),(131071,41),(194911,11),(366787,16),(524287,11)]) else 
  if tag=7869 then (quote s 0 4 0 2 0 [(1663,46),(131071,41),(194911,11),(366787,16)]) else 
  if tag=10978 then (quote s 1048573 4 0 2 0 [(1663,22),(1951,33),(131071,20),(194911,6),(524287,6),(1048447,41)]) else 
  if tag=5990 then (quote s 3995647 4 0 2 0 [(131071,76),(194911,21),(524287,21)]) else 
  if tag=4329 then (quote s 0 4 0 2 0 [(1663,6),(131071,71),(194911,20),(524287,19)]) else 
  if tag=255 then (quote s 4194271 2 0 2 0 [(194911,10),(366787,15),(524287,10)]) else 
  if tag=10836 then (quote s 2096893 4 0 2 0 [(1663,36),(1951,53),(131071,32),(194911,9)]) else 
  if tag=1007 then (quote s 24948607 2 0 2 0 [(1663,12),(249727,5),(4194271,19)]) else 
  if tag=13935 then (quote s 16777183 2 0 16 0 [(194911,253),(249727,33),(4194271,126)]) else 
  if tag=13388 then (quote s 11737183 2 0 2 0 [(131071,5),(194911,20),(524287,20)]) else 
  if tag=7234 then (quote s 11737183 2 0 2 0 [(1663,6),(194911,17),(524287,17),(4194271,9)]) else 
  if tag=3580 then (quote s 24948607 2 0 2 0 [(47,6),(8191,6),(249727,6),(4194271,23)]) else 
  if tag=12715 then (quote s 0 12 0 2 0 [(1663,41),(194911,134),(524287,133),(4194271,67)]) else 
  if tag=2945 then (quote s 0 2 0 2 0 [(47,8),(8191,8),(249727,9),(4194271,31)]) else 
  if tag=2896 then (quote s 0 12 2147483646 2 0 [(9661,16),(131071,16),(24948607,108),(255721471,147)]) else none
private def state156 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071,249727,262111]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3366 then (quote s 770047 2 0 2 0 [(47,16),(1663,7),(6091,16),(131071,6)]) else 
  if tag=1684 then (quote s 16777183 2 0 2 0 [(47,8),(1663,14),(6091,9),(9661,5),(131071,11),(249727,6)]) else 
  if tag=14908 then (quote s 3405823 4 0 2 0 [(1663,6),(6091,35),(131071,64),(524287,17)]) else 
  if tag=7021 then (quote s 1145107 4 0 2 0 [(1663,49),(6091,24),(131071,44)]) else 
  if tag=181 then (quote s 2290213 2 0 2 0 [(1663,21),(131071,19),(524287,5)]) else 
  if tag=3438 then (quote s 16777183 12 2147483646 2 0 [(47,28),(1663,188),(131071,143),(249727,80)]) else 
  if tag=6804 then (quote s 54493183 4 0 2 0 [(47,22),(6091,31),(9661,17),(131071,36),(249727,21)]) else 
  if tag=4414 then (quote s 12474367 2 0 2 0 [(524287,29),(4194271,15)]) else 
  if tag=13385 then (quote s 2045763583 4 2147483646 2 0 [(47,11),(9661,13),(131071,13),(16777183,11)]) else 
  if tag=644 then (quote s 67108351 4 0 2 0 [(47,28),(6091,40),(9661,21),(249727,26)]) else 
  if tag=15078 then (quote s 73286911 2 0 2 0 [(47,6),(6091,14),(9661,14),(249727,17)]) else none
private def state157 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661,131071]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10053 then (quote s 524287 4 0 2 0 [(47,49),(1663,7),(6091,17),(8191,36),(131071,6)]) else 
  if tag=1810 then (quote s 0 2 0 4 0 [(47,43),(1951,9),(6091,15),(8191,31),(524287,21)]) else 
  if tag=10371 then (quote s 524287 2 0 2 0 [(8191,27),(131071,5),(312643,8)]) else 
  if tag=4937 then (quote s 770047 12 0 2 0 [(47,67),(1663,28),(6091,77),(8191,157),(131071,25),(524287,105)]) else 
  if tag=10769 then (quote s 770047 2 0 2 0 [(47,12),(1663,5),(1951,7),(6091,12),(524287,17)]) else 
  if tag=2185 then (quote s 0 2 0 2 0 [(1951,6),(8191,21),(312643,6),(524287,14)]) else 
  if tag=2385 then (quote s 1048447 4 0 2 0 [(6091,9),(131071,17),(312643,29),(524287,69)]) else 
  if tag=13 then (quote s 1048573 2 0 2 0 [(1951,13),(6091,5),(131071,8),(312643,14)]) else 
  if tag=1062 then (quote s 1048573 2 0 2 0 [(47,17),(1663,7),(1951,10),(6091,17),(131071,6)]) else 
  if tag=3178 then (quote s 0 4 0 16 0 [(1663,95),(6091,45),(8191,535),(131071,84),(524287,357)]) else 
  if tag=608 then (quote s 0 2 0 2 0 [(1663,6),(1951,9),(131071,6),(524287,22)]) else 
  if tag=377 then (quote s 3995647 2 0 2 0 [(6091,13),(131071,23),(524287,7)]) else 
  if tag=3995 then (quote s 1048573 2 0 2 0 [(1663,18),(6091,9),(131071,16),(366787,6),(524287,5)]) else 
  if tag=2826 then (quote s 2096893 2 0 2 0 [(6091,7),(131071,13),(312643,23)]) else 
  if tag=2457 then (quote s 0 4 0 2 0 [(1951,38),(6091,13),(131071,23),(312643,41)]) else 
  if tag=1251 then (quote s 0 12 0 2 0 [(1663,57),(1951,85),(6091,28),(131071,51),(524287,215)]) else 
  if tag=4146 then (quote s 0 12 0 2 0 [(47,122),(1663,51),(1951,76),(6091,142),(131071,45)]) else 
  if tag=9922 then (quote s 2501143 2 0 4 0 [(6091,31),(131071,57)]) else 
  if tag=11302 then (quote s 0 4 0 2 0 [(6091,34),(131071,62),(524287,17)]) else 
  if tag=9249 then (quote s 0 12 0 2 0 [(6091,57),(131071,105),(312643,187),(524287,28)]) else 
  if tag=8773 then (quote s 12474367 2 0 2 0 [(6091,6),(9661,6),(249727,7),(4194271,24)]) else 
  if tag=5577 then (quote s 12474367 2 0 2 0 [(1663,13),(6091,5),(9661,5),(4194271,20)]) else 
  if tag=384 then (quote s 127860223 2 2147483646 2 0 [(249727,5),(2501143,27),(33554167,8)]) else 
  if tag=12428 then (quote s 0 2 2147483646 2 0 [(249727,7),(1048573,6),(33554167,14)]) else none
private def state158 : State := follow initial [151,1523,1663,1951,4831,6091,8191,9661]
private def pick158 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10909 then (quote s 262111 2 524286 2 0 [(47,12),(1951,7),(8191,7)]) else 
  if tag=13918 then (quote s 366787 4 524286 2 0 [(47,24),(1951,5),(8191,18)]) else 
  if tag=13257 then (quote s 262111 4 524286 256 0 [(47,3252),(1663,1002),(6091,929),(8191,2030)]) else 
  if tag=16206 then (quote s 366787 4 524286 2 0 [(47,22),(1951,5),(6091,8),(262111,18)]) else 
  if tag=14528 then (quote s 0 4 0 2 0 [(47,45),(1663,6),(8191,33),(524287,22)]) else 
  if tag=2967 then (quote s 0 4 0 2 0 [(8191,48),(312643,14),(524287,32)]) else none
private def state159 : State := follow initial [151]
private def pick159 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=13049 then (quote s 1951 2 8190 2 7 [(13,9),(61,5),(127,9),(151,12)]) else 
  if tag=27733 then (quote s 1951 2 8190 2 0 [(151,14),(1523,7)]) else 
  if tag=20649 then (quote s 1951 2 8190 2 10 [(61,5),(151,15)]) else 
  if tag=12626 then (quote s 3301 2 8190 2 9 [(151,15)]) else 
  if tag=9387 then (quote s 4831 2 8190 2 0 [(1523,10)]) else 
  if tag=4929 then (quote s 4831 2 8190 2 13 [(151,5)]) else 
  if tag=21698 then (quote s 0 2 8190 2 9 [(151,15)]) else 
  if tag=23981 then (quote s 6091 4 8190 2 0 [(47,7),(61,8),(4831,26)]) else 
  if tag=131 then (quote s 0 12 8190 2 0 [(13,5),(47,5),(1523,64),(1951,25),(4831,69)]) else 
  if tag=3476 then (quote s 6143 2 8190 2 0 [(1951,5),(4831,13)]) else 
  if tag=2700 then (quote s 0 2 0 2 0 [(1951,7),(4831,20),(6143,8),(8191,12)]) else 
  if tag=12202 then (quote s 131071 2 524286 2 0 [(4831,9),(6091,12),(8191,9)]) else 
  if tag=32731 then (quote s 0 4 131070 4 0 [(47,13),(1951,23),(4831,34),(6091,43)]) else 
  if tag=30927 then (quote s 0 2 524286 2 0 [(4831,12),(6091,15),(8191,11)]) else none
private def state160 : State := follow initial [191,487,607,15583,524287]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=476 then (quote s 1854991 2 0 2 0 [(191,12),(607,12),(524287,7),(1620631,9)]) else 
  if tag=1047 then (quote s 414881791 2 2147483646 2 0 [(13,8),(127,6),(191,11),(607,9),(15583,6),(770047,9),(16777183,5)]) else none
private def state161 : State := follow initial [191,487,607,19423,131071,388111,524287]
private def pick161 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=219 then (quote s 810367 2 0 2 0 [(131071,6),(388111,13),(524287,24)]) else 
  if tag=3985 then (quote s 1048573 2 0 2 0 [(13,6),(487,6),(131071,9),(388111,19)]) else 
  if tag=4576 then (quote s 810367 4 0 2 0 [(13,11),(487,11),(131071,17),(524287,72)]) else 
  if tag=4167 then (quote s 1048573 2 0 4 0 [(131071,15),(388111,32),(810367,41)]) else 
  if tag=2554 then (quote s 1620733 4 0 2 0 [(131071,30),(388111,63),(524287,8),(810367,5)]) else 
  if tag=6665 then (quote s 0 4 0 2 0 [(13,18),(487,18),(131071,27),(388111,59)]) else 
  if tag=4842 then (quote s 1620733 2 0 2 0 [(131071,12),(388111,25)]) else 
  if tag=5267 then (quote s 397425151 2 2147483646 2 0 [(19423,18),(625663,10),(1048573,5)]) else 
  if tag=5659 then (quote s 3104887 2 0 2 0 [(131071,28),(524287,8),(1620733,8)]) else 
  if tag=2708 then (quote s 0 2 0 2 0 [(131071,27),(524287,8),(1620733,8)]) else 
  if tag=1751 then (quote s 33554167 2 0 2 0 [(13,13),(487,9),(19423,11),(776221,15)]) else 
  if tag=7058 then (quote s 0 12 0 2 0 [(47,33),(19423,34),(776221,39),(810367,140),(4194271,115)]) else 
  if tag=1259 then (quote s 0 4 0 2 0 [(131071,53),(1620733,16),(3104887,33)]) else 
  if tag=8147 then (quote s 99356287 4 2147483646 2 0 [(19423,22),(776221,35),(67108351,28)]) else 
  if tag=2322 then (quote s 1281357823 2 2147483646 2 0 [(487,5),(131071,5),(1048573,8),(397425151,9)]) else 
  if tag=7843 then (quote s 75672007 4 0 2 0 [(13,43),(19423,19),(776221,51),(1048573,9),(33554167,5)]) else 
  if tag=2014 then (quote s 0 12 2147483646 2 0 [(487,32),(131071,32),(1048573,54),(397425151,65)]) else 
  if tag=913 then (quote s 0 4 2147483646 2 0 [(776221,54),(1048573,9),(33554167,21)]) else 
  if tag=7209 then (quote s 0 12 2147483646 2 0 [(776221,192),(1048573,32),(18918001,8)]) else none
private def state162 : State := follow initial [191,487,607,19423,131071]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=3122 then (quote s 524287 2 0 2 0 [(13,12),(47,23),(127,5),(191,6),(487,10)]) else 
  if tag=1942 then (quote s 1261363 2 0 4 0 [(13,35),(191,26),(487,13),(131071,23),(155383,13)]) else 
  if tag=4294 then (quote s 770047 4 0 2 0 [(13,28),(487,28),(131071,7),(388111,36)]) else 
  if tag=102 then (quote s 770047 4 0 2 0 [(13,40),(47,16),(127,12),(191,16),(487,22),(131071,8),(524287,32)]) else 
  if tag=404 then (quote s 4039957 2 0 2 0 [(13,7),(131071,36),(155383,5)]) else 
  if tag=6174 then (quote s 776221 4 0 2 0 [(13,36),(487,36),(131071,9),(388111,19)]) else 
  if tag=1295 then (quote s 0 12 0 2 0 [(13,133),(127,12),(191,37),(487,99),(131071,28),(524287,120)]) else none
private def state163 : State := follow initial [191,487,607,19423,155383]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=273 then (quote s 770047 2 0 2 0 [(13,14),(47,8),(127,6),(191,7),(487,11),(524287,13)]) else 
  if tag=2905 then (quote s 776221 4 0 16 0 [(13,252),(487,250),(155383,34),(388111,131),(524287,259)]) else 
  if tag=2408 then (quote s 810367 2 0 2 0 [(388111,12),(524287,22)]) else none
private def state164 : State := follow initial [191,487,607]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2128 then (quote s 1241551 2 0 2 0 [(13,10),(47,5),(191,9),(607,5),(15583,15)]) else 
  if tag=3630 then (quote s 388111 2 524286 2 0 [(13,5),(47,11),(487,5)]) else 
  if tag=1065 then (quote s 0 2 0 2 0 [(13,7),(47,15),(487,7),(388111,9),(524287,8)]) else 
  if tag=1701 then (quote s 0 2 0 2 0 [(388111,15),(1994623,7),(5934031,10)]) else none
private def state165 : State := follow initial [191,487,751,6007,8191,15583,39727,524287]
private def pick165 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=6887 then (quote s 1048447 4 0 2 0 [(19,7),(8191,6),(15583,32),(39727,6),(524287,60)]) else 
  if tag=7975 then (quote s 1048573 4 0 2 0 [(19,8),(15583,46),(39727,8),(524287,6),(1048447,44)]) else 
  if tag=2839 then (quote s 532610821 2 2147483646 2 0 [(1048573,6),(6038503,18)]) else none
private def state166 : State := follow initial [191,487,751,6007,8191,16381,50647,131071,388111,524287]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2221 then (quote s 1048573 4 0 2 0 [(16381,7),(131071,31),(388111,66),(524287,9)]) else 
  if tag=2962 then (quote s 33548287 2 0 2 0 [(19,18),(6007,15),(131071,10),(776221,8)]) else 
  if tag=3228 then (quote s 0 12 0 2 0 [(19,97),(6007,79),(16381,173),(131071,54)]) else 
  if tag=3966 then (quote s 0 2 0 2 0 [(19,11),(6007,9),(16381,19),(4194271,13)]) else 
  if tag=2586 then (quote s 39845887 12 2147483646 2 0 [(19,53),(6007,152),(16381,15),(131071,105),(776221,76),(16777183,5)]) else 
  if tag=188 then (quote s 0 12 0 2 0 [(19,136),(6007,110),(131071,76),(776221,55)]) else 
  if tag=3674 then (quote s 49209343 12 2147483646 2 0 [(19,78),(6007,25),(131071,171),(776221,123),(16777183,9)]) else 
  if tag=3962 then (quote s 117985591 2 2147483646 2 0 [(19,6),(776221,19),(16777183,6),(67108351,15)]) else none
private def state167 : State := follow initial [191,487,751,6007,8191,16381,50647]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1033 then (quote s 388111 4 524286 2 0 [(19,18),(191,7),(6007,6),(16381,14)]) else 
  if tag=647 then (quote s 776221 2 0 4 0 [(19,29),(6007,29),(131071,12),(388111,25)]) else 
  if tag=3779 then (quote s 622477 12 0 2 0 [(19,129),(127,6),(191,87),(6007,47),(16381,8),(131071,36),(524287,153)]) else 
  if tag=1876 then (quote s 0 2 0 2 0 [(19,12),(6007,6),(16381,11),(388111,12),(524287,9)]) else 
  if tag=3009 then (quote s 0 2 0 2 0 [(19,9),(127,6),(191,8),(16381,9),(524287,11)]) else none
private def state168 : State := follow initial [191,487,751,6007,8191]
private def pick168 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1937 then (quote s 188707 2 524286 4 0 [(13,12),(19,12),(127,16),(191,13),(8191,37)]) else 
  if tag=2799 then (quote s 524287 4 0 2 0 [(19,19),(6007,19),(8191,49),(15583,18)]) else 
  if tag=3923 then (quote s 262111 2 524286 2 0 [(13,6),(127,10),(191,10),(8191,7),(15583,6)]) else 
  if tag=3986 then (quote s 188707 4 524286 4 0 [(13,45),(19,31),(127,42),(191,33),(487,33),(6007,10),(16381,20)]) else 
  if tag=1838 then (quote s 4194271 2 0 2 0 [(19,18),(127,5),(6007,5),(16381,9),(39727,17)]) else 
  if tag=744 then (quote s 0 12 524286 2 0 [(8191,171),(15583,15),(131071,7),(188707,5)]) else 
  if tag=1621 then (quote s 388111 2 524286 2 0 [(13,8),(6007,5),(15583,7),(262111,10)]) else 
  if tag=1087 then (quote s 405157 4 524286 2 0 [(13,9),(19,7),(6007,11),(15583,7),(262111,20),(388111,15)]) else 
  if tag=2830 then (quote s 6038503 2 0 16 0 [(19,80),(127,49),(6007,81),(16381,142),(4194271,95)]) else 
  if tag=2952 then (quote s 0 12 524286 2 0 [(19,21),(6007,21),(131071,9),(262111,61),(388111,46)]) else none
private def state169 : State := follow initial [191,487,751,8191,9931,15583,19861]
private def pick169 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8954 then (quote s 0 2 524286 2 0 [(127,6),(751,6),(8191,15)]) else 
  if tag=9873 then (quote s 0 2 0 2 0 [(8191,15),(15583,5),(28537,10),(524287,10)]) else 
  if tag=6264 then (quote s 0 12 0 2 0 [(15583,132),(19861,23),(131071,59),(1048447,126)]) else 
  if tag=16092 then (quote s 33292033 4 0 4 0 [(127,55),(8191,12),(19861,11),(28537,57),(131071,120)]) else 
  if tag=3734 then (quote s 4194271 2 0 2 0 [(19861,17),(524287,12)]) else none
private def state170 : State := follow initial [191,487,751]
private def pick170 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=925 then (quote s 131071 2 524286 2 0 [(19,6),(191,5),(751,6)]) else 
  if tag=6099 then (quote s 0 4 524286 2 0 [(19,11),(191,19),(487,12),(751,14)]) else 
  if tag=5879 then (quote s 0 4 0 2 0 [(19,17),(191,33),(751,21),(15583,16),(131071,7),(524287,30)]) else none
private def state171 : State := follow initial [191,607,751,1663,8191,16381,499711,573763]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=300 then (quote s 318184543 2 2147483646 2 0 [(127,6),(607,14),(573763,6)]) else 
  if tag=891 then (quote s 2147483647 4 0 2 0 [(127,33),(573763,19),(127926013,5),(318184543,31)]) else none
private def state172 : State := follow initial [191,607,751,1663,8191,16381,524287,573763]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=32029 then (quote s 31981567 12 0 2 0 [(61,20),(127,46),(607,28),(1663,76),(16381,184),(573763,56)]) else 
  if tag=27886 then (quote s 54493183 2 0 2 0 [(61,7),(127,13),(607,6),(1663,5),(16381,9),(573763,17)]) else 
  if tag=19644 then (quote s 33548287 2 0 2 0 [(127,8),(1663,18),(16381,8),(573763,14)]) else 
  if tag=17526 then (quote s 31981567 2 0 2 0 [(61,8),(127,8),(1663,18),(573763,13)]) else 
  if tag=10632 then (quote s 33548287 2 0 2 0 [(127,7),(607,5),(1663,17),(16381,7),(573763,12)]) else 
  if tag=13422 then (quote s 1272971263 2 2147483646 2 0 [(127,8),(573763,7)]) else 
  if tag=9237 then (quote s 2147483647 2 0 2 0 [(127,13),(607,11),(1663,6),(16381,7),(524287,10),(7995391,5)]) else 
  if tag=20395 then (quote s 318184543 2 2147483646 2 0 [(607,7),(524287,5),(255852511,25)]) else 
  if tag=15102 then (quote s 0 2 2147483646 2 0 [(255852511,30)]) else 
  if tag=11830 then (quote s 2525589817 4 0 2 0 [(127,34),(607,27),(1663,22),(16381,13),(524287,27),(7995391,14)]) else 
  if tag=20009 then (quote s 6920634367 2 0 2 0 [(127,5),(1663,17),(16381,5),(524287,17),(7995391,14)]) else none
private def state173 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1270531,7995391,66572383]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=9 then (quote s 10408189927 2 0 2 0 [(607,12),(7995391,21),(1301023741,6)]) else none
private def state174 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1270531]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1869 then (quote s 31981567 4 0 2 0 [(61,9),(127,13),(607,7),(751,6),(16381,61),(1270531,29)]) else 
  if tag=3199 then (quote s 318184543 2 2147483646 2 0 [(127,5),(607,6),(751,5),(1270531,17),(255852511,21)]) else 
  if tag=1912 then (quote s 0 2 2147483646 2 0 [(1048573,6),(11635993,9),(19886533,5),(650511871,10)]) else 
  if tag=1446 then (quote s 511705021 4 2147483646 2 0 [(751,13),(1048573,9),(1270531,53),(157878271,7)]) else 
  if tag=1256 then (quote s 650511871 2 2147483646 2 0 [(751,9),(1048573,7),(157878271,5),(511705021,13)]) else 
  if tag=3447 then (quote s 0 2 2147483646 2 0 [(751,6),(1270531,23),(511705021,9)]) else 
  if tag=1780 then (quote s 1574961151 2 2147483646 4 0 [(1048573,17),(157878271,13),(650511871,13)]) else 
  if tag=2013 then (quote s 0 12 2147483646 2 0 [(1048573,61),(157878271,46),(650511871,45)]) else none
private def state175 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573,1854991,6152191,7995391]
private def pick175 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3331 then (quote s 33548287 12 0 2 0 [(127,43),(1663,103),(16381,41),(1854991,6),(6152191,171),(7995391,33)]) else 
  if tag=1422 then (quote s 66572383 2 0 2 0 [(6152191,13),(7995391,16)]) else 
  if tag=3997 then (quote s 66572383 12 2147483646 2 0 [(127,8),(1048573,13),(6152191,158),(7995391,194)]) else 
  if tag=249 then (quote s 0 12 2147483646 2 0 [(127,12),(1663,200),(1048573,5),(1854991,12),(7995391,64),(49217527,104)]) else none
private def state176 : State := follow initial [191,607,751,1663,8191,16381,524287,1048573]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=658 then (quote s 6758431 2 0 2 0 [(61,22),(191,12),(607,12),(16381,6)]) else 
  if tag=2362 then (quote s 7995391 2 0 2 0 [(61,10),(127,5),(751,5),(1663,7),(16381,11),(1854991,15)]) else 
  if tag=3523 then (quote s 7419967 2 0 2 0 [(61,32),(16381,8)]) else 
  if tag=958 then (quote s 6758431 4 0 2 0 [(61,53),(191,28),(607,29),(1663,8),(16381,13),(6152191,9)]) else 
  if tag=1168 then (quote s 18957823 4 0 2 0 [(61,30),(607,6),(16381,50),(6152191,34)]) else 
  if tag=1248 then (quote s 6758431 4 0 2 0 [(127,6),(1663,15),(16381,35),(1854991,46)]) else 
  if tag=3103 then (quote s 14839927 2 0 2 0 [(61,12),(1663,8),(16381,19),(6152191,13)]) else 
  if tag=1840 then (quote s 7995391 4 0 2 0 [(61,20),(16381,32),(1854991,42)]) else 
  if tag=3356 then (quote s 14839927 4 0 2 0 [(127,6),(1663,14),(16381,33),(7995391,68)]) else 
  if tag=2554 then (quote s 7419967 4 0 2 0 [(61,85),(607,7),(16381,21),(6152191,14)]) else 
  if tag=3453 then (quote s 7419967 2 0 2 0 [(61,30),(16381,7),(6152191,5)]) else 
  if tag=1074 then (quote s 31981567 12 0 2 0 [(61,17),(127,40),(1663,66),(16381,161),(6152191,110)]) else 
  if tag=43 then (quote s 0 4 2147483646 2 0 [(61,17),(16381,7),(1048573,9),(6152191,64)]) else 
  if tag=695 then (quote s 49217527 4 2147483646 2 0 [(607,8),(6152191,45),(7995391,55)]) else 
  if tag=3110 then (quote s 0 4 2147483646 2 0 [(607,11),(16381,10),(7995391,38),(49217527,61)]) else 
  if tag=724 then (quote s 33548287 2 0 2 0 [(127,6),(1663,14),(16381,6),(6152191,23)]) else 
  if tag=823 then (quote s 206132053 2 2147483646 2 0 [(61,15),(1048573,10)]) else none
private def state177 : State := follow initial [191,607,751,1663,8191,19423,131071,262111,573763,7995391]
private def pick177 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=602 then (quote s 67108351 4 0 2 0 [(127,11),(19423,14),(573763,68),(7995391,30)]) else 
  if tag=512 then (quote s 73441663 4 2147483646 2 0 [(127,18),(19423,28),(7995391,56)]) else 
  if tag=3449 then (quote s 73441663 2 0 2 0 [(127,9),(19423,11),(7995391,24),(67108351,8)]) else 
  if tag=1356 then (quote s 536866807 4 2147483646 4 0 [(127,36),(19423,103),(573763,19)]) else 
  if tag=1320 then (quote s 315740287 2 2147483646 2 0 [(19423,14),(67108351,18)]) else 
  if tag=2833 then (quote s 536866807 2 2147483646 2 0 [(127,7),(573763,6),(64600897,10)]) else 
  if tag=4091 then (quote s 1023410041 2 2147483646 4 0 [(127,11),(64600897,22)]) else 
  if tag=1307 then (quote s 636452863 12 2147483646 2 0 [(127,62),(1663,15),(19423,36),(511705021,108)]) else none
private def state178 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,499711,1048447,6152191]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1618 then (quote s 67108351 2 0 16 0 [(19423,41),(388111,209),(6152191,132)]) else 
  if tag=2224 then (quote s 198712831 4 2147483646 2 0 [(1663,7),(19423,38),(131071,7),(388111,33)]) else 
  if tag=1791 then (quote s 198712831 2 2147483646 2 0 [(19423,11),(388111,10),(67108351,14)]) else 
  if tag=2179 then (quote s 198712831 12 2147483646 2 0 [(1663,20),(19423,120),(131071,20),(388111,102),(1048447,10),(63963007,40)]) else 
  if tag=3941 then (quote s 397425661 2 2147483646 2 0 [(19423,20),(63963007,7)]) else 
  if tag=2329 then (quote s 536866807 2 2147483646 4 0 [(19423,37),(388111,31)]) else 
  if tag=1066 then (quote s 397425661 4 2147483646 2 0 [(19423,36),(67108351,46)]) else 
  if tag=1132 then (quote s 636452863 2 2147483646 2 0 [(1663,6),(131071,6),(63963007,11)]) else none
private def state179 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,4194271,33554167]
private def pick179 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3962 then (quote s 198712831 2 2147483646 2 0 [(61,5),(19423,10),(388111,9),(33554167,7)]) else 
  if tag=2037 then (quote s 7881309433 4 0 2 0 [(751,5),(388111,48),(1048447,48),(33554167,5)]) else 
  if tag=52 then (quote s 198712831 2 2147483646 2 0 [(61,8),(19423,15),(388111,13),(33554167,10)]) else 
  if tag=907 then (quote s 0 4 2147483646 4 0 [(61,30),(751,22),(1663,9),(19423,58),(33554167,37),(198712831,93)]) else 
  if tag=2202 then (quote s 636452863 12 2147483646 2 0 [(61,100),(524287,14),(1048447,15),(33554167,115)]) else none
private def state180 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191,16777183,49217527]
private def pick180 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2146 then (quote s 67108351 4 0 2 0 [(61,15),(19423,8),(131071,15),(388111,39),(49217527,49)]) else 
  if tag=2981 then (quote s 98435053 12 2147483646 2 0 [(61,89),(19423,41),(131071,73),(388111,207)]) else 
  if tag=843 then (quote s 98435053 4 2147483646 2 0 [(61,23),(131071,21),(388111,56)]) else 
  if tag=3701 then (quote s 98435053 2 0 2 0 [(19423,6),(388111,31),(67108351,8)]) else 
  if tag=2427 then (quote s 536866807 4 2147483646 2 0 [(61,19),(19423,38),(388111,32)]) else 
  if tag=3096 then (quote s 198712831 2 2147483646 2 0 [(61,7),(388111,11),(64600897,5),(67108351,16)]) else 
  if tag=3888 then (quote s 198712831 2 2147483646 2 0 [(61,5),(19423,10),(388111,9),(67108351,12)]) else 
  if tag=32 then (quote s 2147483647 4 0 2 0 [(61,39),(388111,43),(1048447,20),(64600897,5),(67108351,16)]) else 
  if tag=3591 then (quote s 397425661 12 2147483646 65536 0 [(61,2196070),(1048447,348898),(64600897,1449593),(67108351,5581719)]) else 
  if tag=607 then (quote s 0 4 2147483646 16 0 [(61,108),(19423,217),(67108351,274),(198712831,347)]) else 
  if tag=1737 then (quote s 511701181 2 2147483646 2 0 [(19423,16),(388111,13)]) else 
  if tag=2693 then (quote s 636452863 2 2147483646 2 0 [(61,12),(388111,21)]) else 
  if tag=2823 then (quote s 3030370687 4 0 2 0 [(61,26),(388111,33),(1048447,33),(67108351,26)]) else 
  if tag=4088 then (quote s 3030370687 4 0 2 0 [(61,31),(388111,36),(1048447,36),(64600897,8),(67108351,28)]) else none
private def state181 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,6152191]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3638 then (quote s 31981567 4 0 4 0 [(61,11),(1663,65),(19423,28),(131071,50),(388111,27),(6152191,107)]) else 
  if tag=1146 then (quote s 49217527 4 0 2 0 [(19423,7),(131071,61),(388111,33),(6152191,21)]) else 
  if tag=15088 then (quote s 64600897 2 0 2 0 [(61,6),(131071,25),(388111,13),(6152191,9)]) else 
  if tag=5190 then (quote s 49217527 4 0 2 0 [(1663,44),(19423,19),(131071,33),(388111,18),(6152191,12)]) else 
  if tag=13888 then (quote s 67108351 2 0 2 0 [(19423,6),(388111,27),(6152191,17)]) else 
  if tag=7967 then (quote s 67108351 2 0 2 0 [(61,8),(131071,8),(388111,19),(6152191,12)]) else 
  if tag=3376 then (quote s 0 4 0 2 0 [(61,13),(131071,58),(388111,32),(6152191,20)]) else 
  if tag=6958 then (quote s 54493183 12 2147483646 2 0 [(1663,66),(19423,76),(131071,128),(388111,69),(49217527,88)]) else 
  if tag=13872 then (quote s 198712831 2 2147483646 2 0 [(19423,16),(388111,13)]) else 
  if tag=16058 then (quote s 198712831 2 2147483646 2 0 [(19423,10),(388111,9),(67108351,13)]) else 
  if tag=13384 then (quote s 198712831 4 2147483646 2 0 [(19423,31),(388111,26),(67108351,39)]) else 
  if tag=13819 then (quote s 0 4 2147483646 2 0 [(61,6),(19423,11),(388111,56),(6152191,36),(67108351,14)]) else 
  if tag=13669 then (quote s 0 4 0 4 0 [(19423,13),(131071,116),(388111,63),(49217527,79)]) else 
  if tag=11688 then (quote s 8588877823 4 0 2 0 [(388111,60),(6152191,34)]) else 
  if tag=4253 then (quote s 8588877823 4 0 2 0 [(1663,11),(19423,5),(131071,10),(388111,89),(1048447,11),(31981567,6)]) else 
  if tag=1302 then (quote s 397425661 4 2147483646 2 0 [(1663,10),(19423,59),(131071,10),(1048447,5)]) else 
  if tag=5353 then (quote s 198712831 4 2147483646 2 0 [(19423,43),(388111,37)]) else 
  if tag=14046 then (quote s 198712831 2 2147483646 4 0 [(19423,30),(388111,25),(67108351,37)]) else 
  if tag=2740 then (quote s 0 4 2147483646 16 0 [(19423,233),(67108351,294),(198712831,372)]) else none
private def state182 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048447,7995391,15990781,16777183]
private def pick182 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1401 then (quote s 67108351 2 0 2 0 [(751,8),(1663,8),(19423,5),(388111,22)]) else 
  if tag=838 then (quote s 67108351 4 2147483646 2 0 [(751,7),(19423,17),(388111,87)]) else 
  if tag=2975 then (quote s 159860863 4 2147483646 2 0 [(751,6),(19423,15),(388111,73),(67108351,19)]) else 
  if tag=2231 then (quote s 536866807 2 2147483646 2 0 [(751,8),(388111,19),(64600897,8)]) else 
  if tag=2006 then (quote s 198712831 2 2147483646 2 0 [(19423,9),(388111,8),(67108351,12)]) else 
  if tag=1827 then (quote s 0 4 2147483646 4 0 [(19423,53),(67108351,67),(198712831,85)]) else 
  if tag=1806 then (quote s 794851327 2 2147483646 2 0 [(751,12),(64600897,10)]) else 
  if tag=3091 then (quote s 0 4 0 2 0 [(751,38),(19423,20),(15990781,14),(54493183,6),(794851327,53)]) else none
private def state183 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,33554167,108973063]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=759 then (quote s 794851327 2 2147483646 2 0 [(61,11),(751,8),(1048573,6),(33554167,13)]) else 
  if tag=3010 then (quote s 794851327 4 2147483646 2 0 [(751,19),(388111,5),(33554167,33)]) else 
  if tag=1503 then (quote s 1073733343 2 2147483646 16 0 [(61,106),(751,79),(388111,36),(1048573,57)]) else 
  if tag=1753 then (quote s 0 12 2147483646 2 0 [(61,75),(751,56),(1048573,41),(33554167,96),(108973063,8)]) else 
  if tag=3439 then (quote s 1574961151 4 2147483646 2 0 [(61,35),(1048573,19)]) else 
  if tag=764 then (quote s 1574961151 4 2147483646 2 0 [(61,33),(388111,12),(1048573,18)]) else 
  if tag=1275 then (quote s 0 4 0 2 0 [(61,16),(751,32),(19423,6),(1048573,32),(108973063,33),(198712831,14)]) else 
  if tag=73 then (quote s 2046820351 4 2147483646 2 0 [(61,12),(388111,14),(1048573,21)]) else none
private def state184 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271,33554167]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5144 then (quote s 198712831 2 2147483646 2 0 [(61,6),(19423,10),(388111,9),(1048573,6),(33554167,7)]) else 
  if tag=543 then (quote s 4093140991 4 0 2 0 [(61,21),(751,23),(388111,39),(1048573,23),(64600897,21)]) else 
  if tag=5161 then (quote s 794851327 4 2147483646 2 0 [(8191,14),(19423,14),(388111,5),(1048573,14),(33554167,34)]) else 
  if tag=12230 then (quote s 198712831 4 2147483646 16 0 [(61,158),(8191,62),(19423,231),(388111,197),(1048573,105),(33554167,146)]) else 
  if tag=12556 then (quote s 397425661 2 2147483646 2 0 [(61,10),(751,6),(19423,15),(1048573,7),(33554167,10)]) else 
  if tag=4733 then (quote s 1073733343 12 2147483646 2 0 [(61,89),(8191,57),(19423,39),(1048573,48)]) else 
  if tag=15125 then (quote s 1073733343 4 2147483646 2 0 [(8191,19),(19423,19),(1048573,19)]) else 
  if tag=10093 then (quote s 511703623 4 2147483646 4 0 [(61,39),(751,29),(1663,10),(8191,21),(19423,74),(1048573,20),(33554167,47)]) else 
  if tag=11323 then (quote s 12717621247 2 0 2 0 [(61,9),(751,8),(8191,9),(33554167,8)]) else 
  if tag=5791 then (quote s 12717621247 2 0 2 0 [(61,10),(751,9),(8191,10),(33554167,9),(64600897,5)]) else 
  if tag=15836 then (quote s 2046820351 2 2147483646 2 0 [(61,5),(8191,5),(1048573,10)]) else 
  if tag=4396 then (quote s 0 12 2147483646 2 0 [(751,48),(8191,35),(19423,130),(33554167,82)]) else none
private def state185 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,1048573,4194271]
private def pick185 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1160 then (quote s 64600897 2 0 16 0 [(61,78),(751,96),(1663,89),(8191,72),(388111,141)]) else 
  if tag=10708 then (quote s 64600897 2 0 2 0 [(19423,6),(388111,29)]) else 
  if tag=8334 then (quote s 93820927 2 0 2 0 [(19423,6),(388111,30)]) else 
  if tag=13215 then (quote s 636452863 2 2147483646 2 0 [(61,10),(388111,17),(1048573,6)]) else 
  if tag=16200 then (quote s 636452863 4 2147483646 4 0 [(751,39),(388111,90),(1048573,28)]) else 
  if tag=5373 then (quote s 198712831 2 2147483646 2 0 [(8191,5),(19423,17),(388111,15),(1048573,5)]) else 
  if tag=13030 then (quote s 0 4 2147483646 2 0 [(8191,5),(19423,17),(388111,86),(1048573,5)]) else 
  if tag=6202 then (quote s 0 4 2147483646 4 0 [(751,25),(8191,18),(19423,66),(1048573,18),(198712831,106)]) else 
  if tag=1234 then (quote s 511703623 2 2147483646 4 0 [(61,25),(1048573,14),(64600897,17)]) else 
  if tag=9502 then (quote s 0 12 2147483646 2 0 [(61,75),(388111,129),(1048573,41)]) else 
  if tag=5531 then (quote s 794851327 4 2147483646 2 0 [(751,28),(388111,6),(1048573,20)]) else none
private def state186 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887,3405823,4194271,6152191]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=16036 then (quote s 7995391 12 0 2 0 [(61,80),(19423,5),(524287,173),(4194271,87),(6152191,89)]) else 
  if tag=3076 then (quote s 16777183 12 2147483646 2 0 [(19423,10),(4194271,199),(6152191,203),(7995391,39)]) else 
  if tag=10794 then (quote s 49217527 2 0 2 0 [(19423,5),(6152191,14),(7995391,18)]) else 
  if tag=14313 then (quote s 255852511 4 2147483646 2 0 [(8191,13),(19423,46),(33554167,30)]) else 
  if tag=6290 then (quote s 98435053 4 2147483646 2 0 [(8191,6),(19423,20),(7995391,77)]) else 
  if tag=2413 then (quote s 98435053 2 2147483646 2 0 [(61,8),(8191,5),(19423,16),(33554167,10)]) else 
  if tag=2829 then (quote s 0 4 0 2 0 [(61,20),(8191,15),(19423,12),(4194271,11),(6152191,75),(6209773,5)]) else none
private def state187 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,524287,3104887,3405823]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2331 then (quote s 6152191 12 0 2 0 [(61,193),(751,17),(8191,16),(131071,15),(524287,62),(3104887,142)]) else 
  if tag=3019 then (quote s 7995391 2 0 2 0 [(61,8),(751,5),(8191,5),(524287,17),(4194271,9)]) else 
  if tag=2610 then (quote s 6209773 4 0 16 0 [(61,697),(131071,52),(524287,222),(6152191,114)]) else 
  if tag=1718 then (quote s 7995391 12 0 2 0 [(61,79),(751,49),(8191,40),(19423,5),(524287,172),(4194271,86)]) else 
  if tag=2671 then (quote s 15990781 2 0 2 0 [(751,7),(8191,7),(524287,25),(4194271,13)]) else 
  if tag=1107 then (quote s 7995391 2 0 2 0 [(61,10),(131071,5),(524287,22),(6152191,11)]) else 
  if tag=2266 then (quote s 15990781 4 0 4 0 [(131071,35),(524287,147),(6152191,75),(7995391,15)]) else 
  if tag=1768 then (quote s 16777183 2 0 2 0 [(131071,14),(6152191,30)]) else 
  if tag=2591 then (quote s 49217527 2 0 2 0 [(131071,29),(6152191,10)]) else 
  if tag=942 then (quote s 636452863 12 2147483646 2 0 [(751,65),(8191,47),(19423,47),(33554167,111)]) else 
  if tag=212 then (quote s 255852511 2 2147483646 2 0 [(751,7),(8191,6),(19423,19),(33554167,12)]) else 
  if tag=1636 then (quote s 1073733343 4 2147483646 2 0 [(751,27),(8191,19),(19423,19)]) else 
  if tag=3097 then (quote s 0 2 0 2 0 [(6209773,5),(1023410041,33),(1574961151,9)]) else none
private def state188 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893,4194271]
private def pick188 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9182 then (quote s 7995391 4 0 2 0 [(61,38),(751,5),(1663,29),(19423,8),(776221,11),(4194271,31)]) else 
  if tag=14311 then (quote s 64600897 12 2147483646 4 0 [(61,34),(19423,67),(776221,457),(6152191,217)]) else 
  if tag=846 then (quote s 33554167 12 2147483646 2 0 [(751,26),(1663,169),(19423,66),(776221,93),(7995391,54)]) else 
  if tag=10191 then (quote s 99356287 2 0 2 0 [(751,8),(1663,8),(19423,5),(776221,7),(7995391,18)]) else 
  if tag=15121 then (quote s 255852511 2 2147483646 2 0 [(19423,10),(776221,16),(33554167,7)]) else 
  if tag=3531 then (quote s 99356287 4 2147483646 2 0 [(751,6),(776221,23),(7995391,57),(33554167,10),(64600897,5)]) else 
  if tag=5967 then (quote s 0 4 2147483646 2 0 [(751,23),(1663,23),(19423,13),(7995391,49),(33554167,8)]) else 
  if tag=15540 then (quote s 397425151 2 2147483646 2 0 [(61,13),(64600897,9)]) else 
  if tag=4205 then (quote s 636452863 4 2147483646 2 0 [(751,23),(33554167,39)]) else 
  if tag=4792 then (quote s 255852511 2 2147483646 2 0 [(751,7),(33554167,11),(64600897,6)]) else 
  if tag=1081 then (quote s 397425151 4 2147483646 2 0 [(751,10),(19423,27),(33554167,17),(255852511,53)]) else 
  if tag=16066 then (quote s 1073733343 12 2147483646 2 0 [(751,78),(2096893,5),(64600897,69)]) else 
  if tag=13254 then (quote s 511705021 2 2147483646 2 0 [(751,7),(19423,18),(33554167,11),(397425151,6)]) else 
  if tag=16111 then (quote s 636452863 4 2147483646 2 0 [(751,17),(33554167,29),(397425151,15),(511705021,26)]) else 
  if tag=2911 then (quote s 1023410041 12 2147483646 2 0 [(751,67),(2096893,5),(33554167,114),(397425151,58)]) else 
  if tag=10971 then (quote s 1073733343 4 2147483646 4 0 [(751,56),(397425151,49)]) else none
private def state189 : State := follow initial [191,607,751,1663,8191,19423,131071,388111,776221,1048447,2096893]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=23 then (quote s 7995391 2 0 2 0 [(61,20),(131071,11),(776221,8)]) else 
  if tag=2173 then (quote s 7995391 2 0 2 0 [(61,14),(1663,11),(131071,6),(6152191,12)]) else 
  if tag=1871 then (quote s 15990781 2 0 256 0 [(1663,1626),(19423,686),(131071,1238),(776221,892),(6152191,2700),(7995391,520)]) else 
  if tag=1803 then (quote s 54493183 2 0 256 0 [(1663,1249),(19423,1249),(131071,2254),(776221,1624),(6152191,769)]) else 
  if tag=1942 then (quote s 64600897 4 0 2 0 [(19423,6),(131071,49),(776221,35),(49217527,33)]) else 
  if tag=500 then (quote s 0 2 0 16 0 [(131071,186),(776221,134),(6152191,64)]) else 
  if tag=2114 then (quote s 67108351 4 0 2 0 [(19423,8),(776221,52),(49217527,49)]) else 
  if tag=2593 then (quote s 98435053 4 2147483646 2 0 [(19423,13),(776221,86),(67108351,16)]) else 
  if tag=1095 then (quote s 99356287 2 2147483646 4 0 [(19423,23),(776221,37),(67108351,29)]) else none
private def state190 : State := follow initial [191,607,751,1663,8191,19423,131071,388111]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=16317 then (quote s 1048447 2 0 2 0 [(61,6),(751,5),(1663,8),(131071,7),(388111,15)]) else 
  if tag=10589 then (quote s 3104887 4 0 2 0 [(751,26),(1663,43),(131071,38)]) else 
  if tag=10301 then (quote s 3104887 12 0 2 0 [(61,97),(751,79),(1663,131),(8191,8),(19423,5),(131071,116),(524287,31)]) else 
  if tag=5429 then (quote s 1048447 2 0 2 0 [(61,10),(751,8),(1663,14),(131071,12)]) else 
  if tag=12349 then (quote s 2096893 4 0 2 0 [(61,17),(751,14),(1663,23),(131071,20),(388111,43)]) else 
  if tag=11867 then (quote s 6152191 2 0 2 0 [(1663,10),(131071,8),(499711,12)]) else 
  if tag=10104 then (quote s 7995391 2 0 2 0 [(61,14),(1663,11),(131071,6),(524287,23)]) else 
  if tag=13931 then (quote s 7995391 2 0 2 0 [(61,14),(751,6),(1663,11),(8191,6),(131071,6)]) else 
  if tag=14407 then (quote s 3405823 12 0 2 0 [(61,120),(751,98),(1663,18),(19423,5),(131071,143),(776221,7)]) else 
  if tag=14964 then (quote s 3405823 12 0 2 0 [(751,107),(1663,13),(8191,11),(19423,6),(131071,157),(499711,17),(3104887,97)]) else 
  if tag=13536 then (quote s 4194271 4 0 2 0 [(61,44),(751,36),(1663,7),(524287,14),(3104887,33)]) else 
  if tag=3811 then (quote s 3104887 2 0 2 0 [(61,11),(751,9),(1663,15),(131071,13)]) else 
  if tag=5847 then (quote s 64600897 2 0 2 0 [(61,10),(751,12),(1663,7),(388111,18)]) else 
  if tag=11799 then (quote s 4194271 4 0 2 0 [(61,60),(751,48),(131071,5)]) else 
  if tag=7601 then (quote s 16777183 2 0 2 0 [(1663,16),(19423,7),(131071,12),(388111,7)]) else 
  if tag=10914 then (quote s 31981567 4 0 256 0 [(61,658),(1663,4116),(8191,965),(19423,1510),(131071,3134),(388111,1694),(6152191,6836)]) else 
  if tag=6490 then (quote s 15990781 12 0 2 0 [(751,11),(1663,74),(19423,29),(131071,57),(388111,31),(524287,240),(7995391,24)]) else 
  if tag=3089 then (quote s 15990781 2 0 2 0 [(751,11),(1663,13),(8191,11),(19423,6),(131071,10),(388111,6)]) else 
  if tag=4362 then (quote s 4194271 4 0 2 0 [(751,56),(8191,6),(131071,6),(499711,9),(3104887,51)]) else 
  if tag=7293 then (quote s 0 12 0 2 0 [(61,78),(751,64),(1663,105),(131071,93),(3104887,58)]) else 
  if tag=5693 then (quote s 6152191 12 0 2 0 [(61,178),(751,15),(1663,27),(8191,15),(19423,8),(524287,57),(3104887,131),(4194271,29)]) else 
  if tag=6716 then (quote s 6152191 4 0 2 0 [(61,98),(776221,6),(4194271,16)]) else 
  if tag=9923 then (quote s 0 2 0 2 0 [(524287,12),(3104887,27),(4194271,6)]) else 
  if tag=10691 then (quote s 6209773 4 0 16 0 [(61,622),(1663,93),(524287,198),(4194271,99),(6152191,102)]) else 
  if tag=3438 then (quote s 49217527 4 0 2 0 [(19423,7),(131071,60),(388111,33),(6152191,21)]) else 
  if tag=2229 then (quote s 54493183 12 2147483646 2 0 [(1663,77),(19423,89),(131071,149),(388111,81)]) else 
  if tag=14052 then (quote s 16777183 2 0 2 0 [(1663,21),(19423,9),(131071,16),(388111,9)]) else 
  if tag=9394 then (quote s 49211527 2 0 2 0 [(1663,21),(8191,5),(19423,9),(131071,16),(388111,9)]) else 
  if tag=15570 then (quote s 49217527 4 0 2 0 [(1663,44),(8191,11),(19423,16),(131071,33),(388111,18),(6152191,12)]) else 
  if tag=2778 then (quote s 0 12 2147483646 4 0 [(61,223),(751,214),(19423,69),(388111,353),(524287,9)]) else 
  if tag=7217 then (quote s 7995391 2 0 2 0 [(61,13),(776221,5),(4194271,14),(6152191,15)]) else 
  if tag=8724 then (quote s 0 12 0 2 0 [(19423,7),(499711,106),(4194271,135),(6152191,138)]) else 
  if tag=10803 then (quote s 0 12 0 2 0 [(751,69),(8191,69),(19423,7),(499711,105),(4194271,134)]) else 
  if tag=12058 then (quote s 7995391 2 0 2 0 [(61,12),(1663,9),(524287,18),(4194271,9),(6152191,10)]) else 
  if tag=9716 then (quote s 0 12 2147483646 2 0 [(19423,24),(131071,226),(388111,122)]) else 
  if tag=2100 then (quote s 0 4 0 2 0 [(1663,47),(19423,20),(131071,36),(388111,19)]) else 
  if tag=4493 then (quote s 64600897 4 0 2 0 [(1663,14),(8191,14),(19423,5),(131071,43),(388111,23),(49217527,29)]) else 
  if tag=1791 then (quote s 198712831 2 2147483646 2 0 [(19423,18),(388111,15)]) else 
  if tag=12988 then (quote s 0 4 2147483646 2 0 [(751,13),(19423,34),(198712831,54)]) else 
  if tag=9107 then (quote s 33554167 4 0 2 0 [(776221,24),(6152191,71),(7995391,14)]) else 
  if tag=14898 then (quote s 15990781 4 0 4 0 [(1663,35),(8191,9),(19423,15),(524287,112),(4194271,56),(6152191,57),(7995391,11)]) else 
  if tag=7390 then (quote s 198712831 12 2147483646 2 0 [(8191,24),(19423,90),(388111,77),(1048573,24),(67108351,113)]) else 
  if tag=8245 then (quote s 0 4 0 4 0 [(19423,13),(131071,116),(388111,63),(49217527,79)]) else 
  if tag=3611 then (quote s 0 4 0 2 0 [(131071,50),(388111,27),(49217527,34)]) else 
  if tag=2469 then (quote s 99356287 2 0 2 0 [(19423,7),(776221,11),(6152191,22)]) else 
  if tag=6945 then (quote s 49217527 2 0 2 0 [(776221,18),(6152191,9),(7995391,11)]) else 
  if tag=3190 then (quote s 16777183 2 0 16 0 [(1663,95),(19423,40),(4194271,153),(6152191,157)]) else 
  if tag=4052 then (quote s 636452863 2 2147483646 4 0 [(8191,17),(19423,17),(1048573,17)]) else 
  if tag=7434 then (quote s 0 4 2147483646 2 0 [(8191,9),(19423,31),(131071,5),(1048573,9),(198712831,50)]) else 
  if tag=13239 then (quote s 33554167 4 0 2 0 [(1663,37),(8191,9),(19423,14),(6152191,61)]) else 
  if tag=15939 then (quote s 98435053 4 2147483646 2 0 [(19423,9),(776221,58),(7995391,34),(33554167,6)]) else 
  if tag=5950 then (quote s 49217527 2 0 2 0 [(1663,26),(8191,6),(19423,10),(6152191,7)]) else 
  if tag=2956 then (quote s 99356287 2 0 2 0 [(19423,7),(776221,10),(7995391,25)]) else 
  if tag=9642 then (quote s 0 4 2147483646 2 0 [(19423,39),(33554167,25),(511705021,22)]) else none
private def state191 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,573763]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=364 then (quote s 63963007 12 2147483646 2 0 [(127,17),(1663,77),(8191,40),(19423,64),(131071,127),(573763,124)]) else 
  if tag=1547 then (quote s 63963007 4 0 2 0 [(127,9),(19423,11),(131071,58),(573763,56)]) else 
  if tag=3394 then (quote s 67108351 4 0 2 0 [(127,9),(1663,17),(8191,17),(19423,11),(573763,53),(63963007,31)]) else 
  if tag=3683 then (quote s 67108351 4 0 2 0 [(573763,67),(63963007,39)]) else 
  if tag=1890 then (quote s 73441663 2 0 2 0 [(127,7),(1663,12),(8191,12),(19423,7),(63963007,21),(67108351,5)]) else 
  if tag=2552 then (quote s 0 2 2147483646 16 0 [(8191,47),(19423,175),(63963007,58)]) else 
  if tag=575 then (quote s 108973063 4 2147483646 2 0 [(127,16),(19423,24),(63963007,64),(67108351,16)]) else 
  if tag=3416 then (quote s 0 4 0 2 0 [(127,72),(131071,9),(573763,37),(108973063,13)]) else 
  if tag=3467 then (quote s 536866807 2 2147483646 2 0 [(127,5),(8191,6),(19423,20),(63963007,7)]) else 
  if tag=811 then (quote s 315740287 2 2147483646 2 0 [(19423,16),(67108351,20)]) else 
  if tag=3223 then (quote s 0 4 2147483646 2 0 [(127,11),(8191,14),(19423,52),(63963007,17)]) else none
private def state192 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,2096893,4194271,16777183,33554167]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3477 then (quote s 99356671 2 0 2 0 [(127,9),(191,6),(751,8),(1663,9),(19423,8),(63963007,24)]) else 
  if tag=1610 then (quote s 127926013 2 0 2 0 [(127,9),(19423,11),(81314047,25)]) else 
  if tag=1675 then (quote s 0 4 2147483646 2 0 [(19423,40),(33554167,25),(63963007,14)]) else 
  if tag=918 then (quote s 127926013 2 2147483646 2 0 [(751,6),(19423,15),(33554167,10),(63963007,5)]) else 
  if tag=79 then (quote s 0 4 2147483646 2 0 [(127,38),(751,10),(19423,48),(2096893,14),(33554167,17)]) else 
  if tag=2845 then (quote s 0 2 2147483646 2 0 [(751,9),(33554167,16),(64600897,8)]) else 
  if tag=1577 then (quote s 0 4 2147483646 2 0 [(127,35),(751,9),(19423,44),(2096893,13),(33554167,16)]) else 
  if tag=3497 then (quote s 2147483647 2 0 2 0 [(751,8),(2096893,8),(99356671,25),(127926013,12)]) else none
private def state193 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447,2096893]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1741 then (quote s 6758431 2 0 2 0 [(127,5),(1663,6),(131071,5),(499711,8),(524287,19)]) else 
  if tag=557 then (quote s 16777183 12 2147483646 16 0 [(127,771),(191,429),(751,35),(19423,171),(131071,1128),(499711,1483),(2096893,52)]) else 
  if tag=2743 then (quote s 16777183 12 0 2 0 [(127,40),(191,55),(751,12),(1663,90),(19423,27),(499711,115),(2096893,5),(4194271,146)]) else 
  if tag=1017 then (quote s 16777183 2 0 2 0 [(127,7),(191,5),(1663,10),(131071,10),(499711,13),(6152191,17)]) else 
  if tag=2636 then (quote s 49217527 4 0 2 0 [(19423,5),(131071,42),(499711,70),(6152191,15)]) else 
  if tag=3749 then (quote s 63963007 2 0 2 0 [(127,11),(191,17),(1663,14),(19423,8)]) else 
  if tag=150 then (quote s 33292033 12 0 2 0 [(127,36),(191,53),(1663,81),(19423,26),(131071,62),(499711,103),(6152191,134)]) else 
  if tag=274 then (quote s 63963007 4 0 2 0 [(19423,7),(131071,58),(49217527,40)]) else 
  if tag=1138 then (quote s 0 12 0 2 0 [(191,46),(1663,90),(19423,19),(499711,115),(6152191,150)]) else 
  if tag=3092 then (quote s 127926013 2 2147483646 2 0 [(127,18),(751,5),(19423,23),(2096893,7),(63963007,5)]) else 
  if tag=3735 then (quote s 315740287 2 2147483646 2 0 [(127,7),(751,5),(19423,12),(2096893,7),(67108351,15)]) else 
  if tag=2631 then (quote s 0 4 0 2 0 [(127,29),(191,25),(19423,10),(499711,83)]) else 
  if tag=1875 then (quote s 0 4 0 4 0 [(127,55),(191,77),(751,17),(1663,69),(19423,37),(63963007,54)]) else 
  if tag=2195 then (quote s 67108351 4 2147483646 2 0 [(19423,9),(49217527,57),(63963007,47)]) else 
  if tag=2799 then (quote s 532610821 12 2147483646 2 0 [(127,48),(191,28),(751,64),(19423,172),(131071,6),(2096893,13),(127926013,7)]) else 
  if tag=793 then (quote s 98435053 4 2147483646 2 0 [(19423,15),(63963007,79),(67108351,19)]) else 
  if tag=2820 then (quote s 636452863 2 2147483646 256 0 [(191,649),(751,1787),(19423,649)]) else 
  if tag=2409 then (quote s 127926013 2 2147483646 2 0 [(19423,15),(63963007,5),(67108351,18)]) else none
private def state194 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048447]
private def pick194 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3745 then (quote s 4194271 2 0 16 0 [(127,122),(751,167),(1663,122),(524287,66)]) else 
  if tag=1537 then (quote s 40656991 4 0 2 0 [(127,7),(19423,8),(131071,42),(499711,69),(1270531,7)]) else 
  if tag=4071 then (quote s 4194271 2 0 2 0 [(751,32),(499711,5),(524287,13)]) else 
  if tag=2903 then (quote s 16777183 12 2147483646 2 0 [(19423,9),(131071,85),(499711,143),(6152191,186)]) else 
  if tag=2723 then (quote s 6152191 2 0 2 0 [(499711,9),(524287,22),(4194271,11)]) else 
  if tag=4042 then (quote s 315740287 2 2147483646 2 0 [(751,5),(19423,13),(1270531,20)]) else 
  if tag=651 then (quote s 6758431 2 0 2 0 [(1663,5),(499711,6),(524287,16),(4194271,8),(6152191,8)]) else 
  if tag=394 then (quote s 16777183 4 0 2 0 [(127,11),(191,11),(499711,34),(4194271,43),(6152191,44)]) else 
  if tag=975 then (quote s 0 2 0 2 0 [(499711,9),(524287,21),(4194271,11),(6152191,11)]) else 
  if tag=4002 then (quote s 63963007 2 0 2 0 [(131071,33),(6152191,12)]) else 
  if tag=3730 then (quote s 0 2 2147483646 2 0 [(751,6),(1270531,23)]) else 
  if tag=2823 then (quote s 33554167 12 2147483646 2 0 [(127,55),(191,46),(19423,19),(499711,157),(6152191,204)]) else 
  if tag=1198 then (quote s 67108351 2 0 2 0 [(19423,6),(6152191,17),(63963007,28)]) else 
  if tag=1007 then (quote s 0 4 2147483646 2 0 [(191,8),(751,20),(19423,54),(1048447,5)]) else 
  if tag=2622 then (quote s 49217527 4 0 2 0 [(127,25),(191,22),(19423,8),(499711,73),(6152191,15)]) else 
  if tag=1574 then (quote s 127926013 4 2147483646 2 0 [(19423,21),(6152191,68),(63963007,7),(67108351,27)]) else 
  if tag=932 then (quote s 315740287 2 2147483646 16 0 [(127,34),(751,49),(19423,132),(67108351,166)]) else 
  if tag=162 then (quote s 196870111 12 2147483646 2 0 [(191,18),(19423,131),(1048447,11),(6152191,6),(67108351,165),(127926013,6)]) else 
  if tag=133 then (quote s 0 4 2147483646 2 0 [(751,17),(67108351,56)]) else 
  if tag=2013 then (quote s 99356671 2 0 2 0 [(127,9),(19423,11),(63963007,32)]) else 
  if tag=3601 then (quote s 8588877823 4 0 2 0 [(1048447,13),(127926013,102),(196870111,27)]) else none
private def state195 : State := follow initial [191,607,751,1663,8191,19423,131071,499711,524287,1048573,1270531]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1033 then (quote s 49211527 4 0 2 0 [(127,7),(19423,8),(131071,42),(499711,69),(1270531,7)]) else 
  if tag=759 then (quote s 636452863 12 2147483646 2 0 [(1048573,31),(1270531,178),(63963007,38)]) else 
  if tag=2733 then (quote s 127926013 2 0 2 0 [(127,10),(19423,12),(1270531,11),(67108351,9)]) else 
  if tag=3314 then (quote s 636452863 4 2147483646 2 0 [(127,20),(19423,14),(1048573,18)]) else 
  if tag=424 then (quote s 315740287 2 2147483646 4 0 [(751,12),(8191,9),(19423,33),(1048573,9),(67108351,41)]) else 
  if tag=1051 then (quote s 315740287 2 2147483646 2 0 [(19423,11),(1270531,16),(67108351,13)]) else 
  if tag=1503 then (quote s 650511871 2 2147483646 2 0 [(1048573,7),(63963007,9)]) else 
  if tag=851 then (quote s 0 4 2147483646 2 0 [(751,17),(1048573,12),(67108351,55)]) else 
  if tag=980 then (quote s 0 2 2147483646 2 0 [(1270531,19),(67108351,15)]) else 
  if tag=996 then (quote s 1301023741 12 2147483646 2 0 [(1048573,57),(63963007,71),(650511871,42)]) else none
private def state196 : State := follow initial [191,607,751,1663,8191,19423,131071,499711]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2564 then (quote s 1048447 2 0 2 0 [(127,12),(191,12),(751,5),(1663,23),(131071,7)]) else 
  if tag=3785 then (quote s 1689607 2 0 2 0 [(127,8),(751,10),(1663,17),(131071,15)]) else 
  if tag=1807 then (quote s 1048447 4 0 2 0 [(127,37),(1663,50),(131071,22)]) else 
  if tag=1196 then (quote s 1270531 4 0 2 0 [(127,29),(751,12),(1663,40),(131071,18),(1048447,37)]) else 
  if tag=447 then (quote s 2096893 4 0 2 0 [(127,21),(1663,48),(131071,42),(499711,5)]) else 
  if tag=4089 then (quote s 2541061 2 0 2 0 [(751,16),(131071,24),(524287,7)]) else 
  if tag=175 then (quote s 0 4 0 2 0 [(751,15),(131071,22),(1048447,47),(1270531,36)]) else 
  if tag=2768 then (quote s 4194271 2 0 2 0 [(751,26),(524287,11)]) else 
  if tag=2726 then (quote s 0 12 2147483646 2 0 [(19423,9),(131071,85),(499711,143),(6152191,186)]) else 
  if tag=837 then (quote s 0 12 0 2 0 [(751,248),(8191,25),(499711,39),(524287,97),(4194271,49)]) else 
  if tag=1567 then (quote s 0 4 0 2 0 [(127,11),(191,11),(499711,34),(4194271,43),(6152191,44)]) else 
  if tag=2935 then (quote s 636452863 2 2147483646 2 0 [(191,5),(751,10),(8191,7),(19423,7),(1048573,7)]) else 
  if tag=2447 then (quote s 0 4 2147483646 2 0 [(191,12),(751,27),(1048573,19)]) else none
private def state197 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,54493183,67108351,255852511]
private def pick197 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3254 then (quote s 2147483647 2 0 2 0 [(127,22),(573763,14),(1048447,7)]) else 
  if tag=3953 then (quote s 261992970751 4 0 4 0 [(127,73),(19423,63),(573763,55),(1048447,23),(1048573,42),(54493183,20),(67108351,19)]) else 
  if tag=1988 then (quote s 2147483647 4 0 2 0 [(127,61),(573763,31),(1048447,17)]) else 
  if tag=3187 then (quote s 356614359967 2 0 2 0 [(127,13),(19423,8),(54493183,10),(67108351,9),(137422045183,12)]) else 
  if tag=2547 then (quote s 885841182847 12 0 2 0 [(127,72),(19423,99),(1048573,17),(54493183,31),(67108351,101),(137422045183,134)]) else 
  if tag=3348 then (quote s 356614359967 2 0 2 0 [(19423,6),(54493183,6),(67108351,15),(137422045183,20)]) else 
  if tag=2559 then (quote s 713228719933 4 0 2 0 [(127,31),(1048573,5),(54493183,31),(67108351,25),(137422045183,33)]) else none
private def state198 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,54493183]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=902 then (quote s 73441663 4 2147483646 2 0 [(127,19),(19423,30),(1048573,5),(7995391,61)]) else 
  if tag=3604 then (quote s 536866807 12 2147483646 2 0 [(127,62),(19423,161),(573763,25),(1048447,13),(1048573,43),(7995391,10)]) else 
  if tag=1812 then (quote s 315740287 2 2147483646 2 0 [(127,6),(19423,22),(1048573,6)]) else 
  if tag=623 then (quote s 1262961151 12 2147483646 2 0 [(127,47),(131071,10),(1048447,23),(1048573,78)]) else 
  if tag=105 then (quote s 636452863 12 2147483646 16 0 [(127,730),(19423,218),(573763,277),(1048447,150),(1048573,501),(7995391,117)]) else 
  if tag=343 then (quote s 2147483647 2 0 2 0 [(127,20),(131071,5),(1048447,10)]) else 
  if tag=1761 then (quote s 2147483647 2 0 2 0 [(127,18),(573763,11),(1048447,6)]) else 
  if tag=4053 then (quote s 2147483647 4 0 2 0 [(131071,5),(1048447,44),(1262961151,57)]) else 
  if tag=2368 then (quote s 2147483647 2 0 4 0 [(127,61),(131071,13),(1048447,30)]) else 
  if tag=1974 then (quote s 2147483647 2 0 2 0 [(127,21),(131071,5),(1048447,11)]) else 
  if tag=3184 then (quote s 2147483647 2 0 2 0 [(127,22),(573763,14),(1048447,7),(7995391,5)]) else 
  if tag=876 then (quote s 0 2 0 2 0 [(127,25),(573763,15),(1048447,7),(7995391,6)]) else 
  if tag=1995 then (quote s 0 4 0 2 0 [(131071,31),(1048447,18),(1023410041,69)]) else 
  if tag=1549 then (quote s 0 4 0 2 0 [(127,67),(573763,34),(1048447,19),(7995391,15)]) else none
private def state199 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,64600897,67108351,255852511,511705021]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10603 then (quote s 2147483647 2 0 2 0 [(127,21),(573763,13),(1048447,6)]) else 
  if tag=9665 then (quote s 32749121311 2 0 2 0 [(1048447,15),(1023410041,24)]) else 
  if tag=12577 then (quote s 2147483647 4 0 2 0 [(127,58),(573763,30),(1048447,16)]) else 
  if tag=1692 then (quote s 2147483647 4 0 2 0 [(127,57),(573763,30),(1048447,16)]) else 
  if tag=47 then (quote s 2147483647 2 0 2 0 [(127,20),(573763,13),(1048447,6)]) else 
  if tag=10416 then (quote s 0 2 0 2 0 [(1048447,11),(511705021,5),(2067228703,5)]) else 
  if tag=8393 then (quote s 2331772831 2 0 2 0 [(127,27),(1048447,13)]) else 
  if tag=16235 then (quote s 0 4 0 2 0 [(1048447,22),(1023410041,84),(2067228703,10)]) else none
private def state200 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391,67108351,73441663,255852511,511705021,536866807]
private def pick200 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1541 then (quote s 2147477503 4 2147483646 2 0 [(127,18),(1663,9),(1048447,9)]) else 
  if tag=819 then (quote s 2147483647 2 0 2 0 [(127,20),(1663,9),(1048447,10)]) else 
  if tag=3440 then (quote s 6920634367 2 0 2 0 [(1663,5),(1048447,37),(1023410041,10)]) else 
  if tag=3733 then (quote s 2147483647 4 0 2 0 [(127,59),(1663,28),(1048447,30)]) else 
  if tag=1852 then (quote s 2147483647 2 0 2 0 [(1048447,18),(1023410041,5),(1262961151,22)]) else 
  if tag=1840 then (quote s 0 4 0 2 0 [(1663,29),(1048447,27),(1048573,17),(1023410041,59)]) else 
  if tag=1106 then (quote s 0 2 0 2 0 [(1048447,20),(1023410041,5),(1262961151,25)]) else 
  if tag=176 then (quote s 20207378413 12 0 2 0 [(1663,75),(1048447,121),(1023410041,208)]) else 
  if tag=3344 then (quote s 55794155551 4 0 2 0 [(1663,5),(1048447,41),(1023410041,64)]) else none
private def state201 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,1048573,7995391]
private def pick201 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=453 then (quote s 67108351 4 0 2 0 [(127,11),(19423,15),(573763,75),(7995391,32)]) else 
  if tag=848 then (quote s 73441663 2 0 4 0 [(127,19),(19423,24),(7995391,52),(67108351,17)]) else 
  if tag=1405 then (quote s 255852511 2 2147483646 2 0 [(1048573,5),(64600897,6),(67108351,21)]) else 
  if tag=2965 then (quote s 315740287 2 2147483646 2 0 [(19423,15),(67108351,19)]) else 
  if tag=1741 then (quote s 511705021 4 2147483646 2 0 [(19423,55),(1048447,5),(1048573,15)]) else 
  if tag=2193 then (quote s 536866807 2 2147483646 2 0 [(127,7),(573763,7),(1048573,8),(64600897,10)]) else 
  if tag=1103 then (quote s 536866807 2 2147483646 2 0 [(127,6),(19423,24),(1048573,7)]) else 
  if tag=2011 then (quote s 1023410041 4 2147483646 2 0 [(127,11),(1048447,6),(1048573,19),(64600897,23)]) else 
  if tag=1711 then (quote s 1023410041 2 2147483646 2 0 [(127,9),(19423,8),(1048573,9)]) else 
  if tag=1546 then (quote s 636452863 2 2147483646 2 0 [(127,9),(19423,8),(1048573,9)]) else 
  if tag=1916 then (quote s 1023410041 12 2147483646 2 0 [(127,48),(1663,22),(1048447,24),(1048573,80)]) else 
  if tag=2657 then (quote s 0 12 2147483646 2 0 [(127,47),(1663,22),(1048447,23),(1048573,77)]) else 
  if tag=1675 then (quote s 2067228703 12 2147483646 2 0 [(127,43),(131071,9),(1048447,22),(1048573,71),(1023410041,6)]) else 
  if tag=265 then (quote s 1262961151 4 2147483646 2 0 [(127,14),(1663,7),(1048447,7),(1048573,23)]) else 
  if tag=2337 then (quote s 2147477503 4 2147483646 256 0 [(127,2132),(1048447,1060)]) else 
  if tag=2097 then (quote s 2147483647 2 0 2 0 [(127,19),(573763,12),(1048447,6)]) else 
  if tag=3866 then (quote s 8588877823 2 0 2 0 [(1663,11),(1048447,11),(1048573,6),(1023410041,22)]) else none
private def state202 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763,1048447,2096893]
private def pick202 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3701 then (quote s 6758431 2 0 2 0 [(61,32),(1663,6),(524287,10)]) else 
  if tag=775 then (quote s 7995391 2 0 2 0 [(61,9),(127,5),(131071,5),(524287,19),(573763,5)]) else 
  if tag=3868 then (quote s 7995391 2 0 2 0 [(61,10),(1663,8),(524287,16),(4194271,8)]) else 
  if tag=1750 then (quote s 31981567 4 0 2 0 [(61,16),(127,16),(19423,5),(573763,27),(4194271,59)]) else 
  if tag=2581 then (quote s 15990781 2 0 2 0 [(127,6),(131071,9),(524287,29),(573763,7)]) else 
  if tag=757 then (quote s 7995391 2 0 2 0 [(61,11),(524287,23),(573763,6),(4194271,12)]) else 
  if tag=571 then (quote s 15990781 2 0 2 0 [(1663,8),(524287,23),(573763,6),(4194271,12)]) else 
  if tag=2310 then (quote s 0 12 0 2 0 [(127,37),(19423,11),(131071,84),(524287,239),(573763,55)]) else 
  if tag=1970 then (quote s 0 4 0 2 0 [(1663,19),(19423,8),(524287,60),(573763,14),(4194271,30)]) else 
  if tag=2682 then (quote s 636452863 4 2147483646 2 0 [(61,27),(127,16),(19423,12),(33554167,34)]) else none
private def state203 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,573763]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1313 then (quote s 1048573 4 0 256 0 [(61,2473),(127,4924),(1663,6779),(131071,2947),(524287,786)]) else 
  if tag=4035 then (quote s 3405823 4 0 2 0 [(61,36),(127,21),(1663,22),(131071,43),(524287,12)]) else 
  if tag=1660 then (quote s 1689607 12 0 2 0 [(61,108),(127,59),(1663,145),(19423,5),(131071,128),(573763,8)]) else 
  if tag=653 then (quote s 7995391 12 0 2 0 [(61,145),(127,46),(1663,110),(19423,34),(131071,72),(573763,54)]) else 
  if tag=1493 then (quote s 4194271 4 0 2 0 [(61,69),(131071,6),(524287,22),(573763,5)]) else 
  if tag=2725 then (quote s 0 4 0 2 0 [(61,49),(131071,58),(524287,16)]) else 
  if tag=3316 then (quote s 31981567 12 2147483646 2 0 [(61,41),(19423,18),(131071,164),(573763,160),(1689607,9)]) else 
  if tag=2183 then (quote s 7995391 2 0 2 0 [(61,10),(524287,20),(573763,5),(4194271,10)]) else 
  if tag=3119 then (quote s 15990781 12 0 2 0 [(19423,6),(524287,212),(573763,49),(4194271,106),(7995391,21)]) else none
private def state204 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,4194271,6152191,7995391,15990781,33554167,49217527,650511871]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1552 then (quote s 2147477503 12 2147483646 2 0 [(127,53),(33554167,11),(49217527,9),(650511871,64)]) else 
  if tag=1632 then (quote s 2147483647 2 0 2 0 [(127,22),(1301023741,13)]) else 
  if tag=1528 then (quote s 2147483647 2 0 2 0 [(127,17),(650511871,21)]) else 
  if tag=587 then (quote s 2147483647 4 0 2 0 [(127,70),(49217527,12),(1301023741,43)]) else none
private def state205 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531,2096893,4194271,6152191,7995391,15990781,33554167,49217527]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=764 then (quote s 1073733343 4 2147483646 2 0 [(127,22),(19423,15),(1048573,19),(1270531,7)]) else 
  if tag=1848 then (quote s 1262961151 4 2147483646 2 0 [(127,15),(1048573,25),(1270531,9)]) else 
  if tag=4044 then (quote s 2147483647 2 0 2 0 [(127,20),(33554167,5),(650511871,24)]) else none
private def state206 : State := follow initial [191,607,751,1663,8191,19423,131071,524287,1048447,1048573,1270531]
private def pick206 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4096 then (quote s 2541061 4 0 2 0 [(61,36),(127,5),(751,30),(131071,43),(1270531,5)]) else 
  if tag=4189 then (quote s 4194271 4 0 2 0 [(61,63),(127,7),(751,51),(131071,6),(1270531,7)]) else 
  if tag=9695 then (quote s 4194271 4 0 2 0 [(61,56),(127,7),(751,45),(131071,5)]) else 
  if tag=16062 then (quote s 7995391 2 0 2 0 [(61,16),(127,9),(751,8),(131071,8)]) else 
  if tag=15668 then (quote s 6152191 12 0 2 0 [(61,297),(127,30),(751,25),(1270531,34),(4194271,48)]) else 
  if tag=90 then (quote s 6152191 4 0 2 0 [(61,83),(127,9),(751,9),(4194271,14)]) else 
  if tag=11250 then (quote s 315740287 2 2147483646 2 0 [(61,10),(127,8),(751,6),(19423,15),(1048573,7),(2096893,8)]) else 
  if tag=9538 then (quote s 49217527 2 0 2 0 [(61,10),(127,10),(131071,18),(6152191,6)]) else 
  if tag=8378 then (quote s 7995391 2 0 2 0 [(61,13),(1270531,10),(4194271,14),(6152191,14)]) else 
  if tag=3009 then (quote s 7995391 2 0 2 0 [(61,9),(4194271,10),(6152191,10)]) else 
  if tag=4026 then (quote s 33554167 4 0 2 0 [(127,5),(19423,5),(1270531,39),(6152191,56),(7995391,11)]) else 
  if tag=2161 then (quote s 49217527 2 0 2 0 [(127,5),(19423,5),(131071,27),(6152191,10)]) else 
  if tag=1412 then (quote s 0 4 0 2 0 [(61,27),(127,25),(19423,8),(131071,45),(49217527,31)]) else 
  if tag=8876 then (quote s 0 2 2147483646 2 0 [(61,13),(751,7),(1048573,9)]) else 
  if tag=14492 then (quote s 40656991 12 2147483646 16 0 [(127,194),(19423,253),(1048573,37),(1270531,217),(2096893,76),(6152191,2862)]) else 
  if tag=14690 then (quote s 40656991 2 0 2 0 [(6152191,38),(7995391,8)]) else 
  if tag=887 then (quote s 49217527 2 0 2 0 [(127,10),(19423,12),(1270531,10),(6152191,21),(33554167,5)]) else 
  if tag=3314 then (quote s 0 12 2147483646 2 0 [(127,21),(19423,28),(1048573,5),(2096893,9),(6152191,312),(7995391,60),(33554167,10)]) else 
  if tag=10944 then (quote s 98435053 2 0 2 0 [(127,11),(19423,15),(2096893,5),(67108351,10)]) else 
  if tag=12033 then (quote s 315740287 2 2147483646 2 0 [(127,10),(19423,17),(1048573,5),(2096893,10)]) else 
  if tag=16052 then (quote s 315740287 4 2147483646 2 0 [(127,19),(19423,31),(1048573,9),(2096893,15),(67108351,39)]) else none
private def state207 : State := follow initial [191,607,751,1663,8191,19423,155383,262111,524287,1048573]
private def pick207 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2571 then (quote s 7995391 2 0 2 0 [(61,20),(127,7),(191,5),(751,7),(1663,13)]) else 
  if tag=3258 then (quote s 49217527 12 2147483646 2 0 [(61,44),(127,88),(191,106),(1663,153),(155383,27),(1048573,6),(6152191,40)]) else 
  if tag=3244 then (quote s 15990781 2 0 2 0 [(127,8),(191,11),(1663,18),(7995391,6)]) else 
  if tag=3264 then (quote s 81314047 2 0 2 0 [(127,13),(191,16),(155383,8),(49217527,18)]) else 
  if tag=2846 then (quote s 81314047 2 0 2 0 [(191,10),(155383,10),(49217527,23)]) else 
  if tag=2911 then (quote s 2147483647 2 0 2 0 [(127,10),(155383,8),(81314047,15)]) else none
private def state208 : State := follow initial [191,607,751,1663,8191,19423,155383,262111]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3527 then (quote s 3405823 12 0 4 0 [(61,367),(751,298),(1663,55),(388111,15)]) else 
  if tag=3960 then (quote s 1689607 2 0 2 0 [(127,10),(751,14),(1663,22)]) else 
  if tag=2430 then (quote s 1689607 4 0 2 0 [(61,31),(127,18),(751,25),(1663,41)]) else 
  if tag=1464 then (quote s 1689607 4 0 2 0 [(61,34),(127,20),(751,28),(1663,45),(524287,11)]) else 
  if tag=2975 then (quote s 0 4 0 16 0 [(751,667),(499711,103),(1270531,93)]) else 
  if tag=1720 then (quote s 7995391 2 0 2 0 [(61,8),(127,5),(751,5),(524287,15),(1270531,5)]) else 
  if tag=563 then (quote s 0 12 0 2 0 [(61,180),(751,146),(524287,58)]) else 
  if tag=2743 then (quote s 7995391 2 0 2 0 [(61,10),(1270531,8),(6152191,11)]) else 
  if tag=551 then (quote s 7995391 4 0 2 0 [(61,22),(127,7),(524287,47),(1270531,17),(6152191,25)]) else 
  if tag=3700 then (quote s 31981567 4 0 2 0 [(388111,20),(6152191,77)]) else 
  if tag=3426 then (quote s 15990781 2 0 2 0 [(1270531,16),(6152191,23),(7995391,5)]) else 
  if tag=821 then (quote s 16777183 2 0 2 0 [(1270531,18),(6152191,25),(7995391,5)]) else 
  if tag=761 then (quote s 40656991 12 2147483646 2 0 [(1270531,23),(6152191,299),(7995391,58)]) else 
  if tag=839 then (quote s 2147483647 4 0 2 0 [(127,56),(155383,44),(40656991,5)]) else none
private def state209 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048447,7995391]
private def pick209 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3251 then (quote s 16777183 4 0 2 0 [(751,8),(1663,55),(776221,30),(7995391,18)]) else 
  if tag=3836 then (quote s 397425151 2 2147483646 2 0 [(751,11),(1663,5),(155383,5)]) else 
  if tag=878 then (quote s 2147483647 2 0 2 0 [(1663,8),(155383,13),(524287,8),(1048447,9)]) else 
  if tag=1202 then (quote s 2147483647 2 0 2 0 [(155383,10),(1048447,7),(7995391,5),(397425151,26)]) else 
  if tag=3486 then (quote s 0 4 0 2 0 [(155383,27),(7995391,14),(397425151,69),(1574767393,12)]) else 
  if tag=68 then (quote s 0 12 0 2 0 [(1663,7),(155383,89),(1048447,57),(7995391,45),(397425151,228)]) else 
  if tag=2428 then (quote s 3179401207 2 0 2 0 [(1048447,14),(7995391,11),(397425151,14)]) else none
private def state210 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221,1048573,6152191]
private def pick210 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=729 then (quote s 99356287 4 2147483646 2 0 [(61,7),(1663,31),(8191,31),(776221,17),(1048573,6),(6152191,34)]) else 
  if tag=3557 then (quote s 397425151 2 2147483646 2 0 [(61,15),(1048573,10)]) else 
  if tag=2075 then (quote s 196870111 4 2147483646 2 0 [(61,22),(776221,52),(1048573,15)]) else 
  if tag=1206 then (quote s 2046820351 2 2147483646 256 0 [(61,599),(8191,599),(155383,602),(1048573,1284)]) else 
  if tag=1182 then (quote s 2046820351 2 2147483646 16 0 [(61,33),(1663,38),(8191,33),(155383,38),(1048573,70),(397425151,84)]) else 
  if tag=3480 then (quote s 3179401207 2 0 16 0 [(61,114),(8191,114),(155383,114),(397425151,73)]) else 
  if tag=3266 then (quote s 0 12 2147483646 2 0 [(1663,20),(155383,44),(1048573,59),(397425151,71)]) else none
private def state211 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,776221]
private def pick211 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2408 then (quote s 1048573 4 0 2 0 [(61,32),(751,26),(1663,43),(524287,11)]) else 
  if tag=3837 then (quote s 12984703 4 0 2 0 [(61,28),(751,5),(1663,19),(524287,61),(776221,11)]) else 
  if tag=270 then (quote s 7995391 2 0 2 0 [(61,19),(751,8),(1663,15),(8191,8),(776221,6)]) else 
  if tag=946 then (quote s 54493183 4 2147483646 2 0 [(61,6),(776221,72),(6152191,34)]) else 
  if tag=952 then (quote s 49211527 4 0 2 0 [(751,8),(1663,55),(8191,11),(776221,30),(7995391,18)]) else 
  if tag=1974 then (quote s 196870111 2 2147483646 2 0 [(61,9),(776221,26)]) else 
  if tag=1517 then (quote s 2046820351 2 2147483646 2 0 [(1663,5),(155383,5),(397425151,11)]) else 
  if tag=1703 then (quote s 2147483647 12 0 2 0 [(61,5),(155383,94),(1048447,60),(196870111,8),(397425151,241)]) else 
  if tag=2391 then (quote s 0 4 2147483646 2 0 [(1663,9),(155383,13),(524287,6),(1048447,6),(397425151,25)]) else 
  if tag=1783 then (quote s 3179401207 12 0 2 0 [(155383,166),(1048447,105),(196870111,14),(397425151,106)]) else 
  if tag=3699 then (quote s 3179401207 12 0 2 0 [(61,9),(155383,178),(1048447,113),(196870111,15),(397425151,114)]) else none
private def state212 : State := follow initial [191,607,751,1663,8191,19423,155383,388111,524287,1048447,1048573]
private def pick212 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2958 then (quote s 0 12 0 2 0 [(61,299),(1663,45),(388111,13),(6152191,49)]) else 
  if tag=1697 then (quote s 49217527 4 0 4 0 [(61,11),(1663,178),(1048573,9),(3104887,11),(6152191,47)]) else 
  if tag=187 then (quote s 31981567 4 0 2 0 [(388111,22),(6152191,86)]) else 
  if tag=2068 then (quote s 159860863 4 2147483646 2 0 [(751,7),(388111,91),(1048573,5)]) else 
  if tag=971 then (quote s 0 12 2147483646 2 0 [(1663,24),(155383,52),(1048447,21),(1048573,70)]) else 
  if tag=551 then (quote s 198712831 2 2147483646 2 0 [(388111,20),(1048573,6)]) else none
private def state213 : State := follow initial [191,607,751,1663,8191,19423,155383,388111]
private def pick213 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=13478 then (quote s 776221 2 0 2 0 [(1663,5),(8191,29),(388111,10)]) else 
  if tag=7565 then (quote s 1048447 2 0 2 0 [(751,6),(1663,10),(388111,18)]) else 
  if tag=2692 then (quote s 1048573 2 0 2 0 [(61,8),(751,7),(1663,10),(388111,20)]) else 
  if tag=14292 then (quote s 3405823 4 0 2 0 [(751,68),(1663,9),(8191,7),(499711,11),(524287,27)]) else 
  if tag=1546 then (quote s 2096893 12 0 2 0 [(751,57),(1663,94),(388111,179),(499711,9)]) else 
  if tag=5786 then (quote s 3104887 2 0 2 0 [(61,13),(751,10),(1663,17)]) else 
  if tag=977 then (quote s 3104887 2 0 2 0 [(61,13),(751,10),(1663,17)]) else 
  if tag=1068 then (quote s 0 2 0 2 0 [(61,8),(751,7),(1663,11),(1048447,20)]) else 
  if tag=14749 then (quote s 0 4 0 2 0 [(751,5),(1663,33),(499711,42),(776221,18)]) else 
  if tag=13531 then (quote s 16777183 12 0 2 0 [(751,80),(1663,98),(8191,83),(499711,125)]) else 
  if tag=2486 then (quote s 3104887 12 0 2 0 [(61,108),(751,88),(1663,145),(388111,5),(524287,35)]) else 
  if tag=13673 then (quote s 0 12 0 2 0 [(61,94),(751,76),(1663,126),(524287,30),(3104887,69)]) else 
  if tag=8257 then (quote s 0 4 0 2 0 [(61,32),(751,26),(1663,42),(3104887,23)]) else 
  if tag=9465 then (quote s 3405823 4 0 2 0 [(751,45),(1663,6),(499711,7),(3104887,41)]) else 
  if tag=5501 then (quote s 6152191 4 0 2 0 [(61,54),(1663,8),(524287,17),(3104887,40)]) else 
  if tag=7548 then (quote s 6209773 4 0 2 0 [(61,70),(1663,11),(524287,23),(6152191,12)]) else 
  if tag=6417 then (quote s 7995391 4 0 2 0 [(61,24),(524287,52),(6152191,27)]) else 
  if tag=1779 then (quote s 7995391 2 0 2 0 [(61,10),(1663,8),(524287,17),(6152191,9)]) else 
  if tag=14479 then (quote s 15990781 2 0 2 0 [(1663,8),(524287,25),(6152191,13)]) else 
  if tag=6190 then (quote s 0 12 0 2 0 [(1663,64),(524287,205),(6152191,105)]) else none
private def state214 : State := follow initial [191,607,751,1663,8191,19423,155383,499711,524287,573763]
private def pick214 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=224 then (quote s 2331772831 2 0 2 0 [(127,19),(155383,15),(1048447,10)]) else 
  if tag=787 then (quote s 2147483647 4 0 256 0 [(127,7892),(155383,3418),(573763,4049)]) else 
  if tag=2851 then (quote s 0 4 2147483646 4 0 [(127,27),(155383,22),(1048573,46)]) else 
  if tag=4058 then (quote s 4261412863 2 0 2 0 [(155383,27),(1048447,17)]) else none
private def state215 : State := follow initial [191,607,751,1663,8191,19423,155383]
private def pick215 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=145 then (quote s 524287 4 0 2 0 [(61,6),(127,11),(191,28),(751,21),(1663,22),(8191,40)]) else 
  if tag=3809 then (quote s 573763 4 0 2 0 [(127,15),(191,16),(751,6),(1663,32),(8191,56)]) else 
  if tag=2326 then (quote s 1048447 2 0 2 0 [(127,9),(191,10),(1663,16),(524287,21)]) else 
  if tag=972 then (quote s 1048447 4 0 2 0 [(61,12),(127,22),(1663,31),(524287,57)]) else 
  if tag=555 then (quote s 1048573 2 0 16 0 [(61,40),(127,83),(191,89),(751,33),(1663,161),(1048447,101)]) else 
  if tag=2018 then (quote s 1689607 2 0 2 0 [(127,6),(751,8),(1663,14),(1048447,25)]) else 
  if tag=3065 then (quote s 1689607 2 0 2 0 [(61,8),(127,5),(1663,11),(1048447,20)]) else 
  if tag=2996 then (quote s 1270531 2 0 4 0 [(61,13),(127,26),(751,11),(1663,36),(1048447,33)]) else 
  if tag=709 then (quote s 2096893 2 0 2 0 [(127,11),(751,15),(1663,25)]) else 
  if tag=3529 then (quote s 2096893 2 0 2 0 [(61,14),(127,8),(1663,18)]) else 
  if tag=2684 then (quote s 2096893 2 0 2 0 [(751,12),(524287,5),(1270531,28)]) else 
  if tag=411 then (quote s 0 2 0 2 0 [(61,8),(751,7),(1048447,20),(1270531,16)]) else 
  if tag=3784 then (quote s 0 4 0 2 0 [(751,74),(499711,12),(524287,29)]) else 
  if tag=3017 then (quote s 0 4 0 2 0 [(127,5),(191,5),(751,99),(499711,16)]) else 
  if tag=1880 then (quote s 0 2 0 256 0 [(499711,1921),(1270531,1727),(6152191,2496)]) else 
  if tag=1457 then (quote s 0 2 2147483646 2 0 [(751,7),(1048573,5),(63963007,7)]) else none
private def state216 : State := follow initial [191,607,751,1663,8191,19423,262111,388111,499711,524221,524287,1048573,6152191]
private def pick216 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3639 then (quote s 64600897 4 2147483646 2 0 [(19423,11),(388111,54),(6152191,34)]) else 
  if tag=2108 then (quote s 198712831 4 2147483646 2 0 [(19423,41),(388111,35),(1048573,11)]) else 
  if tag=117 then (quote s 198712831 2 2147483646 2 0 [(19423,16),(388111,14),(1048573,5)]) else 
  if tag=2323 then (quote s 636452863 2 2147483646 2 0 [(388111,19),(1048573,6),(63963007,8)]) else 
  if tag=1181 then (quote s 397425661 2 2147483646 4 0 [(19423,43),(1048573,12),(63963007,15)]) else 
  if tag=294 then (quote s 198712831 2 2147483646 2 0 [(388111,17),(1048573,6),(64600897,7)]) else 
  if tag=2551 then (quote s 0 12 2147483646 2 0 [(1048573,30),(6152191,6),(64600897,37),(198712831,180)]) else 
  if tag=1868 then (quote s 636452863 4 2147483646 2 0 [(1048573,19),(63963007,24)]) else 
  if tag=135 then (quote s 0 12 2147483646 2 0 [(388111,146),(1048573,46),(63963007,57)]) else none
private def state217 : State := follow initial [191,607,751,1663,8191,19423]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%65521
  if tag=6798 then (quote s 573763 4 0 2 0 [(61,7),(127,14),(191,15),(751,6),(1663,30),(8191,54),(131071,9)]) else 
  if tag=45970 then (quote s 0 2 0 2 0 [(127,5),(191,9),(751,8),(1663,6),(8191,14),(524287,9)]) else 
  if tag=52504 then (quote s 1689607 2 0 2 0 [(61,11),(127,7),(751,9),(1663,15),(131071,13)]) else 
  if tag=22710 then (quote s 1048573 2 0 2 0 [(61,6),(127,12),(191,13),(751,5),(1663,24),(131071,7)]) else 
  if tag=41265 then (quote s 0 12 0 2 0 [(61,28),(127,54),(1663,75),(8191,208),(131071,33)]) else 
  if tag=16932 then (quote s 524287 2 0 2 0 [(191,9),(1663,9),(8191,20)]) else 
  if tag=43417 then (quote s 0 4 0 2 0 [(61,6),(191,17),(1663,21),(8191,45),(524287,30)]) else 
  if tag=61812 then (quote s 0 2 0 2 0 [(127,7),(191,14),(751,11),(1663,10),(524287,14)]) else 
  if tag=28849 then (quote s 0 2 0 2 0 [(8191,16),(388111,14),(524287,11)]) else 
  if tag=52070 then (quote s 0 2 0 2 0 [(127,6),(191,11),(751,9),(1663,8),(8191,17),(524287,11)]) else 
  if tag=298 then (quote s 7995391 12 0 2 0 [(61,131),(127,42),(1663,99),(19423,30),(131071,65),(573763,48)]) else 
  if tag=46709 then (quote s 2541061 4 0 2 0 [(61,33),(751,27),(131071,39)]) else 
  if tag=49278 then (quote s 1048447 4 0 2 0 [(191,24),(1663,31),(524287,44)]) else 
  if tag=58192 then (quote s 0 2 0 2 0 [(1663,5),(388111,23),(524287,19)]) else 
  if tag=16314 then (quote s 0 2 0 2 0 [(61,14),(751,12),(131071,17)]) else 
  if tag=29949 then (quote s 0 12 0 2 0 [(127,43),(191,111),(751,88),(1663,95),(524287,109)]) else 
  if tag=65507 then (quote s 0 12 0 2 0 [(61,21),(127,42),(191,109),(751,87),(1663,93),(524287,107)]) else 
  if tag=31012 then (quote s 1689607 2 0 2 0 [(61,8),(127,5),(751,7),(1663,11),(131071,10),(1048447,20)]) else 
  if tag=9548 then (quote s 1270531 2 0 2 0 [(61,8),(127,16),(751,7),(1663,22),(131071,10)]) else 
  if tag=35656 then (quote s 0 4 0 2 0 [(751,5),(1663,8),(8191,41),(388111,34),(524287,27)]) else 
  if tag=56061 then (quote s 7995391 2 0 2 0 [(61,15),(1663,12),(4194271,12)]) else 
  if tag=15819 then (quote s 3405823 4 0 2 0 [(61,76),(1663,12),(524287,24)]) else 
  if tag=50511 then (quote s 524287 4 0 2 0 [(751,9),(1663,15),(388111,68)]) else 
  if tag=45418 then (quote s 776221 4 0 2 0 [(751,10),(1663,16),(388111,31),(524287,61)]) else 
  if tag=4689 then (quote s 776221 4 0 2 0 [(61,12),(751,10),(1663,16),(388111,30),(524287,59)]) else 
  if tag=14793 then (quote s 573763 12 0 4 0 [(127,129),(191,119),(751,53),(1663,288),(499711,9),(524287,329)]) else 
  if tag=31615 then (quote s 1048573 4 0 2 0 [(191,30),(1663,41),(1048447,29)]) else 
  if tag=11492 then (quote s 2096893 2 0 2 0 [(61,12),(127,7),(751,10),(1663,16),(131071,14)]) else 
  if tag=64333 then (quote s 0 12 0 2 0 [(61,58),(127,7),(751,48),(131071,69),(524287,19),(1048447,148),(1270531,114)]) else 
  if tag=13401 then (quote s 0 2 0 2 0 [(61,10),(751,8),(131071,12),(1270531,19)]) else 
  if tag=44043 then (quote s 4194271 4 0 2 0 [(61,50),(127,6),(751,41)]) else 
  if tag=31290 then (quote s 0 2 0 2 0 [(61,9),(751,8),(131071,11),(1048447,23)]) else 
  if tag=60725 then (quote s 15990781 4 0 2 0 [(191,14),(1663,31),(8191,8),(19423,7),(4194271,50),(7995391,10)]) else 
  if tag=48398 then (quote s 3104887 2 0 2 0 [(751,13),(1663,22),(524287,6)]) else 
  if tag=8719 then (quote s 1048573 2 0 2 0 [(61,10),(751,8),(1663,14)]) else 
  if tag=11857 then (quote s 2096893 2 0 2 0 [(61,16),(751,13),(131071,19)]) else 
  if tag=49934 then (quote s 0 4 0 16 0 [(61,247),(127,142),(751,201),(1663,331),(131071,294)]) else 
  if tag=8278 then (quote s 6152191 2 0 4 0 [(61,74),(127,9),(751,9),(4194271,12)]) else 
  if tag=35252 then (quote s 0 12 0 2 0 [(61,120),(751,98),(1663,161),(19423,5),(776221,7)]) else 
  if tag=4198 then (quote s 3405823 2 0 2 0 [(751,18),(524287,7),(3104887,17)]) else 
  if tag=65078 then (quote s 0 12 0 2 0 [(61,144),(751,117),(131071,171)]) else 
  if tag=45460 then (quote s 0 12 0 2 0 [(751,167),(499711,26),(524287,66),(3104887,151)]) else 
  if tag=51335 then (quote s 636452863 2 2147483646 256 0 [(8191,903),(19423,903),(33554167,2140)]) else 
  if tag=12586 then (quote s 636452863 2 2147483646 4 0 [(8191,13),(19423,13),(33554167,31)]) else none
private def state218 : State := follow initial [191,607,751,1663,8191]
private def pick218 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3168 then (quote s 131071 2 524286 2 0 [(127,8),(191,6),(751,6),(8191,17)]) else 
  if tag=2171 then (quote s 190753 4 524286 2 0 [(127,14),(191,20),(607,7),(751,7),(1663,5),(8191,49)]) else 
  if tag=718 then (quote s 3104887 2 0 2 0 [(61,14),(751,11),(1663,18)]) else 
  if tag=717 then (quote s 1689607 2 0 2 0 [(61,10),(127,6),(751,8),(1663,14)]) else 
  if tag=3177 then (quote s 1689607 2 0 4 0 [(127,12),(191,28),(607,28),(751,17),(1663,27)]) else 
  if tag=3928 then (quote s 1689607 4 0 4 0 [(61,43),(127,26),(191,58),(607,58),(751,35),(1663,58),(16381,11),(524287,14)]) else 
  if tag=3528 then (quote s 9943873 2 0 2 0 [(191,7),(1663,13),(6152191,21)]) else 
  if tag=3209 then (quote s 0 12 524286 2 0 [(191,33),(607,23),(1663,18),(8191,166),(131071,7)]) else 
  if tag=1752 then (quote s 2541061 2 0 2 0 [(61,17),(751,14),(524287,6)]) else 
  if tag=1354 then (quote s 1854991 2 0 2 0 [(61,14),(191,8),(607,8),(751,12),(524287,5)]) else 
  if tag=3207 then (quote s 3405823 4 0 2 0 [(61,36),(607,5),(751,30),(1663,6),(16381,9),(3104887,27)]) else 
  if tag=643 then (quote s 0 4 0 4 0 [(61,86),(751,70),(16381,21),(524287,28),(1854991,27)]) else 
  if tag=3237 then (quote s 0 4 0 16 0 [(61,410),(127,42),(607,41),(751,333),(16381,98),(524287,131)]) else 
  if tag=979 then (quote s 6152191 4 0 4 0 [(61,107),(607,11),(16381,26),(3104887,79)]) else 
  if tag=2234 then (quote s 6209773 4 0 2 0 [(61,74),(607,7),(16381,18),(6152191,12)]) else 
  if tag=2867 then (quote s 7995391 2 0 2 0 [(61,10),(607,6),(16381,14),(6152191,10)]) else 
  if tag=892 then (quote s 15990781 4 0 2 0 [(607,6),(16381,53),(6152191,35),(7995391,7)]) else none
private def state219 : State := follow initial [191,607,751,1951,6007]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1544 then (quote s 4194271 2 0 2 0 [(127,6),(607,6),(1951,6),(6007,6),(9931,19)]) else 
  if tag=1920 then (quote s 0 2 524286 2 0 [(127,8),(191,8),(15607,8)]) else 
  if tag=2393 then (quote s 4194271 2 0 4 0 [(607,17),(6007,17),(9931,53)]) else 
  if tag=1638 then (quote s 0 12 0 256 0 [(127,6767),(607,5108),(1951,5880),(6007,7463),(9931,19719),(4194271,3188)]) else 
  if tag=918 then (quote s 0 12 2147483646 2 0 [(127,52),(607,59),(1951,68),(131071,162),(1271167,8)]) else 
  if tag=628 then (quote s 7292497 4 0 16 0 [(127,119),(607,40),(6007,219),(4194271,246),(5084671,304)]) else 
  if tag=3098 then (quote s 255721471 2 2147483646 2 0 [(607,9),(1951,6),(1271167,5),(67108351,17)]) else none
private def state220 : State := follow initial [191,607,751,1951,8191,9931,19423,1048447]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15977 then (quote s 315740287 2 2147483646 4 0 [(9931,49),(19423,24)]) else 
  if tag=13095 then (quote s 40677367 4 0 2 0 [(127,7),(1951,16),(19423,7),(6152191,81)]) else 
  if tag=3267 then (quote s 49217527 12 2147483646 2 0 [(127,24),(1951,76),(19423,38),(6152191,62),(40677367,158)]) else 
  if tag=8906 then (quote s 98435053 4 2147483646 2 0 [(127,17),(1951,52),(19423,26)]) else 
  if tag=9893 then (quote s 2147483647 2 0 2 0 [(127,19),(1048447,10)]) else 
  if tag=10500 then (quote s 2147483647 2 0 2 0 [(127,15),(1048447,8),(81354733,6)]) else 
  if tag=14402 then (quote s 2147483647 4 0 2 0 [(1048447,30),(81354733,25),(1262961151,39)]) else 
  if tag=8355 then (quote s 0 2 0 16 0 [(127,200),(1048447,99),(49217527,34),(81354733,82)]) else 
  if tag=4554 then (quote s 0 2 0 2 0 [(127,18),(1048447,9),(81354733,8)]) else none
private def state221 : State := follow initial [191,607,751,1951,8191,15607,16381,63127,131071]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1871 then (quote s 524287 12 0 2 0 [(751,33),(16381,10),(131071,48),(388111,259)]) else 
  if tag=237 then (quote s 573763 2 0 2 0 [(751,6),(131071,8),(524287,34)]) else 
  if tag=812 then (quote s 4194271 4 0 2 0 [(751,68),(16381,20),(131071,7),(499423,6)]) else 
  if tag=318 then (quote s 4194271 4 0 2 0 [(751,61),(16381,18),(131071,6),(524287,24)]) else 
  if tag=1877 then (quote s 1048573 2 0 2 0 [(751,16),(16381,5),(131071,23),(524287,7)]) else 
  if tag=3355 then (quote s 33548287 2 0 2 0 [(127,10),(191,8),(16381,6),(131071,15),(499423,14)]) else 
  if tag=454 then (quote s 6152191 4 0 2 0 [(16381,36),(388111,6),(524287,48),(4194271,24)]) else 
  if tag=1012 then (quote s 33548287 2 0 2 0 [(127,6),(16381,6),(573763,11),(4194271,24)]) else 
  if tag=2863 then (quote s 33554167 4 0 2 0 [(388111,19),(6152191,74)]) else 
  if tag=3054 then (quote s 0 4 0 2 0 [(127,23),(191,23),(131071,42),(499423,40)]) else none
private def state222 : State := follow initial [191,607,751,1951,8191,15607,19423,39727,131071,499423,524287,1048447,4194271,16777183,33554167]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3608 then (quote s 1574961151 4 2147483646 2 0 [(127,16),(751,10),(499423,10),(1048447,8)]) else 
  if tag=1806 then (quote s 2147483647 2 0 2 0 [(127,16),(751,10),(499423,10),(1048447,8)]) else 
  if tag=2877 then (quote s 2147483647 2 0 2 0 [(127,11),(751,7),(499423,7),(1048447,6)]) else 
  if tag=419 then (quote s 2147483647 2 0 2 0 [(127,25),(1048447,13),(33554167,7)]) else 
  if tag=3555 then (quote s 0 4 0 2 0 [(127,47),(751,29),(499423,29),(1048447,24),(33554167,12)]) else 
  if tag=3331 then (quote s 0 4 0 2 0 [(751,30),(499423,30),(1048447,25),(1262961151,31)]) else 
  if tag=395 then (quote s 158724620167 2 0 2 0 [(751,10),(39727,6),(499423,5),(16777183,5),(137422045183,14)]) else none
private def state223 : State := follow initial [191,607,751,1951,8191,15607,19423,39727]
private def pick223 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1744 then (quote s 262111 12 524286 16 0 [(751,49),(8191,457),(15607,640)]) else 
  if tag=3572 then (quote s 524287 4 0 2 0 [(751,10),(8191,87),(131071,14)]) else 
  if tag=1661 then (quote s 1048447 2 0 2 0 [(751,5),(131071,8),(524287,31)]) else 
  if tag=1014 then (quote s 1048573 2 0 2 0 [(751,13),(131071,19),(524287,5)]) else 
  if tag=1292 then (quote s 1048573 2 0 2 0 [(751,7),(131071,11),(1048447,22)]) else 
  if tag=2133 then (quote s 4194271 4 0 2 0 [(127,8),(751,99),(8191,10),(131071,13),(499423,9)]) else 
  if tag=106 then (quote s 16777183 2 0 2 0 [(127,8),(131071,12),(499423,9),(6152191,20)]) else 
  if tag=1549 then (quote s 0 12 2147483646 2 0 [(127,54),(19423,17),(131071,124),(499423,78),(6152191,180)]) else none
private def state224 : State := follow initial [191,607,751,1951,8191]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3325 then (quote s 19861 4 131070 256 0 [(127,929),(751,929),(1951,1655),(8191,2366)]) else 
  if tag=2518 then (quote s 0 2 131070 2 0 [(13,12),(191,12),(8191,6),(19423,6)]) else 
  if tag=2121 then (quote s 1271167 12 0 2 0 [(127,48),(751,57),(1951,140),(8191,6),(9931,100)]) else 
  if tag=2866 then (quote s 131071 2 524286 2 0 [(13,5),(127,9),(191,7),(751,7),(15607,8)]) else 
  if tag=1533 then (quote s 131071 2 524286 4 0 [(13,9),(127,13),(191,10),(751,11),(8191,29),(15607,11),(19423,31)]) else 
  if tag=2197 then (quote s 131071 2 524286 2 0 [(127,6),(191,5),(751,5),(1951,10),(19423,15)]) else 
  if tag=2132 then (quote s 388111 2 524286 2 0 [(13,7),(191,6),(607,5),(751,5),(15607,13)]) else 
  if tag=2380 then (quote s 155383 12 524286 2 0 [(13,22),(127,56),(191,49),(751,40),(8191,121),(15607,57),(131071,5)]) else 
  if tag=4065 then (quote s 0 4 524286 2 0 [(127,18),(191,14),(751,12),(1951,26),(19423,39)]) else 
  if tag=2218 then (quote s 6152191 2 0 4 0 [(127,16),(607,15),(751,14),(1951,22),(8191,15),(19861,27),(524287,19)]) else 
  if tag=3241 then (quote s 2096893 2 0 2 0 [(751,9),(1951,21),(19861,5)]) else 
  if tag=804 then (quote s 262111 2 524286 2 0 [(13,6),(127,9),(191,9),(8191,7),(15607,11)]) else 
  if tag=823 then (quote s 405781 4 524286 2 0 [(191,12),(607,12),(15607,25)]) else 
  if tag=3586 then (quote s 0 2 524286 256 0 [(13,828),(15607,1665),(388111,815)]) else 
  if tag=1354 then (quote s 6152191 12 0 2 0 [(127,8),(607,68),(751,25),(8191,85),(19861,137),(524287,97)]) else 
  if tag=734 then (quote s 0 4 0 2 0 [(127,8),(751,25),(1951,60),(19861,14)]) else 
  if tag=1077 then (quote s 7928863 4 0 2 0 [(607,21),(8191,21),(19861,37),(524287,26),(6152191,14)]) else 
  if tag=1315 then (quote s 0 2 0 2 0 [(751,9),(1951,21),(131071,13)]) else 
  if tag=702 then (quote s 262111 2 524286 16 0 [(13,51),(8191,59),(15607,102)]) else 
  if tag=953 then (quote s 388111 2 524286 16 0 [(13,52),(191,37),(751,37),(15607,105),(262111,69)]) else 
  if tag=1707 then (quote s 0 4 524286 2 0 [(191,13),(607,13),(405781,15)]) else 
  if tag=232 then (quote s 0 4 0 2 0 [(607,12),(751,73),(15607,12),(16381,22)]) else 
  if tag=4017 then (quote s 9943873 4 0 2 0 [(19861,46),(524287,33),(6152191,17)]) else 
  if tag=3400 then (quote s 1048573 12 0 2 0 [(1951,202),(16381,25),(131071,121),(524287,33)]) else 
  if tag=1107 then (quote s 405781 4 524286 2 0 [(15607,26),(262111,21)]) else 
  if tag=1745 then (quote s 0 12 524286 2 0 [(13,30),(751,6),(15607,92),(131071,8),(155383,5),(262111,53),(388111,40)]) else 
  if tag=1003 then (quote s 0 12 524286 2 0 [(131071,10),(262111,67),(405781,45)]) else 
  if tag=1813 then (quote s 0 4 2147483646 2 0 [(127,12),(607,36)]) else none
private def state225 : State := follow initial [191,607,751]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3149 then (quote s 15493 2 131070 2 0 [(61,13),(607,24)]) else 
  if tag=1654 then (quote s 9931 2 0 2 0 [(607,16),(1951,18)]) else 
  if tag=3452 then (quote s 8191 2 0 2 0 [(13,11),(61,5),(127,5),(191,11),(607,8)]) else 
  if tag=642 then (quote s 0 2 0 2 0 [(13,11),(61,5),(127,5),(191,11),(607,8),(8191,14)]) else 
  if tag=2290 then (quote s 131071 4 524286 2 0 [(61,26),(127,14),(191,19),(607,8),(1663,5)]) else 
  if tag=665 then (quote s 15607 12 131070 2 0 [(127,6),(607,132),(751,6),(1951,11),(9931,121)]) else 
  if tag=140 then (quote s 8191 2 0 2 0 [(61,7),(607,13),(3301,14)]) else 
  if tag=3161 then (quote s 0 4 131070 4 0 [(61,27),(607,49),(3301,54),(8191,87)]) else 
  if tag=888 then (quote s 9931 2 0 2 0 [(61,7),(127,6),(607,10),(8191,18)]) else 
  if tag=700 then (quote s 19423 2 131070 2 0 [(61,13),(3301,25)]) else 
  if tag=2406 then (quote s 0 4 131070 2 0 [(61,18),(127,10),(607,23),(8191,40),(9931,21)]) else 
  if tag=3365 then (quote s 0 12 131070 16 0 [(61,1070),(8191,219),(19423,231),(26407,611)]) else 
  if tag=3723 then (quote s 131071 2 524286 2 0 [(61,10),(19423,19)]) else 
  if tag=1365 then (quote s 13520383 4 0 2 0 [(191,6),(6007,27),(16381,59),(131071,19),(155383,6)]) else 
  if tag=2167 then (quote s 49209343 2 0 2 0 [(191,6),(131071,19),(155383,6),(13520383,13)]) else none
private def state226 : State := follow initial [191]
private def pick226 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2426 then (quote s 751 2 8190 2 0 [(13,13),(61,18),(127,6)]) else 
  if tag=2174 then (quote s 0 2 0 2 0 [(13,11),(191,11),(1951,8),(8191,14)]) else 
  if tag=1243 then (quote s 0 4 131070 2 0 [(47,8),(127,10),(191,7),(1213,7),(1951,14),(8191,19)]) else none
private def state227 : State := follow initial [227,487,751,907,15583,29023,131071,1994623,3714943]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14416 then (quote s 865599487 4 2147483646 2 0 [(127,11),(751,25),(1994623,11),(3714943,6)]) else 
  if tag=15545 then (quote s 49217527 2 0 2 0 [(13,12),(131071,15),(1994623,7),(6152191,6)]) else 
  if tag=15987 then (quote s 255311743 4 2147483646 2 0 [(127,6),(1994623,6),(3714943,50),(13631383,13)]) else 
  if tag=14843 then (quote s 49217527 2 0 2 0 [(13,16),(1994623,9),(6152191,8)]) else 
  if tag=8752 then (quote s 0 12 2147483646 16 0 [(13,695),(127,35),(131071,964),(1994623,428),(3714943,190),(49217527,658)]) else 
  if tag=652 then (quote s 2147483647 4 0 2 0 [(127,29),(1994623,30),(386354071,35)]) else 
  if tag=11135 then (quote s 2147483647 2 0 16 0 [(127,93),(1994623,97),(3714943,49),(436204183,113)]) else 
  if tag=11712 then (quote s 98435053 2 0 2 0 [(13,22),(1994623,12),(3714943,6)]) else 
  if tag=12417 then (quote s 2147483647 2 0 2 0 [(127,15),(1994623,15),(3714943,8)]) else 
  if tag=10037 then (quote s 3489633463 12 0 2 0 [(127,120),(1994623,125),(3714943,63)]) else 
  if tag=4297 then (quote s 3489633463 4 0 2 0 [(127,39),(1994623,40),(3714943,20)]) else 
  if tag=1947 then (quote s 109051903 2 0 2 0 [(13,11),(1994623,18),(3714943,10)]) else none
private def state228 : State := follow initial [227,487,751,907]
private def pick228 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3163 then (quote s 2479801 4 0 2 0 [(13,7),(751,26),(29023,39),(131071,38)]) else 
  if tag=2067 then (quote s 0 2 0 2 0 [(13,8),(15583,8),(29023,7),(524287,13)]) else 
  if tag=3118 then (quote s 4194271 4 0 4 0 [(127,11),(751,116),(131071,13),(1620631,59)]) else 
  if tag=3238 then (quote s 33554167 2 0 2 0 [(13,8),(127,5),(29023,5),(1994623,5),(6152191,24)]) else 
  if tag=2442 then (quote s 49217527 2 0 2 0 [(13,12),(127,7),(29023,7),(1994623,7),(6152191,6)]) else 
  if tag=3645 then (quote s 0 4 0 2 0 [(13,29),(127,18),(29023,18),(1994623,18),(49217527,27)]) else none
private def state229 : State := follow initial [227]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3719 then (quote s 751 2 0 16 0 [(13,74),(61,101),(227,144)]) else 
  if tag=1393 then (quote s 3631 4 8190 2 0 [(487,10),(751,20),(3301,9)]) else 
  if tag=1896 then (quote s 0 4 524286 2 0 [(8191,40),(116191,28)]) else none
private def state230 : State := follow initial [281,487,607,1123,1213]
private def pick230 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=474 then (quote s 308101 4 524286 4 0 [(13,40),(127,15),(487,21),(1123,15),(1213,28)]) else 
  if tag=970 then (quote s 308101 2 524286 2 0 [(13,8),(487,5),(1213,7),(143743,5)]) else 
  if tag=1786 then (quote s 0 4 0 2 0 [(126151,37),(143743,22),(524287,24)]) else 
  if tag=3604 then (quote s 0 4 0 2 0 [(13,25),(487,32),(1213,12),(131071,7),(143743,27),(524287,29)]) else 
  if tag=1941 then (quote s 1048573 2 0 2 0 [(131071,7),(143743,24)]) else 
  if tag=3587 then (quote s 0 4 0 16 0 [(127,205),(1123,205),(131071,70),(524287,297),(1009207,145)]) else 
  if tag=2912 then (quote s 1149943 2 0 2 0 [(131071,9),(810367,25)]) else 
  if tag=3199 then (quote s 0 12 0 2 0 [(13,39),(487,31),(131071,54),(143743,207),(308101,22)]) else 
  if tag=3368 then (quote s 1620733 2 0 2 0 [(131071,17),(308101,7),(524287,5),(1149943,9)]) else 
  if tag=3387 then (quote s 9199543 4 0 2 0 [(131071,6),(308101,35),(524287,23),(1620733,25)]) else 
  if tag=1460 then (quote s 9859231 2 0 2 0 [(524287,16),(1620733,18)]) else none
private def state231 : State := follow initial [281,487,607,1123,1663,8191,15583]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2872 then (quote s 524287 2 0 2 0 [(127,8),(1123,7),(1663,5),(8191,16),(15583,6)]) else 
  if tag=2325 then (quote s 524287 2 0 4 0 [(127,32),(1123,23),(1663,20),(15583,21)]) else 
  if tag=3052 then (quote s 1048447 2 0 2 0 [(127,12),(1123,9),(1663,7),(15583,8),(524287,15)]) else 
  if tag=285 then (quote s 1140967 4 0 2 0 [(127,28),(1663,38),(15583,37)]) else 
  if tag=2294 then (quote s 1140967 4 0 2 0 [(127,31),(1663,43),(15583,42),(524287,5)]) else 
  if tag=1960 then (quote s 0 12 0 4 0 [(127,184),(1123,109),(1663,115),(15583,112),(524287,213),(1048447,107)]) else 
  if tag=820 then (quote s 14940391 4 0 2 0 [(1123,25),(1663,21),(8191,5),(15583,25),(19423,9),(4194271,34)]) else none
private def state232 : State := follow initial [281,487,607,1123,1663,8191,16381,19423]
private def pick232 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=7702 then (quote s 1689607 2 0 2 0 [(127,8),(1663,17),(131071,15)]) else 
  if tag=9352 then (quote s 4194271 2 0 2 0 [(127,18),(487,7),(1123,7),(1663,18),(16381,8)]) else 
  if tag=24919 then (quote s 3405823 4 0 4 0 [(487,42),(1663,38),(16381,23),(19423,13),(131071,115),(524287,31)]) else 
  if tag=15277 then (quote s 6758431 2 0 2 0 [(487,6),(16381,10),(19423,6),(1149943,22)]) else 
  if tag=5033 then (quote s 4194271 2 0 2 0 [(127,5),(487,14),(1123,11),(16381,13),(19423,7),(131071,5)]) else 
  if tag=2383 then (quote s 6758431 2 0 2 0 [(487,12),(1123,11),(1663,6),(16381,11),(19423,7),(4194271,8)]) else 
  if tag=22535 then (quote s 33548287 2 0 2 0 [(127,6),(487,9),(1123,8),(16381,6),(19423,6),(4194271,23)]) else 
  if tag=11031 then (quote s 16777183 4 0 2 0 [(487,22),(16381,40),(19423,22),(4194271,27)]) else 
  if tag=5104 then (quote s 0 4 0 2 0 [(487,35),(1123,24),(16381,31),(19423,16),(4194271,21)]) else 
  if tag=20060 then (quote s 18918001 4 0 2 0 [(487,9),(16381,55),(19423,9),(4194271,37)]) else 
  if tag=8654 then (quote s 0 2 2147483646 2 0 [(19423,15),(67108351,19)]) else none
private def state233 : State := follow initial [383,487,607,751,1213,3301,8191]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%65521
  if tag=21229 then (quote s 524287 2 0 2 0 [(383,16),(487,10),(751,5),(1213,10)]) else 
  if tag=12962 then (quote s 200777791 2 2147483646 2 0 [(751,7),(1213,16),(8191,5)]) else 
  if tag=56110 then (quote s 7287703 4 0 2 0 [(383,34),(16381,25),(26407,41)]) else 
  if tag=52359 then (quote s 0 2 0 2 0 [(16381,9),(26407,15),(524287,12),(1150531,9)]) else 
  if tag=58281 then (quote s 6152191 2 0 2 0 [(383,12),(16381,9),(26407,14),(524287,12)]) else 
  if tag=58819 then (quote s 0 4 0 2 0 [(751,45),(1213,20),(16381,13),(26407,22),(524287,18),(1568767,5)]) else 
  if tag=17359 then (quote s 25100287 2 0 2 0 [(16381,24),(6152191,16)]) else 
  if tag=33691 then (quote s 13520383 12 0 2 0 [(383,106),(16381,79),(524287,105),(6152191,54)]) else 
  if tag=44195 then (quote s 33548287 2 0 2 0 [(6152191,27),(13520383,9)]) else 
  if tag=61932 then (quote s 16777183 12 0 2 0 [(383,141),(16381,106),(6152191,72),(13520383,22)]) else 
  if tag=52655 then (quote s 0 12 0 2 0 [(1213,6),(16381,179),(6152191,122),(25100287,80)]) else 
  if tag=30566 then (quote s 25100287 4 0 2 0 [(383,5),(16381,49),(6152191,33),(13520383,11)]) else 
  if tag=27726 then (quote s 49217527 2 0 2 0 [(6152191,7),(13520383,13),(25100287,28)]) else 
  if tag=40345 then (quote s 33548287 2 0 4 0 [(6152191,45),(13520383,14),(25100287,29)]) else 
  if tag=12230 then (quote s 0 12 2147483646 2 0 [(6152191,178),(13520383,54),(25100287,116)]) else none
private def state234 : State := follow initial [383,487,607,751,1531,3061,6007,6121,50647,101293,131071,524287]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=943 then (quote s 810343 12 0 2 0 [(127,53),(607,16),(6007,11),(6121,69),(131071,50),(524287,213)]) else 
  if tag=2628 then (quote s 1048573 12 0 2 0 [(127,99),(607,28),(6007,23),(6121,133),(131071,95),(524287,26),(810343,5)]) else 
  if tag=3814 then (quote s 49209343 2 0 2 0 [(127,11),(607,6),(6007,9),(131071,17),(810343,12)]) else 
  if tag=757 then (quote s 4194271 4 0 2 0 [(127,8),(607,32),(6007,25),(6121,47),(131071,9),(810343,5)]) else 
  if tag=257 then (quote s 12535807 2 0 2 0 [(127,9),(6007,16),(810343,6),(4194271,18)]) else 
  if tag=3867 then (quote s 33554167 2 0 2 0 [(127,10),(607,6),(6007,24),(810343,11)]) else 
  if tag=2641 then (quote s 536866807 2 2147483646 2 0 [(607,14)]) else 
  if tag=2500 then (quote s 1073733343 4 2147483646 2 0 [(607,32),(1048573,16),(12535807,7)]) else none
private def state235 : State := follow initial [383,487,607,751,1531,3061,6007,8191]
private def pick235 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=28190 then (quote s 262111 2 524286 2 0 [(13,7),(6007,5),(8191,8),(15583,7)]) else 
  if tag=1795 then (quote s 131071 12 524286 2 0 [(13,45),(487,41),(6007,9),(8191,105),(19423,111)]) else 
  if tag=3629 then (quote s 155383 12 524286 2 0 [(13,66),(487,59),(6007,12),(8191,154),(131071,6)]) else 
  if tag=14212 then (quote s 0 12 524286 2 0 [(13,53),(127,7),(607,7),(6007,27),(15583,43),(262111,62)]) else 
  if tag=12625 then (quote s 262111 2 524286 2 0 [(13,6),(487,6),(6007,5),(8191,9)]) else 
  if tag=22366 then (quote s 7292497 2 0 2 0 [(127,6),(6007,7),(16381,14),(524287,18)]) else 
  if tag=14561 then (quote s 0 2 0 2 0 [(13,11),(6007,10),(8191,19),(15583,7),(524287,13)]) else 
  if tag=28670 then (quote s 524221 4 524286 2 0 [(13,18),(487,15),(6007,8)]) else 
  if tag=25263 then (quote s 524287 2 0 2 0 [(13,17),(6007,15),(15583,12),(131071,5)]) else 
  if tag=29811 then (quote s 0 4 0 256 0 [(13,4923),(127,900),(607,900),(3061,536),(6007,3816),(15583,3433),(131071,1221),(524287,5207)]) else 
  if tag=9141 then (quote s 1048573 4 0 2 0 [(131071,37),(524287,10),(1048447,78)]) else 
  if tag=24172 then (quote s 624727 12 0 2 0 [(13,63),(127,26),(607,31),(3061,17),(6007,13),(15583,119),(131071,44),(524287,187)]) else 
  if tag=24204 then (quote s 7292497 2 0 2 0 [(127,11),(6007,16),(131071,12)]) else none
private def state236 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,391711]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2551 then (quote s 0 4 0 2 0 [(13,13),(127,9),(8191,9),(6152191,30),(6267367,5),(9459487,51)]) else none
private def state237 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287,1048447,1048573]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=403 then (quote s 3241471 4 0 2 0 [(13,8),(487,34),(607,21),(751,53),(12241,15)]) else 
  if tag=3711 then (quote s 9459487 2 0 2 0 [(13,7),(6152191,22)]) else 
  if tag=1800 then (quote s 983786623 12 2147483646 2 0 [(127,34),(751,77),(1048573,56),(2096893,5),(100278271,5)]) else none
private def state238 : State := follow initial [383,487,607,751,1531,3061,6121,8191,12241,524287]
private def pick238 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=4728 then (quote s 1566847 2 0 2 0 [(13,9),(127,9),(487,7),(607,5),(751,9),(12241,6)]) else 
  if tag=13943 then (quote s 1620733 2 0 2 0 [(127,11),(751,12),(12241,11),(524287,5)]) else 
  if tag=11794 then (quote s 1566847 2 0 2 0 [(127,10),(487,6),(607,6),(751,11),(12241,10),(524287,5)]) else 
  if tag=3006 then (quote s 2479801 2 0 2 0 [(13,10),(127,10),(487,11),(607,6),(751,11),(12241,10),(524287,5)]) else 
  if tag=9018 then (quote s 1566847 4 0 4 0 [(13,54),(127,57),(487,46),(607,26),(751,60),(8191,13),(12241,39)]) else 
  if tag=7462 then (quote s 0 2 0 2 0 [(13,14),(127,10),(487,9),(607,6),(751,14)]) else 
  if tag=10690 then (quote s 1620733 2 0 2 0 [(607,7),(751,23),(8191,7),(524287,9),(810367,6)]) else 
  if tag=12242 then (quote s 3109213 2 0 2 0 [(607,7),(751,22),(8191,7),(524287,9),(1620733,10)]) else 
  if tag=3799 then (quote s 0 2 0 2 0 [(487,11),(607,11),(751,21),(524287,8)]) else 
  if tag=11438 then (quote s 2479801 4 0 2 0 [(13,27),(487,40),(607,17),(751,35),(524287,14),(1566847,5)]) else 
  if tag=1552 then (quote s 2479801 4 0 2 0 [(13,29),(487,38),(607,21),(751,35),(8191,11),(1566847,5)]) else 
  if tag=316 then (quote s 0 12 0 2 0 [(487,19),(751,73),(12241,22),(524287,29),(1048447,228)]) else 
  if tag=15368 then (quote s 3109213 2 0 2 0 [(13,13),(487,16),(607,8),(751,15),(12241,5),(524287,6)]) else 
  if tag=4603 then (quote s 6152191 4 0 2 0 [(13,17),(487,41),(607,34),(751,13),(524287,28),(1566847,9)]) else 
  if tag=12041 then (quote s 6152191 4 0 2 0 [(607,21),(751,8),(8191,25),(524287,29),(1620733,32)]) else 
  if tag=15027 then (quote s 16777183 2 0 2 0 [(12241,9),(810367,20),(6152191,17)]) else 
  if tag=12319 then (quote s 9943873 2 0 2 0 [(12241,9),(810367,20),(6152191,17)]) else 
  if tag=7625 then (quote s 3241471 2 0 2 0 [(487,10),(607,10),(751,19),(524287,8)]) else 
  if tag=12471 then (quote s 9459487 2 0 2 0 [(13,7),(524287,22),(1566847,7),(6152191,11)]) else 
  if tag=11959 then (quote s 25931743 4 0 2 0 [(12241,34),(6152191,68)]) else 
  if tag=13206 then (quote s 25931743 2 0 2 0 [(12241,13),(6152191,25)]) else 
  if tag=206 then (quote s 16777183 4 0 2 0 [(13,21),(1566847,17),(6152191,31),(9459487,54)]) else 
  if tag=13601 then (quote s 0 12 2147483646 2 0 [(127,34),(607,36),(12241,109),(6152191,221)]) else 
  if tag=3556 then (quote s 18918973 4 0 2 0 [(13,32),(1566847,23),(6152191,45)]) else 
  if tag=1943 then (quote s 40738021 4 0 2 0 [(13,22),(6152191,75)]) else none
private def state239 : State := follow initial [383,487,607,751,1531,3061,6121,8191,15583,131071]
private def pick239 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3524 then (quote s 524287 2 0 2 0 [(13,5),(6121,21),(8191,16),(15583,6)]) else 
  if tag=886 then (quote s 0 2 0 2 0 [(13,5),(6121,19),(8191,14),(15583,5),(524287,10)]) else 
  if tag=3095 then (quote s 783487 2 0 2 0 [(13,6),(8191,22),(15583,9),(524287,15)]) else 
  if tag=359 then (quote s 524287 2 0 2 0 [(13,5),(6121,24),(15583,7)]) else 
  if tag=1712 then (quote s 0 2 0 2 0 [(13,5),(6121,27),(15583,8),(524287,14)]) else 
  if tag=723 then (quote s 0 2 0 2 0 [(6121,21),(8191,16),(524287,11)]) else 
  if tag=945 then (quote s 783487 4 0 4 0 [(13,31),(607,9),(6121,9),(15583,87),(131071,29),(524287,122)]) else 
  if tag=784 then (quote s 783487 4 0 2 0 [(8191,59),(131071,10),(524287,39)]) else 
  if tag=2428 then (quote s 0 4 0 256 0 [(13,1381),(127,1391),(607,523),(751,1020),(6121,8590),(15583,2773),(131071,1003),(524287,4279)]) else 
  if tag=2601 then (quote s 0 4 0 2 0 [(13,10),(8191,52),(15583,24),(131071,9),(524287,35)]) else 
  if tag=1866 then (quote s 0 2 0 2 0 [(607,6),(6121,9),(131071,25),(524287,7)]) else 
  if tag=776 then (quote s 1620631 4 0 2 0 [(13,6),(607,7),(6121,13),(15583,74),(131071,33),(524287,9)]) else 
  if tag=1390 then (quote s 783487 2 0 2 0 [(127,7),(6121,7),(131071,6),(524287,25)]) else 
  if tag=3506 then (quote s 13631383 12 0 2 0 [(13,97),(607,12),(15583,7),(131071,51),(190753,61),(524287,217),(783487,20)]) else 
  if tag=155 then (quote s 4194271 2 0 2 0 [(13,9),(607,10),(6121,20),(131071,8),(190753,5)]) else 
  if tag=107 then (quote s 1620631 12 0 2 0 [(13,24),(15583,284),(131071,127),(190753,12),(783487,5)]) else 
  if tag=2662 then (quote s 0 4 0 2 0 [(607,10),(6121,22),(131071,52),(524287,14),(1620631,18)]) else 
  if tag=350 then (quote s 7430893 4 0 2 0 [(13,20),(6121,57),(190753,17),(4194271,25)]) else none
private def state240 : State := follow initial [383,487,607,751,1531,3061,6121,8191,19423,50647]
private def pick240 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2381 then (quote s 262111 4 524286 2 0 [(6121,22),(8191,17)]) else 
  if tag=1170 then (quote s 783487 4 0 4 0 [(127,19),(751,11),(6121,19),(8191,98),(101293,84)]) else 
  if tag=5620 then (quote s 524287 4 0 2 0 [(127,8),(751,5),(6121,51),(8191,38),(131071,6)]) else 
  if tag=2038 then (quote s 524287 2 0 2 0 [(6121,20),(8191,15)]) else 
  if tag=14112 then (quote s 1554733 4 0 2 0 [(751,36),(6121,17),(131071,52)]) else 
  if tag=12864 then (quote s 1048447 2 0 4 0 [(127,17),(751,10),(6121,17),(524287,59)]) else 
  if tag=9708 then (quote s 783487 4 0 2 0 [(127,11),(751,7),(6121,11),(8191,57),(131071,9),(524287,38)]) else 
  if tag=13419 then (quote s 0 12 0 2 0 [(127,23),(751,14),(6121,169),(8191,126),(524287,84)]) else 
  if tag=1026 then (quote s 0 4 0 2 0 [(6121,43),(8191,32),(524287,22)]) else 
  if tag=3931 then (quote s 783487 4 0 2 0 [(127,32),(751,19),(6121,36),(131071,28)]) else 
  if tag=14572 then (quote s 1048573 4 0 2 0 [(127,35),(751,22),(6121,41),(131071,31),(524287,9)]) else 
  if tag=4713 then (quote s 783487 4 0 2 0 [(127,19),(751,11),(6121,20),(524287,67)]) else 
  if tag=352 then (quote s 0 12 0 2 0 [(751,24),(8191,225),(131071,36),(524287,150)]) else 
  if tag=7763 then (quote s 1048573 4 0 2 0 [(127,24),(751,14),(6121,26),(524287,6),(1048447,43)]) else 
  if tag=5629 then (quote s 1554733 2 0 2 0 [(751,18),(6121,8),(524287,7)]) else 
  if tag=13682 then (quote s 4194271 12 0 2 0 [(127,20),(751,328),(19423,6),(131071,45)]) else 
  if tag=2100 then (quote s 4194271 2 0 2 0 [(751,28),(6121,13)]) else 
  if tag=11946 then (quote s 2096893 2 0 2 0 [(751,16),(6121,8),(524287,7)]) else 
  if tag=9298 then (quote s 1554733 4 0 2 0 [(751,25),(6121,11),(1048447,76)]) else 
  if tag=3686 then (quote s 6152191 2 0 2 0 [(751,6),(6121,23),(4194271,10)]) else 
  if tag=12718 then (quote s 16777183 4 0 2 0 [(127,19),(19423,5),(131071,43),(6152191,62)]) else 
  if tag=2579 then (quote s 0 12 0 2 0 [(751,195),(6121,101),(524287,76),(810343,13)]) else 
  if tag=4200 then (quote s 0 12 0 2 0 [(127,8),(6121,231),(19423,9),(4194271,101),(6152191,103)]) else 
  if tag=7223 then (quote s 49217527 2 0 4 0 [(127,12),(19423,12),(131071,65),(6152191,23)]) else 
  if tag=13144 then (quote s 49217527 2 0 2 0 [(810343,13),(1554733,7),(6152191,7)]) else 
  if tag=14430 then (quote s 315740287 2 2147483646 2 0 [(19423,15),(67108351,19)]) else none
private def state241 : State := follow initial [383,487,607,751,1531,3061,6121,8191]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1465 then (quote s 262111 2 524286 2 0 [(13,6),(6121,9),(8191,7),(15583,6)]) else 
  if tag=1524 then (quote s 131071 4 524286 2 0 [(13,18),(127,18),(487,18),(751,18),(6121,15)]) else 
  if tag=918 then (quote s 155383 2 524286 2 0 [(13,7),(127,7),(487,7),(751,7),(6121,6),(8191,16)]) else 
  if tag=26 then (quote s 0 4 131070 2 0 [(127,6),(751,6),(6121,5),(8191,15),(50647,26)]) else 
  if tag=3813 then (quote s 524287 12 0 2 0 [(127,22),(751,13),(6121,161),(8191,120),(15583,42)]) else 
  if tag=1525 then (quote s 202591 2 524286 2 0 [(13,6),(487,6),(6121,12)]) else 
  if tag=1257 then (quote s 190753 4 524286 4 0 [(13,37),(487,37),(6121,31),(8191,91)]) else 
  if tag=3570 then (quote s 262111 4 524286 4 0 [(13,25),(6121,40),(8191,30),(15583,27)]) else 
  if tag=544 then (quote s 190753 4 524286 2 0 [(13,16),(487,16),(6121,14),(8191,39)]) else 
  if tag=138 then (quote s 3241471 4 0 2 0 [(13,7),(487,31),(607,20),(751,48),(12241,14)]) else 
  if tag=3727 then (quote s 0 4 524286 2 0 [(13,13),(6121,21),(15583,14),(262111,18)]) else 
  if tag=2276 then (quote s 1048447 4 0 2 0 [(127,8),(751,9),(12241,52),(810367,33)]) else 
  if tag=1713 then (quote s 0 4 0 2 0 [(13,12),(127,12),(487,9),(607,5),(751,12),(12241,53),(1048447,27)]) else 
  if tag=1315 then (quote s 783487 4 0 2 0 [(127,31),(751,19),(6121,35),(16381,6),(131071,27)]) else 
  if tag=503 then (quote s 783487 2 0 2 0 [(127,11),(751,6),(6121,11),(15583,19)]) else 
  if tag=2564 then (quote s 262111 2 524286 2 0 [(13,5),(487,5),(6121,10),(8191,8)]) else 
  if tag=395 then (quote s 202591 12 524286 2 0 [(13,25),(487,25),(6121,51),(8191,152),(131071,6)]) else 
  if tag=3271 then (quote s 1048447 2 0 2 0 [(127,7),(6121,7),(15583,12),(524287,22)]) else 
  if tag=3896 then (quote s 202591 4 524286 2 0 [(13,7),(487,7),(6121,15),(8191,43)]) else 
  if tag=2796 then (quote s 524221 4 524286 2 0 [(13,5),(6121,26),(15583,8)]) else 
  if tag=1349 then (quote s 1566847 4 0 16 0 [(127,83),(751,93),(12241,83),(810367,375),(1048447,290)]) else 
  if tag=1750 then (quote s 262111 12 524286 2 0 [(13,36),(487,35),(6121,72),(8191,54),(131071,9),(155383,5)]) else 
  if tag=694 then (quote s 262111 4 524286 2 0 [(6121,24),(8191,18)]) else 
  if tag=1202 then (quote s 262111 2 524286 2 0 [(6121,10),(8191,8)]) else 
  if tag=2469 then (quote s 0 4 524286 2 0 [(13,12),(487,12),(6121,25),(262111,21)]) else 
  if tag=278 then (quote s 6152191 2 0 2 0 [(751,5),(6121,18),(524287,15)]) else 
  if tag=3513 then (quote s 0 2 0 2 0 [(13,10),(487,10),(6121,20),(524287,10)]) else 
  if tag=3143 then (quote s 1048447 4 0 2 0 [(751,10),(15583,33),(524287,63)]) else 
  if tag=2739 then (quote s 1048573 2 0 2 0 [(127,9),(751,5),(6121,9),(15583,15),(1048447,15)]) else 
  if tag=656 then (quote s 0 4 524286 2 0 [(6121,21),(262111,17)]) else 
  if tag=2807 then (quote s 1048573 4 0 2 0 [(751,15),(15583,49),(524287,6),(1048447,47)]) else 
  if tag=3812 then (quote s 1554733 2 0 2 0 [(751,7),(15583,21),(1048447,20)]) else 
  if tag=2027 then (quote s 0 4 0 2 0 [(127,14),(16381,51),(131071,21),(6152191,35)]) else 
  if tag=4025 then (quote s 0 12 0 2 0 [(6121,173),(524287,151),(6152191,77)]) else 
  if tag=246 then (quote s 0 4 0 2 0 [(6121,44),(8191,33),(131071,6),(524287,22)]) else 
  if tag=309 then (quote s 0 2 0 2 0 [(13,11),(487,11),(6121,22),(524287,11)]) else 
  if tag=3814 then (quote s 0 4 0 2 0 [(13,26),(487,26),(6121,54),(131071,7),(524287,27)]) else none
private def state242 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,391711,1994623,6152191,196870111]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1762 then (quote s 315740287 12 2147483646 2 0 [(13,32),(127,46),(19423,114),(131071,10),(391711,97),(1994623,19)]) else 
  if tag=1380 then (quote s 4261412863 4 0 2 0 [(127,40),(131071,48),(196870111,14),(255311743,27)]) else none
private def state243 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,391711]
private def pick243 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2797 then (quote s 2479801 12 0 2 0 [(13,34),(127,9),(751,130),(19423,19),(131071,191)]) else 
  if tag=974 then (quote s 13631383 2 0 2 0 [(13,14),(127,7),(19423,13),(131071,11),(1994623,5)]) else 
  if tag=174 then (quote s 255311743 4 2147483646 2 0 [(13,8),(127,30),(19423,44),(391711,20)]) else 
  if tag=2084 then (quote s 255311743 4 2147483646 2 0 [(127,9),(391711,45),(1994623,9)]) else 
  if tag=21 then (quote s 315740287 2 2147483646 2 0 [(127,5),(19423,17),(391711,14)]) else 
  if tag=66 then (quote s 315740287 2 2147483646 2 0 [(13,6),(127,6),(19423,17),(391711,14)]) else 
  if tag=3599 then (quote s 4261412863 2 0 2 0 [(127,12),(131071,12),(6152191,16),(255311743,8)]) else 
  if tag=2195 then (quote s 0 2 0 2 0 [(127,20),(131071,5),(1994623,20),(6152191,6)]) else 
  if tag=2471 then (quote s 0 4 0 2 0 [(1994623,56),(6152191,16),(1262961151,34)]) else 
  if tag=878 then (quote s 12599687167 2 0 2 0 [(131071,8),(391711,10),(255311743,18)]) else none
private def state244 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1566847,1994623,6152191,67108351]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=291 then (quote s 636452863 12 2147483646 2 0 [(13,75),(127,62),(19423,35),(524287,75),(1994623,32),(6152191,9)]) else 
  if tag=3839 then (quote s 10103689207 2 0 2 0 [(6152191,28),(255311743,13)]) else 
  if tag=534 then (quote s 2147483647 4 0 16 0 [(13,246),(127,265),(524287,240),(1566847,34),(1994623,277),(6152191,76),(536866807,38)]) else 
  if tag=2263 then (quote s 25470664831 2 0 2 0 [(127,11),(19423,5),(1566847,11),(207440791,18)]) else 
  if tag=3403 then (quote s 4261412863 2 0 2 0 [(127,8),(1566847,8),(6152191,18),(872413567,10)]) else 
  if tag=3571 then (quote s 2147483647 2 0 2 0 [(1994623,19),(6152191,5),(1262961151,12)]) else 
  if tag=684 then (quote s 3489654271 4 0 2 0 [(13,8),(127,53),(1566847,7),(1994623,55),(6152191,16),(536866807,8)]) else 
  if tag=4041 then (quote s 0 2 0 2 0 [(13,13),(524287,13),(1994623,15),(1262961151,9)]) else 
  if tag=3096 then (quote s 4261412863 4 0 2 0 [(127,23),(1566847,23),(6152191,52),(255311743,24),(3489654271,7)]) else 
  if tag=1553 then (quote s 12599687167 4 0 2 0 [(13,7),(67108351,7),(255311743,43),(10103689207,59)]) else 
  if tag=849 then (quote s 4084987903 2 0 2 0 [(6152191,10),(872413567,6),(1262961151,21)]) else 
  if tag=951 then (quote s 0 4 0 2 0 [(6152191,30),(872413567,16),(1262961151,66)]) else none
private def state245 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1566847]
private def pick245 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1842 then (quote s 4194271 2 0 2 0 [(13,6),(751,24),(131071,6),(524287,10)]) else 
  if tag=1837 then (quote s 16777183 2 0 2 0 [(13,18),(127,7),(19423,10),(131071,11),(1566847,11),(1994623,5)]) else 
  if tag=2707 then (quote s 0 12 0 2 0 [(13,46),(751,220),(19423,21),(524287,86),(1566847,23),(4194271,43)]) else 
  if tag=3732 then (quote s 207440791 2 0 2 0 [(127,11),(19423,15),(1994623,19)]) else 
  if tag=3165 then (quote s 315740287 2 2147483646 2 0 [(127,6),(751,8),(19423,20)]) else 
  if tag=935 then (quote s 32319871 4 0 2 0 [(13,39),(127,17),(19423,7),(131071,37),(1566847,25),(1994623,11)]) else 
  if tag=1096 then (quote s 207440791 12 2147483646 2 0 [(13,25),(127,81),(19423,126),(524287,25),(1994623,146)]) else 
  if tag=1625 then (quote s 315740287 4 2147483646 2 0 [(127,17),(19423,57),(1994623,10)]) else 
  if tag=2454 then (quote s 25470664831 4 0 2 0 [(127,10),(131071,25),(1566847,10),(196870111,30),(255311743,60)]) else none
private def state246 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071,524287,1994623,3109213,4194271,6152191,16777183]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3082 then (quote s 49217527 4 0 16 0 [(13,403),(19423,134),(1994623,248),(4194271,46),(6152191,191)]) else 
  if tag=44 then (quote s 255311743 2 2147483646 2 0 [(13,5),(19423,17),(16777183,5),(33554167,11)]) else 
  if tag=457 then (quote s 207440791 2 0 2 0 [(13,7),(19423,8),(1994623,18),(4194271,7)]) else none
private def state247 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423,131071]
private def pick247 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3899 then (quote s 1566847 2 0 2 0 [(13,10),(127,6),(751,7),(12241,5),(15583,19),(131071,7)]) else 
  if tag=3465 then (quote s 2479801 2 0 2 0 [(127,11),(751,13),(12241,11),(131071,19),(524287,5)]) else 
  if tag=2420 then (quote s 0 4 0 2 0 [(13,22),(127,13),(751,20),(15583,47),(131071,17)]) else 
  if tag=926 then (quote s 4194271 2 0 2 0 [(751,21),(524287,9),(1620631,11)]) else 
  if tag=2569 then (quote s 3109213 4 0 2 0 [(13,11),(751,40),(19423,7),(131071,59),(524287,16)]) else 
  if tag=2470 then (quote s 32319871 4 0 2 0 [(13,36),(15583,6),(19423,15),(131071,58),(1048573,8)]) else 
  if tag=1278 then (quote s 32319871 2 0 2 0 [(13,8),(12241,13),(4194271,25)]) else 
  if tag=930 then (quote s 4194271 4 0 2 0 [(13,16),(751,59),(19423,9),(131071,13),(524287,23)]) else 
  if tag=347 then (quote s 13631383 2 0 16 0 [(13,99),(127,50),(12241,63),(19423,95),(131071,76),(6152191,127)]) else 
  if tag=2223 then (quote s 0 12 0 2 0 [(751,189),(12241,19),(524287,74),(1620631,96),(4194271,37)]) else 
  if tag=2100 then (quote s 6152191 2 0 2 0 [(13,9),(19423,9),(524287,22),(4194271,11)]) else 
  if tag=2809 then (quote s 12965047 2 0 2 0 [(131071,6),(524287,24),(6152191,12)]) else 
  if tag=1577 then (quote s 33554167 2 0 2 0 [(13,11),(1994623,6),(6152191,30)]) else 
  if tag=3409 then (quote s 49217527 2 0 2 0 [(13,15),(19423,6),(1994623,9),(6152191,7)]) else 
  if tag=1463 then (quote s 0 4 0 2 0 [(13,41),(19423,14),(1994623,25),(49217527,39)]) else none
private def state248 : State := follow initial [383,487,607,751,1531,3061,6121,12241,15583,19423]
private def pick248 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3195 then (quote s 524287 2 0 2 0 [(13,7),(12241,19),(15583,12)]) else 
  if tag=1329 then (quote s 0 2 0 2 0 [(13,5),(12241,11),(15583,6),(524287,11)]) else 
  if tag=35 then (quote s 1620631 4 0 2 0 [(13,20),(127,13),(751,23),(15583,46),(155383,12)]) else 
  if tag=3971 then (quote s 1566847 4 0 2 0 [(13,24),(127,16),(751,17),(12241,11),(15583,48),(155383,10),(524287,5)]) else 
  if tag=2596 then (quote s 1048573 2 0 4 0 [(13,14),(12241,45),(15583,29)]) else 
  if tag=3435 then (quote s 0 2 0 2 0 [(13,6),(15583,9),(391711,18),(524287,15)]) else 
  if tag=809 then (quote s 1994623 2 0 2 0 [(13,12),(127,13),(751,14),(12241,9),(155383,8)]) else 
  if tag=45 then (quote s 1620631 4 0 256 0 [(13,2884),(127,1776),(751,3259),(15583,6563),(155383,1621),(524287,781)]) else 
  if tag=1129 then (quote s 2479801 4 0 2 0 [(13,23),(127,25),(751,28),(12241,25),(155383,23)]) else 
  if tag=221 then (quote s 4039957 2 0 65536 0 [(13,219010),(751,1134723),(155383,212990),(1566847,137092)]) else none
private def state249 : State := follow initial [383,487,607,751,1531,3061,6121,12241]
private def pick249 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10273 then (quote s 24481 2 131070 2 0 [(13,12),(487,8),(607,9),(12241,7)]) else 
  if tag=9027 then (quote s 63127 2 131070 4 0 [(12241,25)]) else 
  if tag=11899 then (quote s 50647 2 131070 2 0 [(12241,11),(19423,7)]) else 
  if tag=10297 then (quote s 131071 2 524286 2 0 [(13,5),(127,9),(751,9),(15583,5)]) else 
  if tag=12477 then (quote s 131071 2 524286 2 0 [(13,6),(127,6),(487,6),(751,6),(19423,16)]) else 
  if tag=8044 then (quote s 101293 4 131070 2 0 [(127,7),(751,7),(12241,11),(19423,17)]) else 
  if tag=8494 then (quote s 155383 2 524286 2 0 [(13,9),(127,9),(487,9),(751,9)]) else 
  if tag=9813 then (quote s 0 2 524286 2 0 [(127,7),(751,7),(19423,19)]) else none
private def state250 : State := follow initial [383,487,607,751,1531,3061]
private def pick250 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=5768 then (quote s 0 2 131070 2 0 [(13,9),(487,7),(607,27)]) else 
  if tag=11964 then (quote s 0 12 0 2 0 [(607,24),(751,31),(3061,5),(3301,24),(15583,100),(524287,189)]) else 
  if tag=4982 then (quote s 0 2 0 2 0 [(6121,16),(101293,11),(524287,8)]) else 
  if tag=28638 then (quote s 0 4 0 2 0 [(487,7),(607,7),(751,13),(131071,19),(524287,79)]) else 
  if tag=31555 then (quote s 1048573 2 0 2 0 [(751,13),(131071,18),(524287,5)]) else 
  if tag=31698 then (quote s 47702623 4 0 2 0 [(487,10),(131071,28),(155383,10),(6152191,62)]) else 
  if tag=20076 then (quote s 0 4 0 2 0 [(131071,32),(6152191,70),(47702623,6)]) else none
private def state251 : State := follow initial [383,487,607,751,1531,3301,6007,8191,15583,26407]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2823 then (quote s 524287 2 0 2 0 [(1531,6),(8191,26),(15583,10)]) else 
  if tag=2720 then (quote s 1994623 2 0 4 0 [(607,11),(1531,60),(6007,11),(26407,14)]) else 
  if tag=657 then (quote s 1048447 12 0 2 0 [(607,15),(1531,66),(6007,10),(8191,10),(15583,103),(26407,16),(524287,195)]) else 
  if tag=2337 then (quote s 1994623 2 0 2 0 [(1531,17),(1048447,25)]) else 
  if tag=3257 then (quote s 2096893 4 0 2 0 [(607,13),(1531,67),(6007,12),(26407,16)]) else 
  if tag=2204 then (quote s 2096893 2 0 2 0 [(607,5),(1531,23),(6007,5),(26407,6),(524287,5)]) else 
  if tag=2617 then (quote s 0 4 0 2 0 [(607,13),(1531,69),(6007,13),(26407,16),(524287,13)]) else 
  if tag=1911 then (quote s 49209343 2 0 2 0 [(3135487,21),(13520383,20)]) else 
  if tag=3348 then (quote s 2147477503 4 2147483646 256 0 [(607,560),(1048447,1092),(1994623,2195)]) else 
  if tag=189 then (quote s 2147483647 2 0 2 0 [(607,5),(1048447,11),(1994623,21)]) else 
  if tag=1682 then (quote s 0 2 0 2 0 [(607,6),(1048447,12),(1994623,23)]) else 
  if tag=610 then (quote s 0 12 0 2 0 [(607,63),(1048447,107),(1994623,224),(13520383,22),(49209343,12)]) else none
private def state252 : State := follow initial [383,487,607,751,1531,3301,6007,8191,19423,26407,131071]
private def pick252 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=180 then (quote s 524287 4 0 2 0 [(1531,19),(8191,82),(26407,5),(131071,13)]) else 
  if tag=3452 then (quote s 1048573 2 0 2 0 [(1531,24),(26407,6),(131071,17),(524287,5)]) else 
  if tag=3794 then (quote s 4194271 2 0 2 0 [(487,5),(1531,5),(6007,5),(26407,17),(524287,13)]) else 
  if tag=1862 then (quote s 1048573 2 0 2 0 [(26407,5),(131071,14),(1048447,28)]) else 
  if tag=624 then (quote s 0 4 0 2 0 [(487,5),(1531,57),(19423,5),(26407,14),(131071,40)]) else 
  if tag=66 then (quote s 2096893 2 0 2 0 [(26407,10),(131071,28)]) else 
  if tag=3316 then (quote s 13520383 4 0 4 0 [(487,13),(6007,51),(131071,35),(155383,13),(524287,148),(3135487,25)]) else 
  if tag=1491 then (quote s 13520383 2 0 2 0 [(6007,13),(131071,9),(3135487,7)]) else 
  if tag=4078 then (quote s 13520383 4 0 2 0 [(487,18),(1531,18),(6007,18),(155383,5),(524287,51),(4194271,26)]) else 
  if tag=1135 then (quote s 0 12 0 2 0 [(487,53),(1531,54),(6007,52),(8191,13),(26407,188),(155383,13),(4194271,76)]) else 
  if tag=2422 then (quote s 4194271 2 0 2 0 [(487,7),(6007,6),(19423,7),(26407,21)]) else 
  if tag=1789 then (quote s 16777183 4 0 2 0 [(487,11),(6007,45),(131071,31),(155383,11),(3135487,22),(13520383,21)]) else 
  if tag=2430 then (quote s 0 4 0 2 0 [(487,11),(6007,45),(131071,31),(155383,11),(3135487,22),(13520383,21)]) else 
  if tag=2405 then (quote s 16777183 4 0 2 0 [(487,26),(1531,25),(6007,25),(155383,6),(4194271,36),(13520383,12)]) else 
  if tag=1244 then (quote s 13520383 12 0 2 0 [(487,100),(6007,84),(19423,105),(4194271,124)]) else 
  if tag=3675 then (quote s 23859103 4 0 2 0 [(487,9),(6007,37),(155383,9),(4194271,54),(13520383,17)]) else 
  if tag=3831 then (quote s 33554167 4 0 2 0 [(487,17),(6007,54),(19423,19),(13520383,25)]) else 
  if tag=1071 then (quote s 33554167 2 0 2 0 [(6007,26),(13520383,12),(23859103,6)]) else 
  if tag=3319 then (quote s 49209343 2 0 2 0 [(487,14),(6007,5),(19423,14),(13520383,20)]) else none
private def state253 : State := follow initial [383,487,607,751,1531,3301,6007,8191]
private def pick253 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=11126 then (quote s 48991 12 131070 2 0 [(1531,42),(8191,54),(19423,56)]) else 
  if tag=11370 then (quote s 48991 12 131070 2 0 [(1531,34),(8191,43),(26407,119)]) else 
  if tag=13003 then (quote s 195967 12 524286 2 0 [(1531,10),(8191,169)]) else 
  if tag=32259 then (quote s 131071 2 524286 2 0 [(8191,15),(19423,15)]) else 
  if tag=8294 then (quote s 23859103 2 0 2 0 [(607,10),(6007,9),(16381,19),(26407,10),(131071,6)]) else 
  if tag=28748 then (quote s 0 4 524286 4 0 [(8191,81),(19423,86)]) else 
  if tag=8841 then (quote s 0 2 0 2 0 [(487,9),(607,10),(6007,5),(16381,6),(26407,9),(524287,7)]) else 
  if tag=11519 then (quote s 23859103 4 0 2 0 [(487,7),(607,7),(6007,26),(16381,56),(131071,18),(13520383,12)]) else 
  if tag=28579 then (quote s 0 4 0 256 0 [(607,2754),(6007,2392),(16381,5262),(26407,2754),(131071,1644),(23859103,529)]) else 
  if tag=15244 then (quote s 49209343 4 0 2 0 [(1531,7),(6007,7),(131071,50),(13520383,33)]) else 
  if tag=6435 then (quote s 23859103 2 0 2 0 [(6007,17),(131071,12),(13520383,8)]) else 
  if tag=26310 then (quote s 33548287 2 0 2 0 [(6007,16),(131071,11),(13520383,8)]) else 
  if tag=22738 then (quote s 49209343 2 0 2 0 [(131071,17),(13520383,12),(23859103,6)]) else 
  if tag=27353 then (quote s 0 4 0 2 0 [(6007,43),(131071,30),(13520383,20),(23859103,10)]) else 
  if tag=20603 then (quote s 16777183 2 0 2 0 [(487,6),(6007,24),(155383,6),(13520383,11)]) else none
private def state254 : State := follow initial [383,487,607,751,1531]
private def pick254 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=828 then (quote s 8191 2 0 2 0 [(487,13),(607,10),(3301,11)]) else 
  if tag=801 then (quote s 15583 4 131070 2 0 [(607,34),(1531,13),(3301,38)]) else 
  if tag=47 then (quote s 16381 2 0 2 0 [(607,17),(1531,6),(3301,18)]) else 
  if tag=3622 then (quote s 131071 2 524286 2 0 [(127,5),(751,5),(1531,9),(19423,12)]) else 
  if tag=2274 then (quote s 0 4 131070 2 0 [(13,8),(487,31),(607,25),(1531,9),(8191,43)]) else 
  if tag=2426 then (quote s 19423 4 131070 2 0 [(1531,18),(3301,52)]) else 
  if tag=423 then (quote s 0 12 131070 2 0 [(607,125),(1531,47),(3301,138)]) else 
  if tag=1573 then (quote s 131071 4 524286 2 0 [(127,16),(751,16),(19423,41)]) else 
  if tag=278 then (quote s 0 2 524286 2 0 [(127,6),(751,6),(1531,12),(19423,16)]) else 
  if tag=1879 then (quote s 19423 12 131070 2 0 [(1531,67),(3301,197)]) else 
  if tag=2566 then (quote s 0 4 131070 256 0 [(1531,2654),(3301,7876),(8191,794),(19423,837)]) else 
  if tag=2629 then (quote s 26407 2 131070 2 0 [(1531,17),(19423,6)]) else 
  if tag=2716 then (quote s 48991 4 131070 2 0 [(1531,9),(19423,12),(26407,32)]) else 
  if tag=136 then (quote s 1048573 4 0 2 0 [(127,28),(751,12),(1663,38),(15583,37),(131071,17),(524287,5)]) else 
  if tag=2630 then (quote s 52813 4 131070 2 0 [(1531,13),(19423,18)]) else 
  if tag=1715 then (quote s 1689607 4 0 2 0 [(127,12),(751,17),(1663,28),(15583,54),(48991,5),(131071,25)]) else 
  if tag=3911 then (quote s 0 12 0 2 0 [(751,64),(15583,208),(48991,16),(131071,93)]) else 
  if tag=1066 then (quote s 0 4 0 2 0 [(751,10),(15583,32),(131071,15),(524287,61)]) else none
private def state255 : State := follow initial [383,487,607,751]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1805 then (quote s 6007 4 8190 2 0 [(487,15),(607,12)]) else 
  if tag=2559 then (quote s 0 2 8190 2 0 [(487,5),(751,11),(3301,5)]) else 
  if tag=1567 then (quote s 13520383 12 0 2 0 [(1213,6),(6007,87),(131071,60),(524287,254)]) else 
  if tag=3553 then (quote s 0 4 0 2 0 [(1213,7),(131071,66),(13520383,44)]) else none
private def state256 : State := follow initial [383,487,607,1213,1531,3061]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=3545 then (quote s 8191 4 131070 2 0 [(487,24),(3301,21),(6121,45)]) else 
  if tag=31188 then (quote s 0 2 0 2 0 [(487,11),(6121,20),(8191,15)]) else 
  if tag=7200 then (quote s 16381 4 131070 2 0 [(3301,47),(8191,5),(12241,32)]) else 
  if tag=32275 then (quote s 24481 4 131070 2 0 [(3301,68),(8191,7),(12241,11)]) else 
  if tag=14051 then (quote s 24481 4 131070 2 0 [(3301,66),(12241,11)]) else 
  if tag=11032 then (quote s 0 4 524286 2 0 [(47,21),(12241,40),(15583,6)]) else 
  if tag=19336 then (quote s 1994623 2 0 2 0 [(47,16),(15583,9),(16381,12),(24481,9),(26407,6)]) else 
  if tag=17867 then (quote s 0 4 0 2 0 [(47,66),(15583,17),(16381,6),(131071,8),(524287,32)]) else 
  if tag=9828 then (quote s 0 4 0 2 0 [(16381,17),(24481,45),(26407,28),(524287,23)]) else none
private def state257 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607,131071,524287,16777183]
private def pick257 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1907 then (quote s 319668511 2 2147483646 2 0 [(1213,17),(12241,12)]) else 
  if tag=3437 then (quote s 100278271 4 2147483646 2 0 [(1213,36),(1663,22),(6007,22),(12241,32),(67108351,18)]) else 
  if tag=1305 then (quote s 635961343 4 2147483646 2 0 [(127,11),(1213,5),(6007,9),(12241,42),(15607,7)]) else 
  if tag=3088 then (quote s 118786663 2 2147483646 2 0 [(1213,16),(1663,10),(12241,7),(67108351,14)]) else 
  if tag=2876 then (quote s 0 12 2147483646 16 0 [(127,92),(1213,525),(1663,898),(6007,930),(15607,57),(67108351,726)]) else 
  if tag=4089 then (quote s 2147483647 2 0 2 0 [(127,9),(1213,5),(6007,7),(12241,9),(15607,6)]) else 
  if tag=1602 then (quote s 2147483647 2 0 2 0 [(127,21),(1663,10),(12241,21)]) else 
  if tag=3244 then (quote s 2147483647 4 0 2 0 [(127,38),(6007,35),(12241,38),(15607,20)]) else 
  if tag=2317 then (quote s 2147483647 2 0 2 0 [(127,11),(1213,5),(6007,9),(15607,7)]) else 
  if tag=3582 then (quote s 0 2 0 2 0 [(127,12),(1213,5),(6007,10),(12241,12),(15607,7)]) else none
private def state258 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607,131071]
private def pick258 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=4883 then (quote s 1566847 4 0 2 0 [(127,39),(1663,47),(12241,10),(131071,22)]) else 
  if tag=652 then (quote s 2147483647 2 0 2 0 [(127,9),(6007,5),(12241,11),(131071,7)]) else 
  if tag=4562 then (quote s 49209343 12 2147483646 2 0 [(127,45),(1213,26),(1663,121),(6007,57),(12241,99),(131071,92)]) else 
  if tag=4625 then (quote s 54493183 4 0 2 0 [(1213,14),(1663,6),(12241,51),(131071,48)]) else 
  if tag=477 then (quote s 0 12 2147483646 2 0 [(1213,35),(1663,152),(12241,124),(131071,116)]) else 
  if tag=3223 then (quote s 3208880221 4 0 2 0 [(127,42),(1663,17),(6007,13),(12241,41),(131071,9)]) else 
  if tag=6624 then (quote s 2147483647 2 0 2 0 [(127,10),(1213,5),(6007,6),(12241,10)]) else 
  if tag=3830 then (quote s 0 2 0 2 0 [(127,12),(1213,5),(1663,6),(6007,7),(12241,15),(131071,8)]) else 
  if tag=569 then (quote s 0 2 0 2 0 [(127,14),(1213,6),(6007,9),(12241,14)]) else 
  if tag=5986 then (quote s 221458610167 4 0 2 0 [(127,18),(6007,36),(131071,31),(499423,23),(635961343,18)]) else none
private def state259 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6007,6121,12241,15607]
private def pick259 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2908 then (quote s 0 4 0 2 0 [(127,14),(1663,20),(391711,45),(524287,36)]) else 
  if tag=3983 then (quote s 0 2 0 2 0 [(127,8),(1663,8),(12241,17),(524287,16)]) else 
  if tag=985 then (quote s 3405823 4 0 2 0 [(1663,5),(6007,6),(308101,24),(524287,16),(783421,63)]) else 
  if tag=2344 then (quote s 6267367 2 0 2 0 [(6007,5),(308101,22),(524287,15)]) else none
private def state260 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,4194271,33554167]
private def pick260 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2610 then (quote s 1073733343 4 2147483646 2 0 [(751,26),(308101,29),(499423,7)]) else 
  if tag=27 then (quote s 802193407 2 2147483646 2 0 [(751,8),(308101,9),(33554167,14)]) else 
  if tag=2111 then (quote s 0 2 2147483646 2 0 [(24481,28),(33554167,6)]) else 
  if tag=2895 then (quote s 2523963391 2 0 2 0 [(8191,5),(24481,5),(308101,17),(63926143,20)]) else 
  if tag=3286 then (quote s 0 4 2147483646 2 0 [(751,19),(308101,21),(33554167,33),(63926143,5)]) else none
private def state261 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423,6152191,9859231]
private def pick261 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=7764 then (quote s 108973063 4 2147483646 2 0 [(24481,31),(6152191,35),(9859231,35)]) else 
  if tag=1565 then (quote s 315495391 4 2147483646 2 0 [(1663,7),(8191,7),(24481,57),(131071,9)]) else 
  if tag=536 then (quote s 315495391 4 2147483646 2 0 [(1663,7),(8191,8),(24481,61),(131071,10)]) else 
  if tag=4201 then (quote s 25667055487 2 0 2 0 [(24481,7),(131071,17),(499423,7),(196870111,19)]) else 
  if tag=10657 then (quote s 2147483647 2 0 4 0 [(6152191,19),(9859231,21),(63926143,35),(108973063,21)]) else 
  if tag=2072 then (quote s 0 2 0 2 0 [(24481,6),(131071,6),(6152191,5),(9859231,6),(63926143,9),(108973063,5)]) else none
private def state262 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,499423]
private def pick262 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=508 then (quote s 9859231 4 0 4 0 [(751,21),(1663,25),(8191,21),(24481,159),(131071,19),(499423,18)]) else 
  if tag=751 then (quote s 54493183 2 0 2 0 [(751,5),(1663,9),(8191,8),(24481,8),(499423,25)]) else 
  if tag=553 then (quote s 12534271 4 0 2 0 [(1663,28),(8191,7),(24481,7),(131071,21),(499423,20),(6152191,46)]) else 
  if tag=3945 then (quote s 12534271 2 0 2 0 [(751,8),(1663,10),(8191,8),(131071,8),(499423,7)]) else 
  if tag=1386 then (quote s 63926143 4 0 2 0 [(1663,18),(8191,18),(131071,56),(6152191,19)]) else 
  if tag=2375 then (quote s 49211527 2 0 2 0 [(1663,17),(131071,13),(499423,12),(9859231,5)]) else 
  if tag=2042 then (quote s 0 12 0 2 0 [(308101,287),(12534271,8),(63926143,59),(108973063,35),(196870111,8)]) else none
private def state263 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,4194271]
private def pick263 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2885 then (quote s 16777183 4 0 2 0 [(751,21),(1663,27),(8191,24),(24481,7),(4194271,44)]) else 
  if tag=3607 then (quote s 54493183 2 0 2 0 [(751,7),(1663,12),(8191,9),(24481,10),(9859231,12)]) else 
  if tag=341 then (quote s 33554167 4 0 2 0 [(751,36),(1663,45),(8191,39),(24481,11)]) else 
  if tag=1345 then (quote s 200548351 12 2147483646 16 0 [(751,500),(1663,35),(15607,357),(24481,601),(524287,35),(9859231,1526),(33554167,299)]) else 
  if tag=1726 then (quote s 49211527 2 0 2 0 [(751,5),(1663,34),(8191,8),(24481,8)]) else 
  if tag=3261 then (quote s 375067423 12 2147483646 2 0 [(751,47),(24481,159),(9859231,7),(33554167,80),(108973063,7)]) else 
  if tag=3025 then (quote s 0 4 2147483646 2 0 [(751,42),(15607,32),(33554167,26)]) else none
private def state264 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,308101,524287,6152191,9859231]
private def pick264 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1021 then (quote s 16777183 4 0 2 0 [(1663,33),(8191,8),(24481,8),(131071,25),(6152191,54),(9859231,9)]) else 
  if tag=1730 then (quote s 67108351 2 0 2 0 [(1663,11),(8191,11),(6152191,13),(9859231,13)]) else 
  if tag=54 then (quote s 54493183 2 0 4 0 [(1663,15),(8191,15),(24481,15),(131071,49),(6152191,17),(9859231,17)]) else 
  if tag=1931 then (quote s 67108351 4 0 16 0 [(1663,177),(8191,177),(24481,173),(9859231,195),(49217527,390)]) else 
  if tag=1576 then (quote s 108973063 2 0 2 0 [(6152191,19),(9859231,19),(67108351,8)]) else 
  if tag=2276 then (quote s 0 4 0 16 0 [(24481,165),(131071,546),(6152191,187),(9859231,186)]) else 
  if tag=3931 then (quote s 108973063 2 0 2 0 [(24481,17),(9859231,19),(67108351,8)]) else 
  if tag=1358 then (quote s 315495391 4 2147483646 2 0 [(24481,48),(67108351,47)]) else 
  if tag=855 then (quote s 200548351 4 2147483646 2 0 [(24481,24),(9859231,61),(67108351,24)]) else 
  if tag=791 then (quote s 0 12 2147483646 2 0 [(24481,138),(9859231,156),(67108351,61)]) else none
private def state265 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,49217527]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1652 then (quote s 98435053 12 2147483646 2 0 [(127,40),(1213,103),(1663,53),(24481,192),(131071,11),(524287,5),(2096893,36)]) else 
  if tag=134 then (quote s 802193407 4 2147483646 2 0 [(127,15),(1663,18),(24481,5),(131071,14),(524287,7)]) else 
  if tag=2082 then (quote s 0 2 2147483646 4 0 [(127,14),(1213,9),(1663,15),(131071,15),(2096893,9)]) else none
private def state266 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,54493183]
private def pick266 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3043 then (quote s 196870111 2 2147483646 2 0 [(127,6),(1213,10),(24481,29),(2096893,6)]) else 
  if tag=3447 then (quote s 2147483647 2 0 2 0 [(127,16),(1213,10),(24481,5),(131071,5),(2096893,10),(6152191,5),(63926143,9)]) else 
  if tag=376 then (quote s 0 12 2147483646 2 0 [(127,50),(1213,78),(24481,241),(131071,5),(2096893,45)]) else 
  if tag=3391 then (quote s 5087062417 4 0 2 0 [(127,22),(131071,24),(6152191,31),(63926143,57)]) else 
  if tag=2344 then (quote s 2147483647 2 0 2 0 [(127,23),(1213,15),(2096893,14),(6152191,7)]) else 
  if tag=1380 then (quote s 0 4 0 256 0 [(127,5962),(1213,3761),(24481,1483),(131071,2229),(2096893,3746),(6152191,1702),(63926143,3105)]) else 
  if tag=44 then (quote s 12599687167 2 0 2 0 [(1213,6),(6152191,6),(532610821,42)]) else 
  if tag=628 then (quote s 0 4 0 2 0 [(1213,13),(24481,8),(499423,8),(6152191,102),(54493183,6)]) else 
  if tag=2412 then (quote s 59700861463 4 0 2 0 [(127,6),(1213,25),(131071,76),(524287,15),(6152191,7),(54493183,15)]) else none
private def state267 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893,6152191,63926143,67108351]
private def pick267 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2492 then (quote s 2147483647 2 0 2 0 [(127,19),(6152191,6),(63926143,10)]) else 
  if tag=11303 then (quote s 802193407 4 2147483646 4 0 [(127,33),(1213,21),(1663,19),(524287,16),(2096893,21),(6152191,10),(63926143,18)]) else 
  if tag=3472 then (quote s 2147483647 2 0 2 0 [(127,16),(1663,9),(524287,8),(6152191,5),(63926143,9)]) else 
  if tag=10424 then (quote s 2147483647 2 0 2 0 [(127,14),(1213,9),(1663,8),(524287,7),(2096893,9),(63926143,7)]) else 
  if tag=2378 then (quote s 2147483647 2 0 2 0 [(127,12),(1663,6),(524287,6),(63926143,7)]) else 
  if tag=2451 then (quote s 1302287979007 2 0 2 0 [(127,6),(1213,16),(24481,6),(67108351,24),(196870111,9)]) else 
  if tag=6233 then (quote s 8182546303 4 0 2 0 [(1213,8),(6152191,66),(532610821,54)]) else 
  if tag=15474 then (quote s 6975114247 2 0 16 0 [(6152191,113),(63926143,206),(532610821,93)]) else 
  if tag=11428 then (quote s 6975114247 2 0 2 0 [(6152191,16),(63926143,28)]) else 
  if tag=10599 then (quote s 0 2 0 2 0 [(1663,13),(524287,13),(6152191,8),(63926143,15),(532610821,7)]) else 
  if tag=5388 then (quote s 0 2 0 2 0 [(1663,10),(524287,10),(6152191,7),(63926143,12),(532610821,6)]) else 
  if tag=797 then (quote s 0 2 0 2 0 [(127,24),(1663,14),(524287,11),(6152191,7),(63926143,12)]) else 
  if tag=2959 then (quote s 0 2 0 16 0 [(127,148),(1213,93),(1663,86),(524287,68),(2096893,93),(6152191,43),(63926143,77)]) else 
  if tag=5028 then (quote s 0 2 0 2 0 [(127,16),(1663,9),(524287,8),(6152191,5),(63926143,9)]) else 
  if tag=14460 then (quote s 21344762200063 2 0 16 0 [(127,154),(1663,103),(2096893,147),(8182546303,39),(6451039797247,34)]) else none
private def state268 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,2096893]
private def pick268 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4055 then (quote s 12534271 4 0 2 0 [(127,12),(1663,22),(24481,5),(131071,25),(499423,16),(524287,71)]) else 
  if tag=716 then (quote s 67108351 2 0 2 0 [(1213,6),(1663,6),(24481,14),(6152191,16)]) else 
  if tag=3093 then (quote s 0 12 2147483646 2 0 [(751,7),(1213,18),(24481,54),(131071,178),(499423,168)]) else 
  if tag=3759 then (quote s 54493183 4 0 2 0 [(24481,15),(131071,49),(499423,47)]) else 
  if tag=112 then (quote s 16777183 4 0 2 0 [(127,18),(751,6),(1663,37),(131071,42),(499423,27)]) else 
  if tag=1405 then (quote s 54493183 4 0 2 0 [(751,10),(1213,8),(1663,12),(131071,56),(499423,53)]) else 
  if tag=3941 then (quote s 196870111 2 2147483646 2 0 [(127,5),(1213,12),(1663,8),(24481,25),(2096893,5)]) else 
  if tag=627 then (quote s 63926143 2 0 2 0 [(24481,11),(131071,35)]) else 
  if tag=2280 then (quote s 196870111 2 0 2 0 [(127,5),(1213,12),(1663,8),(24481,24),(2096893,5),(67108351,11)]) else 
  if tag=855 then (quote s 63926143 2 0 2 0 [(131071,41)]) else 
  if tag=1754 then (quote s 0 12 2147483646 2 0 [(127,41),(1213,105),(1663,54),(24481,198),(131071,11),(524287,6),(2096893,37),(63926143,6)]) else 
  if tag=2341 then (quote s 200548351 2 2147483646 16 0 [(127,49),(1213,125),(1663,77),(24481,112),(2096893,49),(67108351,111)]) else 
  if tag=3057 then (quote s 200548351 2 2147483646 2 0 [(127,8),(24481,17),(2096893,8),(67108351,17)]) else 
  if tag=762 then (quote s 258204031 4 2147483646 2 0 [(127,19),(1213,30),(2096893,18),(67108351,41)]) else 
  if tag=1564 then (quote s 0 4 2147483646 16 0 [(127,161),(751,103),(1213,253),(2096893,149),(67108351,350)]) else none
private def state269 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447,4194271,6152191,6758431]
private def pick269 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2908 then (quote s 16777183 4 0 2 0 [(24481,8),(499423,23),(4194271,51),(6152191,52)]) else 
  if tag=1123 then (quote s 49217527 2 0 2 0 [(499423,31),(6152191,11)]) else 
  if tag=3882 then (quote s 49217527 2 0 2 0 [(24481,7),(499423,22),(6152191,8)]) else 
  if tag=943 then (quote s 63926143 2 2147483646 2 0 [(1213,9),(6152191,31),(33554167,6)]) else 
  if tag=3001 then (quote s 49217527 12 2147483646 2 0 [(1213,24),(24481,74),(499423,230),(6152191,83),(33554167,17)]) else 
  if tag=565 then (quote s 0 4 0 2 0 [(1213,7),(24481,20),(499423,61),(49217527,44)]) else 
  if tag=2155 then (quote s 2147483647 2 0 2 0 [(1213,5),(1048447,13),(6152191,7),(63926143,13)]) else 
  if tag=3700 then (quote s 98435053 2 2147483646 2 0 [(1213,9),(24481,28),(33554167,7)]) else 
  if tag=3884 then (quote s 12599687167 2 0 2 0 [(1213,10),(1048447,8),(6152191,7),(6758431,7),(12534271,16)]) else 
  if tag=47 then (quote s 0 4 0 4 0 [(1213,36),(1048447,97),(6152191,56),(12534271,13),(63926143,101)]) else none
private def state270 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048447]
private def pick270 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12488 then (quote s 6758431 2 0 2 0 [(751,12),(1213,12),(24481,21),(524287,11)]) else 
  if tag=3070 then (quote s 16777183 2 0 2 0 [(24481,6),(131071,18),(499423,17)]) else 
  if tag=10747 then (quote s 7287703 4 0 2 0 [(127,7),(24481,74),(131071,12),(499423,9),(524287,37)]) else 
  if tag=5320 then (quote s 7287703 4 0 2 0 [(1663,10),(24481,65),(499423,8),(524287,33),(4194271,17)]) else 
  if tag=346 then (quote s 6758431 2 0 2 0 [(1663,5),(24481,28),(524287,14),(6152191,7)]) else 
  if tag=14761 then (quote s 12534271 4 0 2 0 [(127,11),(24481,5),(131071,22),(499423,15),(524287,64),(6152191,33)]) else 
  if tag=14395 then (quote s 635961343 4 2147483646 2 0 [(751,33),(499423,9),(1048447,7)]) else 
  if tag=8655 then (quote s 12534271 2 0 2 0 [(127,6),(131071,8),(499423,6),(524287,27)]) else 
  if tag=8595 then (quote s 12534271 4 0 2 0 [(1663,16),(499423,12),(524287,52),(4194271,26),(6152191,27)]) else 
  if tag=15829 then (quote s 12534271 2 0 2 0 [(499423,5),(524287,23),(4194271,12)]) else 
  if tag=12779 then (quote s 12534271 2 0 2 0 [(1663,7),(499423,5),(524287,22),(4194271,11)]) else 
  if tag=12995 then (quote s 0 4 0 4 0 [(24481,141),(131071,17),(499423,16),(524287,70),(6152191,36)]) else 
  if tag=1162 then (quote s 12534271 12 0 2 0 [(24481,16),(499423,51),(524287,227),(4194271,114)]) else 
  if tag=8198 then (quote s 16777183 4 0 2 0 [(127,16),(131071,36),(499423,23),(6152191,52)]) else 
  if tag=9288 then (quote s 0 4 0 2 0 [(127,13),(131071,27),(499423,18),(524287,78)]) else 
  if tag=4738 then (quote s 16777183 2 0 2 0 [(1663,12),(499423,8),(4194271,18),(6152191,19)]) else 
  if tag=16246 then (quote s 0 4 0 2 0 [(1663,18),(499423,13),(524287,58),(4194271,29)]) else 
  if tag=3998 then (quote s 200548351 4 2147483646 2 0 [(751,15),(1213,36),(24481,50)]) else 
  if tag=15969 then (quote s 536866807 4 2147483646 2 0 [(751,14),(1213,33),(24481,46)]) else 
  if tag=14688 then (quote s 635961343 4 2147483646 4 0 [(127,30),(751,68),(1213,13),(499423,18),(1048447,15)]) else 
  if tag=14602 then (quote s 49217527 2 0 2 0 [(131071,21),(499423,20),(6152191,8)]) else 
  if tag=16264 then (quote s 0 12 0 2 0 [(1213,11),(1663,96),(499423,69),(4194271,156),(6152191,160)]) else 
  if tag=2037 then (quote s 635961343 12 2147483646 16 0 [(751,899),(1213,71),(131071,66),(1048447,193),(63926143,202)]) else 
  if tag=7198 then (quote s 635961343 4 2147483646 2 0 [(751,31),(499423,8),(1048447,7)]) else 
  if tag=12982 then (quote s 635961343 4 2147483646 2 0 [(751,17),(24481,58),(499423,5)]) else 
  if tag=4281 then (quote s 0 12 2147483646 2 0 [(1213,16),(131071,166),(499423,157),(49217527,114)]) else 
  if tag=564 then (quote s 2147483647 2 0 2 0 [(127,13),(751,8),(499423,8),(1048447,7)]) else 
  if tag=10750 then (quote s 802193407 2 2147483646 2 0 [(751,11)]) else none
private def state271 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071,499423,524287,1048573]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9210 then (quote s 49211527 2 0 2 0 [(1213,7),(8191,7),(24481,6),(131071,18),(499423,17)]) else 
  if tag=15860 then (quote s 7287703 2 0 2 0 [(127,5),(751,5),(8191,5),(24481,37),(131071,5),(499423,5)]) else 
  if tag=15960 then (quote s 7287703 2 0 2 0 [(751,5),(1663,5),(8191,5),(24481,33),(4194271,9)]) else 
  if tag=10209 then (quote s 12534271 4 0 2 0 [(751,23),(1213,9),(8191,28),(24481,7),(499423,22),(4194271,49)]) else 
  if tag=11521 then (quote s 12534271 2 0 2 0 [(127,7),(131071,10),(499423,8),(6152191,17)]) else 
  if tag=10423 then (quote s 1574961151 4 2147483646 4 0 [(751,17),(8191,26),(131071,26),(499423,17),(1048573,46)]) else 
  if tag=9584 then (quote s 0 12 0 2 0 [(127,24),(24481,314),(131071,56),(499423,35)]) else 
  if tag=9404 then (quote s 12534271 2 0 2 0 [(1663,8),(499423,6),(4194271,13),(6152191,14)]) else 
  if tag=14725 then (quote s 7287703 12 0 2 0 [(751,30),(1213,12),(8191,38),(24481,266),(499423,30),(4194271,67)]) else 
  if tag=5575 then (quote s 0 4 0 2 0 [(1663,14),(24481,86),(499423,10),(4194271,22)]) else 
  if tag=6223 then (quote s 0 2 0 2 0 [(24481,35),(131071,5),(6152191,9)]) else 
  if tag=6502 then (quote s 0 2 0 16 0 [(24481,52),(131071,170),(499423,161)]) else 
  if tag=410 then (quote s 200548351 4 2147483646 2 0 [(127,9),(24481,66),(1048573,14)]) else 
  if tag=3606 then (quote s 12534271 12 0 2 0 [(1213,29),(8191,26),(24481,22),(499423,67),(4194271,151),(6152191,155)]) else 
  if tag=8213 then (quote s 0 4 0 2 0 [(127,16),(1213,10),(8191,10),(131071,36),(499423,23),(6152191,52)]) else 
  if tag=14214 then (quote s 0 2 0 2 0 [(1663,12),(499423,8),(4194271,18),(6152191,19)]) else 
  if tag=11359 then (quote s 49217527 4 0 2 0 [(1213,26),(8191,24),(499423,61),(6152191,22)]) else 
  if tag=10605 then (quote s 79485463 2 2147483646 2 0 [(1213,9),(6152191,31),(33554167,6)]) else 
  if tag=2624 then (quote s 0 4 2147483646 2 0 [(127,10),(751,22),(1048573,16),(33554167,37),(63926143,5)]) else 
  if tag=2565 then (quote s 8182546303 2 0 2 0 [(6152191,33),(12534271,8)]) else 
  if tag=15016 then (quote s 8182546303 2 0 2 0 [(1213,5),(8191,5),(6152191,37),(12534271,8)]) else 
  if tag=8596 then (quote s 12599687167 2 0 2 0 [(1213,9),(8191,9),(6152191,10),(6758431,7),(12534271,17)]) else 
  if tag=10178 then (quote s 12599687167 2 0 2 0 [(1213,10),(8191,10),(6152191,10),(6758431,7),(12534271,18),(33554167,7)]) else 
  if tag=5078 then (quote s 1642891968511 2 0 2 0 [(1213,23),(8191,14),(1048573,7),(12534271,14)]) else 
  if tag=9410 then (quote s 1642891968511 4 0 2 0 [(8191,38),(1048573,19),(12534271,38),(65583814423,20)]) else 
  if tag=10128 then (quote s 1642891968511 4 0 2 0 [(8191,45),(12534271,40),(33554167,9),(65583814423,22)]) else none
private def state272 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,131071]
private def pick272 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14116 then (quote s 524287 2 0 2 0 [(127,9),(1663,9),(8191,28),(131071,5)]) else 
  if tag=15168 then (quote s 1689607 2 0 2 0 [(127,7),(751,10),(1213,5),(1663,16),(24481,8),(131071,14)]) else 
  if tag=14597 then (quote s 1048447 2 0 2 0 [(751,7),(1663,11),(24481,6),(131071,10)]) else 
  if tag=14159 then (quote s 1048447 4 0 2 0 [(127,25),(751,10),(1213,5),(1663,34),(24481,8),(131071,15),(524287,62)]) else 
  if tag=10711 then (quote s 9859231 4 0 2 0 [(751,9),(1663,11),(8191,9),(24481,67),(131071,8),(524287,33)]) else 
  if tag=12939 then (quote s 1689607 2 0 16 0 [(127,64),(751,88),(1213,40),(1663,146),(24481,69),(131071,129),(524287,35)]) else 
  if tag=2275 then (quote s 2096893 4 0 2 0 [(751,22),(1663,37),(24481,18),(131071,33),(308101,13)]) else 
  if tag=15524 then (quote s 0 2 0 2 0 [(751,13),(1213,6),(24481,11),(131071,19)]) else 
  if tag=15133 then (quote s 1689607 2 0 2 0 [(127,5),(751,7),(1663,11),(24481,5),(131071,10),(1048447,20)]) else 
  if tag=7443 then (quote s 1689607 2 0 2 0 [(127,5),(751,7),(1663,12),(24481,6),(131071,10),(1048447,21)]) else 
  if tag=11850 then (quote s 33554167 4 0 2 0 [(1213,15),(1663,61),(8191,22),(24481,14)]) else 
  if tag=4469 then (quote s 0 4 0 2 0 [(751,32),(1213,15),(24481,25),(131071,46),(524287,13)]) else 
  if tag=14342 then (quote s 2096893 2 0 2 0 [(127,8),(751,11),(1213,5),(1663,18),(24481,9),(131071,16)]) else 
  if tag=5898 then (quote s 3405823 12 0 2 0 [(751,102),(1663,13),(24481,80),(131071,150),(308101,60)]) else 
  if tag=14689 then (quote s 0 2 0 2 0 [(751,8),(24481,6),(131071,11),(1048447,23)]) else 
  if tag=2058 then (quote s 0 2 0 2 0 [(751,8),(24481,7),(131071,12),(1048447,25)]) else 
  if tag=7005 then (quote s 12534271 4 0 2 0 [(1663,18),(8191,5),(24481,5),(131071,14),(524287,58),(6152191,30)]) else 
  if tag=9973 then (quote s 12534271 2 0 2 0 [(751,6),(1663,7),(8191,6),(131071,6),(524287,23)]) else 
  if tag=14138 then (quote s 79485463 2 0 2 0 [(1213,7),(1663,16),(8191,14),(24481,15)]) else 
  if tag=12199 then (quote s 2096893 2 0 2 0 [(751,15),(1213,7),(24481,12),(131071,22)]) else 
  if tag=7221 then (quote s 3405823 4 0 2 0 [(127,21),(751,29),(1213,13),(1663,21),(24481,23),(131071,43)]) else 
  if tag=15184 then (quote s 4194271 12 0 2 0 [(751,155),(24481,122),(131071,15),(308101,90)]) else 
  if tag=11157 then (quote s 49211527 12 2147483646 2 0 [(751,30),(8191,5),(15607,23),(24481,84),(131071,277),(308101,12)]) else 
  if tag=15211 then (quote s 16777183 2 0 2 0 [(1663,14),(131071,11),(6152191,23)]) else 
  if tag=5490 then (quote s 0 4 0 2 0 [(751,16),(1663,20),(8191,17),(131071,15),(524287,63),(9859231,5)]) else 
  if tag=14416 then (quote s 200548351 2 2147483646 16 0 [(1213,107),(24481,149),(190753,33),(33554167,74)]) else 
  if tag=1442 then (quote s 4194271 4 0 2 0 [(751,50),(1213,23),(24481,39),(131071,5)]) else 
  if tag=13724 then (quote s 0 4 0 2 0 [(751,38),(1213,17),(24481,30),(131071,56)]) else 
  if tag=15428 then (quote s 49217527 2 0 2 0 [(1663,24),(8191,6),(131071,18),(6152191,7)]) else 
  if tag=3785 then (quote s 54493183 2 0 4 0 [(1663,15),(8191,15),(131071,48),(49217527,33)]) else 
  if tag=7123 then (quote s 33554167 4 0 2 0 [(24481,13),(6152191,89),(9859231,14)]) else 
  if tag=6281 then (quote s 49217527 2 0 2 0 [(24481,12),(6152191,13),(9859231,13)]) else 
  if tag=631 then (quote s 98435053 12 2147483646 2 0 [(24481,151),(9859231,170),(33554167,34)]) else none
private def state273 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481,262111,308101,499423,524221,524287,6152191]
private def pick273 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=83 then (quote s 16777183 2 0 2 0 [(1663,14),(499423,10),(6152191,23)]) else 
  if tag=2683 then (quote s 63926143 4 2147483646 2 0 [(24481,32),(6152191,36),(9859231,36)]) else 
  if tag=2101 then (quote s 49217527 4 0 2 0 [(1663,52),(24481,12),(499423,38),(6152191,14)]) else 
  if tag=1532 then (quote s 54493183 4 0 2 0 [(24481,18),(499423,54),(49217527,39)]) else 
  if tag=713 then (quote s 2147483647 4 0 2 0 [(1663,14),(308101,76),(524287,14),(63926143,16)]) else 
  if tag=2063 then (quote s 2523963391 2 0 2 0 [(1663,11),(308101,11),(524287,11),(63926143,13)]) else none
private def state274 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191,12241,15607,24481]
private def pick274 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=916 then (quote s 0 2 0 2 0 [(127,6),(1663,6),(8191,17),(524287,11)]) else 
  if tag=3671 then (quote s 0 12 0 2 0 [(1663,37),(8191,206),(24481,18),(524287,137)]) else 
  if tag=2483 then (quote s 12534271 2 0 2 0 [(1663,9),(499423,7),(524287,29)]) else 
  if tag=913 then (quote s 0 12 0 2 0 [(751,40),(1663,66),(24481,32),(308101,24),(524287,250)]) else 
  if tag=3174 then (quote s 0 12 0 2 0 [(751,39),(1663,64),(24481,31),(308101,23),(524287,240)]) else 
  if tag=108 then (quote s 0 4 0 2 0 [(127,23),(751,10),(1213,5),(1663,32),(24481,8),(524287,58)]) else 
  if tag=3116 then (quote s 12534271 2 0 2 0 [(1663,10),(499423,7),(524287,31)]) else 
  if tag=3487 then (quote s 54493183 2 0 2 0 [(751,6),(1663,6),(499423,26),(9859231,10)]) else none
private def state275 : State := follow initial [383,607,751,1213,1531,1663,1951,3061,6121,8191]
private def pick275 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=24814 then (quote s 16381 4 131070 2 0 [(1951,7),(8191,10),(12241,63)]) else 
  if tag=30295 then (quote s 97927 2 131070 256 0 [(127,525),(1213,525),(1951,863),(12241,825)]) else 
  if tag=32053 then (quote s 0 12 131070 2 0 [(127,41),(751,15),(1213,30),(1663,6),(1951,50)]) else 
  if tag=24509 then (quote s 0 2 524286 2 0 [(127,6),(751,5),(1213,6),(8191,14),(12241,9),(15607,5)]) else 
  if tag=16880 then (quote s 0 2 524286 2 0 [(127,9),(751,6),(1213,8),(8191,17),(15607,6)]) else 
  if tag=29743 then (quote s 0 2 0 2 0 [(127,8),(1663,9),(1951,7),(524287,17)]) else 
  if tag=19072 then (quote s 0 4 0 2 0 [(751,23),(1663,37),(16381,7),(24481,18),(131071,33),(308101,13)]) else 
  if tag=31472 then (quote s 3405823 4 0 2 0 [(1951,57),(16381,7),(24481,19),(131071,34),(524287,9)]) else 
  if tag=25965 then (quote s 1048573 2 0 2 0 [(127,17),(751,7),(1663,23),(24481,6),(131071,10)]) else 
  if tag=22863 then (quote s 0 4 0 2 0 [(751,10),(1663,16),(1951,24),(24481,8),(131071,14),(308101,6),(524287,60)]) else 
  if tag=13391 then (quote s 4194271 2 0 2 0 [(1213,7),(1663,5),(1951,7),(16381,11),(24481,28)]) else 
  if tag=22054 then (quote s 1689607 2 0 2 0 [(127,8),(751,11),(1213,5),(1663,18),(24481,9),(131071,16)]) else 
  if tag=27723 then (quote s 3995647 2 0 2 0 [(16381,5),(24481,12),(131071,22),(524287,6)]) else 
  if tag=27351 then (quote s 0 2 0 16 0 [(751,118),(1213,53),(16381,35),(24481,93),(131071,173)]) else 
  if tag=4927 then (quote s 12534271 12 0 2 0 [(1213,77),(1951,124),(16381,170),(24481,16),(131071,53)]) else 
  if tag=32538 then (quote s 12534271 2 0 2 0 [(1663,10),(16381,23),(131071,8)]) else 
  if tag=30989 then (quote s 12534271 4 0 16 0 [(1213,170),(1663,140),(1951,233),(16381,341),(24481,33),(4194271,227)]) else 
  if tag=23464 then (quote s 0 2 0 4 0 [(16381,11),(24481,30),(131071,55),(524287,15)]) else 
  if tag=31671 then (quote s 33548287 2 0 2 0 [(1663,14),(1951,9),(16381,9),(4194271,23)]) else none
private def state276 : State := follow initial [383,607,751,1213,1531]
private def pick276 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=26886 then (quote s 3061 2 8190 2 0 [(13,11),(127,11),(751,7)]) else 
  if tag=23437 then (quote s 3061 12 8190 2 0 [(13,83),(127,83),(751,51),(1531,7),(1951,20)]) else 
  if tag=32558 then (quote s 3301 2 8190 2 0 [(751,8),(3061,14)]) else 
  if tag=4421 then (quote s 3061 12 8190 2 0 [(751,89),(1531,13),(1951,35)]) else 
  if tag=9857 then (quote s 6007 4 8190 16 0 [(61,48),(127,42),(3061,336)]) else 
  if tag=20347 then (quote s 6007 4 8190 2 0 [(1951,9),(3061,39)]) else 
  if tag=24489 then (quote s 0 2 8190 16 0 [(751,65),(3061,114)]) else 
  if tag=20996 then (quote s 8191 4 131070 2 0 [(1951,30),(6121,65)]) else 
  if tag=20743 then (quote s 8191 2 0 2 0 [(1951,7),(3301,7),(6121,15)]) else 
  if tag=26005 then (quote s 8191 2 0 4 0 [(1951,19),(3301,19),(6121,41)]) else 
  if tag=4101 then (quote s 0 4 0 16 0 [(1951,151),(3301,156),(6121,337),(8191,252)]) else 
  if tag=12304 then (quote s 0 2 0 2 0 [(61,7),(127,6),(6121,22),(8191,17)]) else 
  if tag=19358 then (quote s 0 2 0 2 0 [(1951,9),(6121,19),(8191,14)]) else 
  if tag=87 then (quote s 131071 4 524286 2 0 [(127,15),(1213,15),(1951,24),(6121,12),(8191,33)]) else 
  if tag=7459 then (quote s 12241 12 131070 2 0 [(1951,85),(3301,88),(8191,142)]) else 
  if tag=1407 then (quote s 16381 2 0 2 0 [(3301,20),(12241,14)]) else 
  if tag=17219 then (quote s 16381 4 131070 4 0 [(3301,105),(8191,11),(12241,71)]) else 
  if tag=9431 then (quote s 262111 4 524286 2 0 [(127,25),(1213,24),(1663,5),(6121,19),(8191,15)]) else 
  if tag=23248 then (quote s 0 4 524286 2 0 [(127,24),(1213,24),(1663,5),(6121,19),(262111,16)]) else 
  if tag=30051 then (quote s 24481 12 131070 256 0 [(3301,29841),(12241,4694),(15607,1052)]) else 
  if tag=8823 then (quote s 308101 2 524286 4 0 [(6121,23),(262111,20)]) else 
  if tag=11629 then (quote s 0 4 524286 2 0 [(6121,26),(262111,22)]) else none
private def state277 : State := follow initial [383]
private def pick277 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1136 then (quote s 607 4 8190 2 0 [(13,16),(47,41),(61,21),(127,7),(383,27)]) else 
  if tag=677 then (quote s 751 2 0 2 0 [(13,12),(127,5),(383,20)]) else 
  if tag=1928 then (quote s 1213 2 0 2 0 [(13,11),(61,14),(127,5),(383,18)]) else 
  if tag=3099 then (quote s 1531 2 8190 2 0 [(13,15),(61,20),(127,6)]) else 
  if tag=300 then (quote s 1663 4 8190 2 0 [(13,20),(127,20),(487,6),(607,5),(1531,42)]) else 
  if tag=3183 then (quote s 1663 2 8190 2 0 [(13,9),(127,9),(751,6),(1531,18)]) else 
  if tag=782 then (quote s 1951 2 8190 2 0 [(13,8),(127,8),(751,5),(1531,16)]) else 
  if tag=3672 then (quote s 1663 2 8190 2 0 [(13,6),(61,21),(127,6),(1531,13)]) else 
  if tag=1080 then (quote s 0 4 8190 2 0 [(487,7),(751,14),(1531,49)]) else 
  if tag=2985 then (quote s 1951 2 8190 2 0 [(751,6),(1531,20)]) else 
  if tag=3086 then (quote s 0 2 8190 16 0 [(13,70),(127,70),(751,43),(1531,150)]) else 
  if tag=3489 then (quote s 0 4 8190 2 0 [(607,6),(751,15),(1531,52),(1951,6)]) else 
  if tag=1856 then (quote s 0 4 8190 2 0 [(487,10),(607,8),(3061,39)]) else 
  if tag=1658 then (quote s 308101 2 524286 2 0 [(47,8),(1663,5),(12241,16)]) else 
  if tag=341 then (quote s 0 4 524286 2 0 [(47,22),(127,24),(1213,24),(1663,8),(15583,5)]) else 
  if tag=1842 then (quote s 308101 4 524286 16 0 [(47,245),(127,49),(487,41),(1213,41),(1663,82)]) else 
  if tag=500 then (quote s 0 2 524286 4 0 [(47,17),(1663,9),(12241,31)]) else none
private def pick278 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=377 then (quote s 607 2 0 2 7 [(13,6),(19,6),(47,15),(61,8),(127,5)]) else 
  if tag=1671 then (quote s 15493 4 131070 2 0 [(13,7),(47,13),(61,24),(113,44)]) else 
  if tag=3612 then (quote s 607 2 0 2 0 [(13,8),(61,11),(281,13)]) else 
  if tag=3507 then (quote s 607 2 0 2 9 [(13,7),(19,7),(47,19),(127,7)]) else 
  if tag=3508 then (quote s 0 2 0 16 0 [(13,47),(19,206),(61,64),(563,33)]) else 
  if tag=3724 then (quote s 0 2 0 4 13 [(13,14),(47,35),(61,18),(127,13),(607,17)]) else 
  if tag=2729 then (quote s 1123 4 8190 2 0 [(13,23),(61,31),(127,9),(607,28)]) else 
  if tag=389 then (quote s 751 2 0 2 9 [(13,10),(127,9),(607,12)]) else 
  if tag=2078 then (quote s 0 2 0 2 0 [(13,12),(127,5),(563,9),(607,16)]) else 
  if tag=1536 then (quote s 0 12 8190 16 554 [(13,585),(127,595),(487,72),(607,733),(751,146)]) else 
  if tag=2908 then (quote s 6007 4 8190 2 0 [(487,13),(607,11)]) else 
  if tag=844 then (quote s 3301 2 8190 2 0 [(487,6),(607,5)]) else 
  if tag=2507 then (quote s 0 2 0 2 0 [(47,19),(113,8),(524287,10)]) else 
  if tag=1741 then (quote s 0 4 131070 2 0 [(487,23),(607,19),(3301,21),(8191,33)]) else 
  if tag=982 then (quote s 0 2 131070 2 0 [(1123,9),(8191,7),(19423,8)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state277,state32,state164,state176,state145,state172,state232,state54] := by
  have checked7 : impossible state7 := replay [] True.intro pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [state8,state9,state11] ⟨checked8,checked9,checked11,True.intro⟩ pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [] True.intro pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state17] ⟨checked17,True.intro⟩ pick18 state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state15,state16,state18] ⟨checked15,checked16,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro pick20 state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state19,state20] ⟨checked19,checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state21] ⟨checked21,True.intro⟩ pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [] True.intro pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state23,state24,state25] ⟨checked23,checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state26,state27,state28] ⟨checked26,checked27,checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [state30] ⟨checked30,True.intro⟩ pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state7,state12,state13,state14,state22,state29,state31] ⟨checked7,checked12,checked13,checked14,checked22,checked29,checked31,True.intro⟩ pick32 state32 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro pick54 state54 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [state144] ⟨checked144,True.intro⟩ pick145 state145 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [state161] ⟨checked161,True.intro⟩ pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [] True.intro pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [state160,state162,state163] ⟨checked160,checked162,checked163,True.intro⟩ pick164 state164 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [] True.intro pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro pick175 state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state174,state175] ⟨checked174,checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro pick232 state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [] True.intro pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro pick235 state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [] True.intro pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [state237] ⟨checked237,True.intro⟩ pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state236,state238,state239,state240] ⟨checked236,checked238,checked239,checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [state242] ⟨checked242,True.intro⟩ pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [] True.intro pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state244] ⟨checked244,True.intro⟩ pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state243,state245,state246] ⟨checked243,checked245,checked246,True.intro⟩ pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state247] ⟨checked247,True.intro⟩ pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [state234,state235,state241,state249] ⟨checked234,checked235,checked241,checked249,True.intro⟩ pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [] True.intro pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [] True.intro pick252 state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [state251,state252] ⟨checked251,checked252,True.intro⟩ pick253 state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [state250,state253] ⟨checked250,checked253,True.intro⟩ pick254 state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state233,state254] ⟨checked233,checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro pick256 state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [state258] ⟨checked258,True.intro⟩ pick259 state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [] True.intro pick261 state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state260,state261] ⟨checked260,checked261,True.intro⟩ pick262 state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro pick263 state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [] True.intro pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [] True.intro pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro pick267 state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [state265,state266,state267] ⟨checked265,checked266,checked267,True.intro⟩ pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state268,state269] ⟨checked268,checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [state262,state263,state264,state270,state271] ⟨checked262,checked263,checked264,checked270,checked271,True.intro⟩ pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [state272,state273] ⟨checked272,checked273,True.intro⟩ pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state274] ⟨checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [state259,state275] ⟨checked259,checked275,True.intro⟩ pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state255,state256,state276] ⟨checked255,checked256,checked276,True.intro⟩ pick277 state277 (by decide +kernel)
  exact ⟨checked277,checked32,checked164,checked176,checked145,checked172,checked232,checked54,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state101,state50,state152,state108,state170,state158,state229,state230,state219] := by
  have checked33 : impossible state33 := replay [] True.intro pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state33,state34] ⟨checked33,checked34,True.intro⟩ pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state35] ⟨checked35,True.intro⟩ pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro pick37 state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state37] ⟨checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state39] ⟨checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [state40] ⟨checked40,True.intro⟩ pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state43] ⟨checked43,True.intro⟩ pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state44] ⟨checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state46] ⟨checked46,True.intro⟩ pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state45,state47] ⟨checked45,checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state48] ⟨checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state36,state38,state41,state42,state49] ⟨checked36,checked38,checked41,checked42,checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [state55,state56] ⟨checked55,checked56,True.intro⟩ pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state60] ⟨checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state63,state64,state65] ⟨checked63,checked64,checked65,True.intro⟩ pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state68] ⟨checked68,True.intro⟩ pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state62,state66,state67,state69] ⟨checked62,checked66,checked67,checked69,True.intro⟩ pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro pick71 state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro pick72 state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state72,state73] ⟨checked72,checked73,True.intro⟩ pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [state74] ⟨checked74,True.intro⟩ pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [state76] ⟨checked76,True.intro⟩ pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ pick78 state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [state79] ⟨checked79,True.intro⟩ pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [state80] ⟨checked80,True.intro⟩ pick81 state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro pick82 state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state78,state81,state82] ⟨checked78,checked81,checked82,True.intro⟩ pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [] True.intro pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state84] ⟨checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [state86,state87] ⟨checked86,checked87,True.intro⟩ pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state89] ⟨checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state85,state88,state90] ⟨checked85,checked88,checked90,True.intro⟩ pick91 state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state71,state75,state83,state91] ⟨checked71,checked75,checked83,checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [] True.intro pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state94,state95] ⟨checked94,checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [state97] ⟨checked97,True.intro⟩ pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state96,state98] ⟨checked96,checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state57,state59,state61,state70,state92,state93,state100] ⟨checked57,checked59,checked61,checked70,checked92,checked93,checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state102] ⟨checked102,True.intro⟩ pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state103] ⟨checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state104] ⟨checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro pick106 state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [] True.intro pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state105,state106,state107] ⟨checked105,checked106,checked107,True.intro⟩ pick108 state108 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state147] ⟨checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state146,state148,state149] ⟨checked146,checked148,checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state151] ⟨checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state155,state156] ⟨checked155,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [state157] ⟨checked157,True.intro⟩ pick158 state158 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [] True.intro pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state166] ⟨checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state165,state167] ⟨checked165,checked167,True.intro⟩ pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro pick169 state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [state168,state169] ⟨checked168,checked169,True.intro⟩ pick170 state170 (by decide +kernel)
  have checked219 : impossible state219 := replay [] True.intro pick219 state219 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state227] ⟨checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state228] ⟨checked228,True.intro⟩ pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [] True.intro pick230 state230 (by decide +kernel)
  exact ⟨checked101,checked50,checked152,checked108,checked170,checked158,checked229,checked230,checked219,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state217,state143,state6,state224,state53,state154,state171,state231] := by
  have checked0 : impossible state0 := replay [] True.intro pick0 state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [] True.intro pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state2,state3] ⟨checked2,checked3,True.intro⟩ pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state0,state1,state4] ⟨checked0,checked1,checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [state5] ⟨checked5,True.intro⟩ pick6 state6 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state52] ⟨checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [state111] ⟨checked111,True.intro⟩ pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state112,state113] ⟨checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state114,state115,state116] ⟨checked114,checked115,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state109,state110,state117,state118] ⟨checked109,checked110,checked117,checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state120] ⟨checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state123] ⟨checked123,True.intro⟩ pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state125] ⟨checked125,True.intro⟩ pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [state126] ⟨checked126,True.intro⟩ pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state124,state127] ⟨checked124,checked127,True.intro⟩ pick128 state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [state130] ⟨checked130,True.intro⟩ pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [] True.intro (fun _ => none) state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro pick133 state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [state133,state134] ⟨checked133,checked134,True.intro⟩ pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state135,state136] ⟨checked135,checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state132,state137] ⟨checked132,checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state131,state138,state139,state140] ⟨checked131,checked138,checked139,checked140,True.intro⟩ pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state119,state121,state122,state128,state129,state141,state142] ⟨checked119,checked121,checked122,checked128,checked129,checked141,checked142,True.intro⟩ pick143 state143 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro pick171 state171 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro pick177 state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [] True.intro pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro pick180 state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state180] ⟨checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [] True.intro pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [state183] ⟨checked183,True.intro⟩ pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state184] ⟨checked184,True.intro⟩ pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [state186] ⟨checked186,True.intro⟩ pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [state178,state179,state181,state182,state185,state187,state189] ⟨checked178,checked179,checked181,checked182,checked185,checked187,checked189,True.intro⟩ pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [] True.intro pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [state192] ⟨checked192,True.intro⟩ pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state193] ⟨checked193,True.intro⟩ pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state191,state194,state195] ⟨checked191,checked194,checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state197] ⟨checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [] True.intro pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro pick200 state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [state198,state199,state200] ⟨checked198,checked199,checked200,True.intro⟩ pick201 state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state201,state202] ⟨checked201,checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [state204] ⟨checked204,True.intro⟩ pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state205] ⟨checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [] True.intro pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state209,state210] ⟨checked209,checked210,True.intro⟩ pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro pick212 state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state211,state212] ⟨checked211,checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state208,state213,state214] ⟨checked208,checked213,checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro pick216 state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state177,state190,state196,state203,state206,state215,state216] ⟨checked177,checked190,checked196,checked203,checked206,checked215,checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [state222] ⟨checked222,True.intro⟩ pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state220,state221,state223] ⟨checked220,checked221,checked223,True.intro⟩ pick224 state224 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  exact ⟨checked217,checked143,checked6,checked224,checked53,checked154,checked171,checked231,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked277 : impossible state277 := @group0.1
  have checked32 : impossible state32 := @group0.2.1
  have checked164 : impossible state164 := @group0.2.2.1
  have checked176 : impossible state176 := @group0.2.2.2.1
  have checked145 : impossible state145 := @group0.2.2.2.2.1
  have checked172 : impossible state172 := @group0.2.2.2.2.2.1
  have checked232 : impossible state232 := @group0.2.2.2.2.2.2.1
  have checked54 : impossible state54 := @group0.2.2.2.2.2.2.2.1
  have checked101 : impossible state101 := @group1.1
  have checked50 : impossible state50 := @group1.2.1
  have checked152 : impossible state152 := @group1.2.2.1
  have checked108 : impossible state108 := @group1.2.2.2.1
  have checked170 : impossible state170 := @group1.2.2.2.2.1
  have checked158 : impossible state158 := @group1.2.2.2.2.2.1
  have checked229 : impossible state229 := @group1.2.2.2.2.2.2.1
  have checked230 : impossible state230 := @group1.2.2.2.2.2.2.2.1
  have checked219 : impossible state219 := @group1.2.2.2.2.2.2.2.2.1
  have checked217 : impossible state217 := @group2.1
  have checked143 : impossible state143 := @group2.2.1
  have checked6 : impossible state6 := @group2.2.2.1
  have checked224 : impossible state224 := @group2.2.2.2.1
  have checked53 : impossible state53 := @group2.2.2.2.2.1
  have checked154 : impossible state154 := @group2.2.2.2.2.2.1
  have checked171 : impossible state171 := @group2.2.2.2.2.2.2.1
  have checked231 : impossible state231 := @group2.2.2.2.2.2.2.2.1
  have checked153 : impossible state153 := replay [state53,state54,state101,state108,state143,state145,state152] ⟨checked53,checked54,checked101,checked108,checked143,checked145,checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked159 : impossible state159 := replay [state32,state50,state153,state154,state158] ⟨checked32,checked50,checked153,checked154,checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked218 : impossible state218 := replay [state171,state172,state176,state217] ⟨checked171,checked172,checked176,checked217,True.intro⟩ pick218 state218 (by decide +kernel)
  have checked225 : impossible state225 := replay [state218,state219,state224] ⟨checked218,checked219,checked224,True.intro⟩ pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [state164,state170,state225] ⟨checked164,checked170,checked225,True.intro⟩ pick226 state226 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state6,state159,state226,state229,state230,state231,state232,state277] ⟨checked6,checked159,checked226,checked229,checked230,checked231,checked232,checked277,True.intro⟩ pick278 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT127WF.Search

namespace OMA.SuppliersT127WF.Search
/-- This prime alternative contradicts the exact product balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h19 : 19∈P) (h31 : 31∈P)
    (h37 : 37∉P)
    (h47 : 47∈P) (h61 : 61∈P) (primeChoice : 127∈P) (other : 103∉P) : False := by
  have known : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact base (by decide)
  let C : Conditions a P := ⟨pr,known,ends,eqn,h13,h37,other⟩
  exact checkedInitial C ha core (start C)

end OMA.SuppliersT127WF.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1.H3 := by
  intro a P
  exact @OMA.SuppliersT127WF.Search.branch_impossible a P
