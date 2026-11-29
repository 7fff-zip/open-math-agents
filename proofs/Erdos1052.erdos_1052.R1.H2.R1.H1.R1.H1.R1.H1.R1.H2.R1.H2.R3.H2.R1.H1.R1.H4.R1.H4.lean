import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H4.

/-!
Credit: @epowell40. The normalization in the 17 branch follows @Saevarl
and @aroth01. @LeviathOfNoesia identified the starting ledger in this case.
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT4004.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,13,17,23,137,547}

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
  closedEnds : ∀ p ∈ P, ¬17 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  hasThirteen : 13 ∈ P
  no19 : 19∉P
  no47 : 47∉P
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
  (decide (547<q) || decide (q∉core ∧ q≠19 ∧ q≠47 ∧ q≠103)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have n19 : p≠19 := fun h => C.no19 (h ▸ pP)
  have n47 : p≠47 := fun h => C.no47 (h ▸ pP)
  have n103 : p≠103 := fun h => C.no103 (h ▸ pP)
  simp [keep,pc,no,n19,n47,n103]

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

def initial : State := ⟨3,[5,13],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT4004.Search

namespace OMA.SuppliersT4004.Search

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

end OMA.SuppliersT4004.Search


namespace OMA.SuppliersT4004.Search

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

end OMA.SuppliersT4004.Search


namespace OMA.SuppliersT4004.Search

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

def smartWalk (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && (branches factor s k).all (smartWalk factor pick stop d)
    | some o => offerOK factor s o && (branches factor s o.k).all (smartWalk factor pick stop d)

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
        exact branch_sound factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor ok (fun t ht => ih t (List.all_eq_true.mp cont t ht))

end OMA.SuppliersT4004.Search

namespace OMA.SuppliersT4004.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
theorem finish (bounded : impossible initial) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4 := by
  refine ⟨63, fun n h hS he hcls d5 d7 d13 d19 d47 d103 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h5P : 5∈P := by simp [P,Nat.mem_primeFactors,d5,hn0,show Nat.Prime 5 by decide]
  have h7P : 7∈P := by simp [P,Nat.mem_primeFactors,d7,hn0,show Nat.Prime 7 by decide]
  have h13P : 13∈P := by simp [P,Nat.mem_primeFactors,d13,hn0,show Nat.Prime 13 by decide]
  have n19P : 19∉P := fun hp => d19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  have n47P : 47∉P := fun hp => d47 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  have n103P : 103∉P := fun hp => d103 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ (padicValNat 2 n) + 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.seventeen_dvd hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have sub : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p hp
    refine ⟨(hP p hp).1,(hP p hp).2,?_⟩
    rintro rfl
    exact h3P hp
  have ends : ∀ p∈P, ¬17∣p+1 ∧ ¬547∣p+1 := fun p hp =>
    ⟨S4 17 (by decide) (by decide) (hn3 (by decide)) hqm p hp,
     S8 547 (by norm_num) (by decide) (hn3 (by decide)) hKd p hp⟩
  let C : Conditions (padicValNat 2 n) P := ⟨pr,sub,ends,E,h13P,n19P,n47P,n103P⟩
  exact bounded C hm core (start C)

end OMA.SuppliersT4004.Search

namespace OMA.SuppliersT4004.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,43,23] else [317,19,353,29,11719,26479,9277]) else (if r < 3 then [1409,53,137,17,241,193] else (if r < 4 then [23,31,311,17] else [29,991,31,4397,181,23,107]))) else (if r < 7 then (if r < 6 then [89,1373,2357,3583,1489,31,1069,17] else [83,19,103,181]) else (if r < 8 then [17,67,2719,43,1097,19997,19,433] else (if r < 9 then [37,19,5099,569] else [37,461,101,2029])))) else (if r < 15 then (if r < 12 then (if r < 11 then [4861,19] else [23,263,61,53281,59,19]) else (if r < 13 then [61,92641,5209,83,47,23] else (if r < 14 then [19603,19,3559,3823] else [23,19,563,47,107]))) else (if r < 17 then (if r < 16 then [31,103,29,17,23] else [19,1123,17,31,10267,223,137,59]) else (if r < 18 then [29,37,1033,17,251,479,631] else (if r < 19 then [17,41,31,79,66373,2143,53,3769,853] else [17,131,23,113891,31,2803])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [157,661,2791,1657] else [131,19,41]) else (if r < 23 then [773,23,41,863,5527,97] else (if r < 24 then [1109,23,103,71,67,17,293,97,541,19] else [199,19,107]))) else (if r < 27 then (if r < 26 then [29,59] else [31,29,17,311197,47]) else (if r < 28 then [107,131,17,20921,23,2539] else (if r < 29 then [19,281,12227,17,101,149,2833,37,2178263] else [1367,521,6229,17,19])))) else (if r < 35 then (if r < 32 then (if r < 31 then [197,53,41,59,239,673] else [37,31,251,131,19]) else (if r < 33 then [19,3833,193,113] else (if r < 34 then [19,59,1373,29,307,41,17,31,79] else [191,19,89,619,17,83,1423]))) else (if r < 37 then (if r < 36 then [59,11113,57467] else [829,47,2297]) else (if r < 38 then [31,23,227,59] else (if r < 39 then [379,1667,2757851] else [43,8893,27779,47,9323683])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [19,31,43,5503] else [37,467,31,59,19]) else (if r < 43 then [] else (if r < 44 then [53,23,37,71,168409,73,47] else [43,71,5569,79,23,47,1215649,101]))) else (if r < 47 then (if r < 46 then [19,43,47] else [149,113,19,71,59,17,13367]) else (if r < 48 then [19,23,41,109] else (if r < 49 then [17,53,103,31,331,47,1277,186481] else [1193,1483,503,17,73,19,67])))) else (if r < 55 then (if r < 52 then (if r < 51 then [15443,29,43,97,59,330047,587,17] else [23,409,2837]) else (if r < 53 then [19,167,29] else (if r < 54 then [229,271,43] else [17,1531,61,29,97,113,111637,101]))) else (if r < 57 then (if r < 56 then [47,317,347,151,877,9041,62903] else [19,101,47,229,5743,29]) else (if r < 58 then [23,17,241,31,401,47,37,53] else (if r < 59 then [683,439,61] else [29,59,13229,37,19,95231,181])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [5849,23,149,30763] else [17,19,326189,31,101]) else (if r < 63 then [17,19,52253,41,8431,47,2207,23] else (if r < 64 then [1031,313] else [8059,11393,193,29]))) else (if r < 67 then (if r < 66 then [1621,179,29,17,577007,41,353,5749] else [233,19,73,32441,103]) else (if r < 68 then [17,20963,74381,15259,92809,39239] else (if r < 69 then [3463,17,8111,3109,149,53,29] else [17,53,149,491,173,47])))) else (if r < 75 then (if r < 72 then (if r < 71 then [23,1889,47,1447,103,2111,461,24407,10789] else [277,61,293,173,19,17]) else (if r < 73 then [31,29,17,59,97,2843,194309,73] else (if r < 74 then [83,911,467,29,823,31,23,73,193,4027] else [29,1049,677,17]))) else (if r < 77 then (if r < 76 then [829,17] else [41,31,10247,28627,29,53]) else (if r < 78 then [29,31,293,14639,23] else (if r < 79 then [29,71,67,181] else [127,59,701,79,128489])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [191,43,7127,61] else [647,25307,14303,17,23,29]) else (if r < 83 then [17,29,43,4421,139] else (if r < 84 then [83,241,19,59] else [31,229,359,193,17,19]))) else (if r < 87 then (if r < 86 then [331,167,80369,473867] else [41,709,29,61,2039,23,67]) else (if r < 88 then [29,23,2909,593,311] else (if r < 89 then [23,99089,37,47,23021,227] else [283,2089,2777])))) else (if r < 95 then (if r < 92 then (if r < 91 then [17,31,1009,619,167,21803,109,29,223,107] else [53,131,97,521,1760203]) else (if r < 93 then [17,1013,59,163,461,227,67931,19,1069,347731,251] else (if r < 94 then [23,17,181,353,16193,29,172717,31,251,19,71,67,8652781] else [353,89,71,53,17,721387]))) else (if r < 97 then (if r < 96 then [2143,461,17,71,41,40933,2729,2801,199] else [19,179,97]) else (if r < 98 then [107,1249,61,76963,19,23,139,59,71] else (if r < 99 then [37,23789,149,227,6197] else [29,257,449,19,17])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [71,227,443,89,733,1499,47,521,59,107] else [19,347,61,17,47,47279,4271,41,89]) else (if r < 103 then [43,17,463,2269,47,2141,127,7129] else (if r < 104 then [23,367,47,857,37] else [23,139,179,499,26497]))) else (if r < 107 then (if r < 106 then [47,19,29,331,571,901063] else [97,1123,487,31,53,4519,181,1082387,51263]) else (if r < 108 then [3823,233,461,263,80527,19,23,12919,37,94261] else (if r < 109 then [239,449,10639,5903,461,331,29] else [17,23,79,59,193,89519,77351,43,6361])))) else (if r < 115 then (if r < 112 then (if r < 111 then [569,199,347,79,71,17,47,6337,107,1627] else [19,571]) else (if r < 113 then [17,19,2383] else (if r < 114 then [31,53,131,2153,5521,15823,487,17] else [233,109,17,61,306239,24023]))) else (if r < 117 then (if r < 116 then [17,43,61,162293,293,19] else [829,41,29,43,19,60133,78437,47]) else (if r < 118 then [17,43,113,23,7817,31] else (if r < 119 then [37,11351,1483,1489,89,139,101,19,281] else [19,31,2503,103,421,4093])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [29,17,23,19121,1721,83,193,193373,6389,14657] else [199,47,37,29,113341]) else (if r < 123 then [199,223,23,1427] else (if r < 124 then [107,29,227,1171,31,11897] else [19,31,29,193,10597,577,14557]))) else (if r < 127 then (if r < 126 then [53,79,139,17,83,29,8543,691,43] else [4007,73,443]) else (if r < 128 then [131,2129,1709,9013,29,47,71,191] else (if r < 129 then [157,137,457,37,29,41,89] else [97,23,131,73351,27631])))) else (if r < 135 then (if r < 132 then (if r < 131 then [29,15017,71,23,809,103,79] else [73,1181,10099,67]) else (if r < 133 then [307,887,19,179,101,257,53,56737] else (if r < 134 then [19,31,71,167,14051,83,373,137,109] else [181,421,221623,37,41,43]))) else (if r < 137 then (if r < 136 then [4441,1069,43,41077] else [41,28867]) else (if r < 138 then [19,70627,43,151,89,20479] else (if r < 139 then [1213,101,557,229237,103,47] else [29,4451,19,23,1009,149867,41])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [17,53,109,61,271,113,89,1709] else [19,79,241,53,1931]) else (if r < 143 then [53,491,37,79,61,17,547,41] else (if r < 144 then [239,7529,409,47,18713,887,23,17,79] else [47,37,653]))) else (if r < 147 then (if r < 146 then [17,2137,23,211] else [283,2099,47,17,461,43]) else (if r < 148 then [37,19,1949,8707] else (if r < 149 then [19,653,3181,17,85363] else [23,503,839,29,101,43,37])))) else (if r < 155 then (if r < 152 then (if r < 151 then [23,29,31,17,67,2819,37] else [41,619,3049,281,56957,23]) else (if r < 153 then [29,109,30949,37,61,20509,131] else (if r < 154 then [41] else [47,2017,83]))) else (if r < 157 then (if r < 156 then [79,41,17,827,61] else [23,89,127,18097,31,15241,401,29,13063,187463,17]) else (if r < 158 then [103,1453,3361,4133,17,631,419,22643,59,29,19] else (if r < 159 then [3449,211,23911,71,173] else [55793,41,6563,37,97])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [151,1093,229,163,131] else [29,2099,31,223,12197,457,149,23]) else (if r < 163 then [139,47,1124087] else (if r < 164 then [31,37,137,29,19,307,7247,277,17,23,1709] else [37,2251,1783,43,23,41,236783,71,19,816271]))) else (if r < 167 then (if r < 166 then [23,97,277,139,59,17,19] else [17,39863,41,1499]) else (if r < 168 then [17,139,8941,193,31139,23,47] else (if r < 169 then [107,1511,147977,421,277] else [17,67])))) else (if r < 175 then (if r < 172 then (if r < 171 then [263,61,389,47,3511] else [37,41]) else (if r < 173 then [37,67,97,853,53] else (if r < 174 then [2153,59,71,53,198083,17,23,367,67] else [41,23,1223,127,19,293,1717363,31]))) else (if r < 177 then (if r < 176 then [17,23,37] else [67,23,797,44699,29,31,353]) else (if r < 178 then [29,19,181] else (if r < 179 then [1699,23,313,89] else [19,1187])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [31,2081,19,15601,71413,137] else [4273,73,293,367,127,317,401,1519807]) else (if r < 183 then [1321,1033,79,1063,47,19] else (if r < 184 then [491,499,17,23] else [1451,29,809,23,96331,53]))) else (if r < 187 then (if r < 186 then [181,1213,113,743,67,179,37,167] else [7753,103,619,79,4019]) else (if r < 188 then [41,79,461,47,61,431] else (if r < 189 then [53,233] else [23,113,277])))) else (if r < 195 then (if r < 192 then (if r < 191 then [23,17,37,101,17341,14629] else [563,251,17,271,1709,479]) else (if r < 193 then [17,37,137,31,139,29,19,257,15187] else (if r < 194 then [29,397,139,71,31,48539,165541,709,2789] else [19,109,42017,68597,79,67,101749,398543]))) else (if r < 197 then (if r < 196 then [37,31,29,23,67] else [23,233,17,83,97,5233,1201,53,199]) else (if r < 198 then [23,619,79,233,761,1153,37] else (if r < 199 then [103,23,5077,58787,37,11471] else [17,457])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [43,17,19,570967,859,59] else [79,3739,1289,137,89527,23]) else (if r < 203 then [17,71,349,593,43,23] else (if r < 204 then [2971,17627,97,1787,61,41,89] else [19,37,59,17,223]))) else (if r < 207 then (if r < 206 then [31,14639,3079,33479,8237,48989,167,2753,53] else [2683,19,97,618619]) else (if r < 208 then [113,29,79,43,1921573,17] else (if r < 209 then [113,23] else [739,2083,229,2749,29,6469])))) else (if r < 215 then (if r < 212 then (if r < 211 then [17,107,1361,757,2767,2157709] else [739,37]) else (if r < 213 then [163,463,653,40031] else (if r < 214 then [23,29,431,199,61,17] else [73,71,17,23,31]))) else (if r < 217 then (if r < 216 then [419,43,307,37,11777] else [113,151,3359,61,521,283,569,236507]) else (if r < 218 then [1783,43,31,521,1777,212593] else (if r < 219 then [23,47,25841,109,17,37,163] else [71,112997,103,6373,727])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [5197,331,487,7603,19,89] else [199,34883]) else (if r < 223 then [17,41,47,89,283,79] else (if r < 224 then [19,199,23,227,41,269,8501,5939] else [97,4451,29,503,859,47,43,107,83,45119,19,4349]))) else (if r < 227 then (if r < 226 then [23,193,6763] else [47,157,107,2207]) else (if r < 228 then [29,311,988591,883] else (if r < 229 then [17,7873,1429,167,23,353,47,1303,58967] else [29,23,43,61])))) else (if r < 235 then (if r < 232 then (if r < 231 then [17,71,271,37,163] else [701,10289,743,6857]) else (if r < 233 then [67,17,6143,127,89,398491,8933,338777] else (if r < 234 then [29,43,23,43987,2689,19] else [41,461,43,251,107,19,33749,131,101,383,53,397]))) else (if r < 237 then (if r < 236 then [84347,197] else [4789,29,43,167,1297,17]) else (if r < 238 then [23,131,71,433] else (if r < 239 then [17,12821,96823,73523] else [5119,71,17,167])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [23,31,7669,7057,71,227,643,17] else [67,809,89,409,463,41,19,3307,37]) else (if r < 243 then [191,37] else (if r < 244 then [23,89,10273,127,31,83,19] else [29,89,1049,19,31,401]))) else (if r < 247 then (if r < 246 then [109,29,577,1901,863,43,18719,73] else [17,5827,19,163,293,727,29,371071]) else (if r < 248 then [19] else (if r < 249 then [47,4003,137,48121,67,139] else [137,53,17,23,269,104891,199,3361,2851])))) else (if r < 255 then (if r < 252 then (if r < 251 then [199,23,1699,19,59,271] else [1777,111263,23,17]) else (if r < 253 then [37,36451,17,5333] else (if r < 254 then [967,619,71,433,29,33359] else [53,1439,32479,10253,139,17]))) else (if r < 257 then (if r < 256 then [37,409,1129,31,23827,203051] else [41,659]) else (if r < 258 then [23,37,83,19,41] else (if r < 259 then [17,29,47,23,19,24691,3041,54493] else [661,143729,211,61,89])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [53327,105983,73,67,1108801] else [47,173,83,3259,211,29,17,74887,23,37]) else (if r < 263 then [151,313,73,16561,17,37,149] else (if r < 264 then [43,17,19,21019,31531,1264763,29] else [41,43,73]))) else (if r < 267 then (if r < 266 then [31,10333,3251,80627,227,79,17] else [61,113]) else (if r < 268 then [23,2777,179,257,277] else (if r < 269 then [73,337,41,1367,19] else [47,67,97])))) else (if r < 275 then (if r < 272 then (if r < 271 then [19,17,16189,227,137] else [31,17,373,587,19,107,73,367,2734133]) else (if r < 273 then [73,29,367,4211,103,191,17] else (if r < 274 then [577,557,47,9719] else [31,37,4789]))) else (if r < 277 then (if r < 276 then [17] else [59]) else (if r < 278 then [6343,31643,271,211,43,23,619] else (if r < 279 then [19,47,5527,29,599,17,347,857] else [17,89,29,167,9067,139])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [59,59393,2909,24169] else [61,89,1103,5701]) else (if r < 283 then [17,163,83,541,73,1483] else (if r < 284 then [577,31,647,73,653] else [19,29,101,2297,28643,421,131]))) else (if r < 287 then (if r < 286 then [3539,19,17,3079,23] else [19,499,173,31]) else (if r < 288 then [73,47,95527,37,17,23509,167,43,1217977] else (if r < 289 then [83,10513,131] else [79,53813,53,31,2659,779111])))) else (if r < 295 then (if r < 292 then (if r < 291 then [11959,23,47,10771,31] else [89,19,277,359,5407,211]) else (if r < 293 then [19,23,113,17,1907,71] else (if r < 294 then [37,31,61,23,29,281927] else [47,44357,31,103,331]))) else (if r < 297 then (if r < 296 then [53,137,19,43,277] else [277,739,179,19]) else (if r < 298 then [17,5279,47,173,37,263,19,63103] else (if r < 299 then [55021,23,347,17] else [19,173,1307,107,5113,37,233,1597,1231])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [41,2797,20693,21407,14143] else [883,19,53]) else (if r < 303 then [19,191,7577,13691] else (if r < 304 then [43,23,14173,157,19] else [7069,1091,3313,23,211,19,71]))) else (if r < 307 then (if r < 306 then [43,31,50647,17,67] else [17,131,7057,139,1987,59,19]) else (if r < 308 then [17,53,23,61,29] else (if r < 309 then [743,149,443,6659,23,17,179] else [23,149,7547,17,19])))) else (if r < 315 then (if r < 312 then (if r < 311 then [41,19,43,1087,31] else [31]) else (if r < 313 then [397,19,3257,1303,23,43] else (if r < 314 then [19,31,17,43,29] else [19,709,316571]))) else (if r < 317 then (if r < 316 then [5717,373,19] else [19,113,317,311,31,109,137,1447,17,2017]) else (if r < 318 then [19,23,31,967,263129] else (if r < 319 then [5281,439,41,172001,17,19] else [191,25913,41,8123,12907,17,101])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [139,59,17,47,311,19,83,43,136601,37] else [331,19,15217,107]) else (if r < 323 then [23,83,19] else (if r < 324 then [118691] else [151,761,43,29,127]))) else (if r < 327 then (if r < 326 then [197,41,379] else [19]) else (if r < 328 then [59,2017,2953,1039,83,17] else (if r < 329 then [113,67,47,41,79,2879,241,97] else [3677,73])))) else (if r < 335 then (if r < 332 then (if r < 331 then [23,347,27943,20897,53,105173] else [89,191,101,17]) else (if r < 333 then [17,31,29,53,191] else (if r < 334 then [149,53,2897,37,9433] else [83,9043,367,19,32261,17,257,1316831,2239049]))) else (if r < 337 then (if r < 336 then [41,20431,37,8821,5519] else [17,199,33601,19,59,1747,569729]) else (if r < 338 then [23,17,744817] else (if r < 339 then [47,31,73] else [1091,61,71,17,101,19])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [379,17,37,43,151,521,19,347] else [71,17,41491,7253,19]) else (if r < 343 then [29,19,79,67,149,11279,23,43] else (if r < 344 then [19,59,47,41] else [331,191,29,73,9007,6397]))) else (if r < 347 then (if r < 346 then [26297,9871,17,138283,23,433] else [19,31,1523,1613,3929,857,67,23,4049]) else (if r < 348 then [307,61,89,929,1447,19] else (if r < 349 then [59,1117,101] else [31,9133,213589,61,43,709,11497])))) else (if r < 355 then (if r < 352 then (if r < 351 then [617,4919,229,19,827,367,31,277,1607,15923,29] else [521,37,61,31]) else (if r < 353 then [29,239,67,83,9241,17,79,41,953,254491,311677] else (if r < 354 then [31,181,89,6007] else [43,127,31,349,17,41]))) else (if r < 357 then (if r < 356 then [31,823,3491,41,29] else [43,20333]) else (if r < 358 then [283,3449,15641] else (if r < 359 then [43,1759,10099,431,17,379,19] else [53,1759,23])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [17,29,977] else [101,29,19,2749,331,17,163,239,199]) else (if r < 363 then [311,3463,31,137] else (if r < 364 then [29,439,2423,1693,13729,59,283,641,107,281] else [67,167,1447]))) else (if r < 367 then (if r < 366 then [23,27793,5059,2053,53,136739,7879] else [23,2113,563,27647,4507,239,29]) else (if r < 368 then [19,37,139] else (if r < 369 then [23,31,73,137,213091] else [29,1249,7541,23561,5209,1721,1451,47])))) else (if r < 375 then (if r < 372 then (if r < 371 then [701,307,157483,41,23,37] else [887,37]) else (if r < 373 then [359,683,61,89,17,31,41,73] else (if r < 374 then [17,5779,6947,179] else [71,31,23,17,14243,65003]))) else (if r < 377 then (if r < 376 then [199,8807,3329,1289,19,17] else [23,103,37,61,491,89,217337,13043,79]) else (if r < 378 then [47,727,2417,29,43,175003,5076949] else (if r < 379 then [569,53,1571] else [19,1019,37,149])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [23,17,41,31,83] else [17,71,30467,613,181,3389,79]) else (if r < 383 then [859,5237,269] else (if r < 384 then [31,38039,137,149,1637,8089] else [71,23,182803,101,29]))) else (if r < 387 then (if r < 386 then [31,257,19,17,9689] else [73,1129,31,967,59]) else (if r < 388 then [17,277,58189,37,103] else (if r < 389 then [1009,41,1103,13421,23,1601] else [17,71,50329])))) else (if r < 395 then (if r < 392 then (if r < 391 then [17,11071,397,604529] else [191,19,151,1381,107,5861,89,73]) else (if r < 393 then [31,281,17,3371,78191,19,587] else (if r < 394 then [17,4093,67,919,101,373,1439,1471] else [79,29,19,593]))) else (if r < 397 then (if r < 396 then [] else [41,67,1753]) else (if r < 398 then [53,683,2339,73,449,11467] else (if r < 399 then [1987,4139,853,23] else [17,37,1367,263,179,2039])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [17,131,47,593,1607,37,19,561083,31] else [17,313,1327,157,269]) else (if r < 403 then [1307,1979,53,19,4451,709879] else (if r < 404 then [59,44617,20681,109,4862911] else [31,23,17,29,1447,359,3623821]))) else (if r < 407 then (if r < 406 then [41,17,19,59] else [89,223,43,691,3593,42643,19,277,61]) else (if r < 408 then [23,137,97,30071,31,1289,33773,53,43,8231,61,3326593] else (if r < 409 then [17,149,2879,311,19,103,929] else [47,59167,17,273047,31013,661,109])))) else (if r < 415 then (if r < 412 then (if r < 411 then [23,17,1109] else [953,47,18587,337,19,113,31]) else (if r < 413 then [23,59,271,47,34673,18047,37] else (if r < 414 then [23,641,43] else [43,23,5651,202667,281,59,271]))) else (if r < 417 then (if r < 416 then [17,103,857,701,43] else [89,13873,61,4261,173,23,82889,677,101,5323]) else (if r < 418 then [19,17,29,449,37,631,863,569263,59,180751] else (if r < 419 then [317,19,31,17,1987,257,463] else [17,79,29059,167,41,29])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [61,29,7523,179,653,41] else [14447,547,29,6659,173,431]) else (if r < 423 then [109,2287,5651,17,358079,617,6257,41] else (if r < 424 then [17,41,349] else [17,7583,23]))) else (if r < 427 then (if r < 426 then [59,29,239,41,241141] else [17,223,47,96737,21227,263,19]) else (if r < 428 then [19,1429,677,31,199] else (if r < 429 then [31,10369,2239,41,47,10607,173] else [43,17,101,191,547])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,151,167,59,2473,16619] else [67,587,739,3209,911]) else (if r < 433 then [17,37,193,263,11321,51151,107,38543] else (if r < 434 then [277,31,503] else [23,59,53,19,71,17,733]))) else (if r < 437 then (if r < 436 then [31,83,3259,17] else [41,43,157,1987,193,79,19,8563,47]) else (if r < 438 then [19,17,47,83,29,11909,31] else (if r < 439 then [17,71,53,22037,257687,49391,15383,37,7867,181] else [19,3461,108881,1009,23])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,23,37,110501,31,17,809] else [557,37,271,23039,19]) else (if r < 443 then [23,41,613,1326551] else (if r < 444 then [19,463,2423,2833,29,79] else [47,79,101,179,23,28309,607]))) else (if r < 447 then (if r < 446 then [23,1087,11257,41,107,17] else [163,168943]) else (if r < 448 then [71,23,67,17,19,66089,2293] else (if r < 449 then [17,37,47,13633,23,127,991] else [53,47,571,31,19,1619,193])))) else (if r < 455 then (if r < 452 then (if r < 451 then [17,2113,337] else [19,59,353,97]) else (if r < 453 then [113,59,17,27551,587,41] else (if r < 454 then [29,41,31,2389,1531] else [191,3691,163,19]))) else (if r < 457 then (if r < 456 then [53,17,59,23,71,2131,18583,103,29] else [37,491,19,487,31,83,11597,7207,26627]) else (if r < 458 then [317,23,13697,17,281,1657] else (if r < 459 then [47,5647,89,71,29,145177] else [31,23,17,449,11813,73,20177,89])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [37,907,7951,5939,53,607,67,23,19] else [17,59,103,491,251,37,43,1061,29,41]) else (if r < 463 then [307,79,61,211,17,12553,19457,2351] else (if r < 464 then [22937,83,31,41,19,233341,157,109,229] else [19,41,31,47,419]))) else (if r < 467 then (if r < 466 then [19,11149,61] else [17,991,37,1613,2053,210113,31]) else (if r < 468 then [1583,1447] else (if r < 469 then [181,53,89,134683,311,271] else [23,1069,41,149,421,19,37,17,29,43])))) else (if r < 475 then (if r < 472 then (if r < 471 then [17,19,37,23] else [251,53,70663,37,23,283,20743]) else (if r < 473 then [43,17,10477,35771,2927] else (if r < 474 then [101,521,181,197,3877,23,37,191,559201] else [211,1693,29,59,61,137,4463]))) else (if r < 477 then (if r < 476 then [29,17,773,41,269,857,19,97] else [53,103,17,29,3109,157,71]) else (if r < 478 then [2267,17,317,2579] else (if r < 479 then [17,29,211,1321,3313,397] else [17,29,353,59,179])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [31,157] else [17,587,19,163,37,41]) else (if r < 483 then [47,59,97,61609,79] else (if r < 484 then [29,19,37,67,193,10939,1453] else [43,1319,113,67,29]))) else (if r < 487 then (if r < 486 then [23,61,43,911,1543] else [17,53,487,107,129641,311,223]) else (if r < 488 then [43,449,31,97,23,613,19697,223,47,17] else (if r < 489 then [23,353,40387] else [1747,103,733,53,151,503,3217,325691,324469,75209,29,23])))) else (if r < 495 then (if r < 492 then (if r < 491 then [761,8179,17,37,1531,65581,113] else [3931,17,23,1709,61,59]) else (if r < 493 then [229,1051,1381] else (if r < 494 then [23,17,137] else [1181,12823,61,1151,503]))) else (if r < 497 then (if r < 496 then [5821,7237,373,368911] else [17,631,1487,53,176921,139,239,2243,107]) else (if r < 498 then [31,4703,229,47,149,911,593,19] else (if r < 499 then [17,47,41,19,71] else [101,19,257,659,167,41,43,2168473])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [17,47,29,19,31,67,59,53,43] else [59,2731,23,101,277,653267]) else (if r < 503 then [79,2647,17,53,43,179897] else [149,2137,29,947,19,13829,31,322459])) else (if r < 506 then (if r < 505 then [37,73,3229,277,2143] else [71,23,7417,43,797,8353]) else (if r < 507 then [19,349,347,66373] else (if r < 508 then [23,3947,151,80783] else []))))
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
    (done : smartWalk witness pick (fun t => front.contains t) 38 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 38 s done C ha Q fit

private def state0 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,5503]
private def pick0 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1396 then some (quoteOffer s 524287 2866113 0 2 0 [(13,11),(5503,11),(388111,15),(524287,11)]) else none
private def state1 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,131071,499423]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1162 then some (quoteOffer s 63926143 513259277 0 2 0 [(13,19),(127,11),(191,11),(107671,10)]) else none
private def state2 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,131071,524287,1048447]
private def pick2 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=7236 then some (quoteOffer s 25970047 504006265 0 2 0 [(13,21),(127,22),(191,24),(15607,20),(131071,40)]) else 
  if tag=28441 then some (quoteOffer s 20181823 379968465 0 2 0 [(13,30),(127,9),(191,18),(15607,30),(107671,7),(4194271,46)]) else 
  if tag=4662 then some (quoteOffer s 51534313 403537273 0 16 0 [(13,119),(127,65),(191,65),(131071,193)]) else none
private def state3 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,131071,524287]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1957 then some (quoteOffer s 27046681 503642609 0 2 0 [(13,21),(127,22),(191,24),(15607,20),(131071,40)]) else 
  if tag=1429 then some (quoteOffer s 207502943 14940212037 2147483646 4 0 [(127,29),(191,19),(8191,28),(131071,28),(1048573,56)]) else none
private def state4 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,131071]
private def state5 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,262111,388111]
private def state6 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671,388111,405781]
private def state7 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,107671]
private def pick7 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4050 then some (quoteOffer s 524287 3985769 0 2 0 [(13,5),(127,5),(191,5),(8191,16),(107671,5),(524287,16)]) else 
  if tag=2481 then some (quoteOffer s 776221 9913909 0 2 0 [(13,7),(8191,41),(107671,12),(388111,13),(524287,38)]) else 
  if tag=782 then some (quoteOffer s 524287 10242049 0 2 0 [(13,13),(127,9),(191,13),(8191,40),(107671,12),(524287,40)]) else 
  if tag=2778 then some (quoteOffer s 776221 37156777 0 4 0 [(13,45),(8191,305),(15607,23),(107671,87),(524287,284)]) else none
private def state8 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,318007,405781]
private def state9 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,349933]
private def state10 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,405781,524287]
private def state11 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,405781]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3753 then some (quoteOffer s 811561 76515697 0 2 0 [(43,89),(313,89),(131071,73),(388111,99)]) else none
private def state12 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524221,524287,3104887]
private def pick12 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1507 then some (quoteOffer s 67108351 601118007 0 2 0 [(13,26),(43,8),(313,15)]) else 
  if tag=2081 then some (quoteOffer s 67108351 1571720857 0 2 0 [(13,69),(43,18),(313,39),(524287,9)]) else none
private def state13 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524221,524287,4194271,16777183]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2625 then some (quoteOffer s 33554167 2649288889 2147483646 2 0 [(13,115),(43,31),(313,65),(388111,54),(499423,166),(524221,5),(4194271,11)]) else 
  if tag=2412 then some (quoteOffer s 63926143 1316053725 0 2 0 [(13,58),(43,15),(313,33),(388111,27),(33554167,5)]) else none
private def state14 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524221]
private def pick14 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1669 then some (quoteOffer s 1722751 15679695 0 2 0 [(13,7),(43,7),(131071,15),(388111,21)]) else 
  if tag=1625 then some (quoteOffer s 13631383 233621609 0 2 0 [(13,9),(131071,14),(499423,15),(776221,10)]) else 
  if tag=1946 then some (quoteOffer s 33554167 332246483 0 2 0 [(13,14),(43,5),(313,9),(388111,7),(499423,21)]) else none
private def state15 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143,67108351,73269247]
private def state16 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143,67108351,90166183,99356287]
private def state17 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143,67108351,90166183,164102143,397425151]
private def state18 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143,67108351,90166183]
private def state19 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143,67108351]
private def pick19 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=179 then some (quoteOffer s 164102143 1688252139 0 2 0 [(13,8),(43,8),(313,8),(776221,17),(1048573,8),(67108351,13)]) else none
private def state20 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,63926143]
private def state21 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573,67108351]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2065 then some (quoteOffer s 109051903 1016875169 0 2 0 [(13,5),(43,5),(313,25),(776221,11),(1048573,5),(67108351,8)]) else 
  if tag=2392 then some (quoteOffer s 164102143 1625150279 0 2 0 [(13,8),(776221,17),(1048573,8),(67108351,13),(90166183,10)]) else none
private def state22 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1048573]
private def pick22 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2232 then some (quoteOffer s 536866807 14524146061 2147483646 2 0 [(43,11),(499423,11),(1048573,28),(397425151,19)]) else none
private def state23 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221,1722751,4194271,13782007,16777183]
private def state24 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287,776221]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2596 then some (quoteOffer s 16777183 524728685 0 2 0 [(13,20),(131071,32),(499423,33),(776221,22)]) else none
private def state25 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,499423,524287]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=480 then some (quoteOffer s 1722751 17420061 0 4 0 [(13,16),(43,16),(131071,34),(388111,45),(524287,9)]) else none
private def state26 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,524221,524287,776221,1722751]
private def pick26 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=776 then some (quoteOffer s 16777183 417810145 0 2 0 [(13,38),(15607,27),(131071,25),(776221,17)]) else none
private def state27 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,524221,524287,1048573,1722751]
private def state28 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,388111,524221,524287]
private def pick28 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3305 then some (quoteOffer s 1722751 16729955 0 2 0 [(13,8),(43,7),(15607,6),(131071,16),(388111,22)]) else 
  if tag=3143 then some (quoteOffer s 25970047 1611219109 0 2 0 [(13,82),(43,19),(313,112),(15607,65),(131071,97),(776221,65),(1048573,8)]) else 
  if tag=3097 then some (quoteOffer s 33333247 703191845 0 2 0 [(13,26),(313,18),(131071,42),(776221,29)]) else 
  if tag=3356 then some (quoteOffer s 25970047 1955642425 0 2 0 [(43,9),(313,48),(131071,117),(776221,79),(25970047,151)]) else none
private def state29 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,405781,524221,524287,811561]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=405 then some (quoteOffer s 1312649383 16210268649 2147483646 2 0 [(127,21),(524221,10),(1048573,31)]) else none
private def state30 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,499423,524221,524287,567943,1048573]
private def state31 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111,499423,524221]
private def pick31 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1715 then some (quoteOffer s 4194271 116789073 0 2 0 [(13,8),(313,7),(499423,8),(699007,21),(4194271,14)]) else none
private def state32 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,262111]
private def pick32 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1973 then some (quoteOffer s 1048573 9305561 0 2 0 [(13,5),(43,11),(313,11),(131071,9),(388111,12)]) else 
  if tag=1130 then some (quoteOffer s 1048573 9029767 0 2 0 [(13,11),(43,11),(127,8),(191,11),(313,11),(131071,9)]) else 
  if tag=2579 then some (quoteOffer s 1048573 8857593 0 2 0 [(13,11),(43,11),(127,8),(191,11),(313,11),(131071,9)]) else 
  if tag=3121 then some (quoteOffer s 1048573 11958747 0 256 0 [(13,669),(43,1856),(313,1699),(131071,1460),(388111,1973)]) else none
private def state33 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,349933,388111,499423,524287]
private def pick33 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=995 then some (quoteOffer s 2096893 27827341 0 2 0 [(131071,27),(349933,40),(388111,36),(524287,7)]) else 
  if tag=3843 then some (quoteOffer s 1048573 27825953 0 2 0 [(131071,27),(349933,40),(388111,36)]) else none
private def state34 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071,388111,405781,524287]
private def pick34 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5340 then some (quoteOffer s 1048447 48900841 0 2 0 [(43,57),(313,57),(131071,47),(388111,63),(524287,187)]) else 
  if tag=13965 then some (quoteOffer s 1048573 7666913 0 2 0 [(43,9),(313,9),(131071,8),(388111,10),(1048447,15)]) else 
  if tag=12468 then some (quoteOffer s 1048573 21131629 0 2 0 [(43,25),(313,25),(131071,21),(524287,6),(1048447,41)]) else 
  if tag=8800 then some (quoteOffer s 1048573 62367997 0 4 0 [(43,145),(313,145),(131071,119),(388111,161),(524287,30),(1048447,238)]) else 
  if tag=2044 then some (quoteOffer s 1048573 19241925 0 2 0 [(43,23),(313,23),(131071,19),(388111,25),(1048447,37)]) else 
  if tag=8719 then some (quoteOffer s 1722751 28689365 0 2 0 [(131071,28),(388111,37),(1048447,55)]) else 
  if tag=9733 then some (quoteOffer s 2096893 99524377 0 2 0 [(131071,95),(388111,129),(1722751,116)]) else none
private def state35 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,131071]
private def pick35 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3637 then some (quoteOffer s 524287 3592463 0 2 0 [(43,5),(313,5),(8191,14),(388111,19)]) else 
  if tag=1854 then some (quoteOffer s 524287 3552687 0 16 0 [(43,82),(127,81),(313,33),(8191,109),(405781,141)]) else 
  if tag=196 then some (quoteOffer s 524287 4115919 0 2 0 [(13,5),(43,13),(127,12),(191,5),(313,5),(8191,16),(524287,16)]) else 
  if tag=208 then some (quoteOffer s 776221 8469389 0 2 0 [(43,10),(313,10),(8191,33),(131071,9),(388111,11),(405781,42)]) else 
  if tag=1168 then some (quoteOffer s 524287 5301065 0 2 0 [(13,5),(191,5),(8191,21),(131071,6),(524287,21)]) else 
  if tag=1725 then some (quoteOffer s 524287 4489511 0 16 0 [(43,42),(313,42),(8191,138),(131071,35),(388111,186)]) else 
  if tag=1351 then some (quoteOffer s 776221 4929965 0 2 0 [(13,5),(43,6),(313,6),(8191,19),(131071,5),(388111,7),(524287,19)]) else 
  if tag=1993 then some (quoteOffer s 699007 29176321 0 16 0 [(43,276),(127,42),(313,267),(8191,891),(131071,223),(405781,1151),(524287,891)]) else 
  if tag=2813 then some (quoteOffer s 699007 5064507 0 2 0 [(13,6),(43,6),(127,6),(191,6),(313,6),(8191,20),(131071,5),(524287,20)]) else 
  if tag=3983 then some (quoteOffer s 524287 43295041 0 2 0 [(13,43),(43,18),(191,27),(8191,166),(131071,42),(524287,166)]) else 
  if tag=3215 then some (quoteOffer s 524287 12349381 0 16 0 [(8191,377),(131071,95),(349933,142),(524287,377)]) else 
  if tag=1702 then some (quoteOffer s 1048447 6545193 0 2 0 [(43,8),(313,8),(131071,7),(388111,9),(524287,25)]) else 
  if tag=1490 then some (quoteOffer s 776221 30630109 0 2 0 [(43,36),(313,36),(8191,117),(131071,30),(405781,151)]) else 
  if tag=2948 then some (quoteOffer s 776221 11720981 0 2 0 [(13,8),(43,15),(313,14),(8191,48),(131071,12),(524287,45)]) else 
  if tag=840 then some (quoteOffer s 699007 5511671 0 2 0 [(13,5),(191,5),(8191,22),(131071,6),(524287,22)]) else 
  if tag=3343 then some (quoteOffer s 851863 14582377 0 2 0 [(43,17),(313,17),(131071,14),(388111,19),(524287,56)]) else 
  if tag=2933 then some (quoteOffer s 1048573 7755589 0 2 0 [(43,10),(313,10),(131071,8),(388111,10),(1048447,15)]) else 
  if tag=3613 then some (quoteOffer s 1048573 19112893 0 2 0 [(131071,19),(349933,28),(388111,25),(1048447,37)]) else 
  if tag=2710 then some (quoteOffer s 1048573 10337827 0 2 0 [(13,5),(43,13),(313,12),(131071,10),(1048447,20)]) else 
  if tag=781 then some (quoteOffer s 1048573 19029953 0 2 0 [(13,9),(43,25),(313,20),(131071,19),(388111,25),(1048447,37)]) else none
private def state36 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607,262111]
private def pick36 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1887 then some (quoteOffer s 499423 13161325 524286 4 0 [(13,35),(43,83),(127,70),(191,31),(313,29),(15607,9),(262111,201)]) else 
  if tag=116 then some (quoteOffer s 524287 6762821 0 2 0 [(43,8),(313,8),(388111,35),(405781,34),(524287,26)]) else 
  if tag=3002 then some (quoteOffer s 524287 3552927 0 16 0 [(43,82),(127,81),(313,33),(405781,141),(524287,109)]) else none
private def state37 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,15607]
private def pick37 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=398 then some (quoteOffer s 388111 1779815 524286 4 0 [(43,11),(127,11),(8191,14),(15607,29)]) else 
  if tag=3040 then some (quoteOffer s 318007 3746569 524286 2 0 [(13,6),(8191,15),(15607,32)]) else 
  if tag=2451 then some (quoteOffer s 499423 1813001 524286 2 0 [(8191,7),(388111,10)]) else 
  if tag=449 then some (quoteOffer s 499423 4089977 524286 2 0 [(43,5),(313,5),(8191,16),(388111,22)]) else 
  if tag=1571 then some (quoteOffer s 524287 2409887 0 2 0 [(8191,10),(388111,13),(405781,12),(524287,10)]) else none
private def state38 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,249727,524287,3445471,16777183]
private def state39 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,249727,524287,4194271,16777183]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2435 then some (quoteOffer s 33554167 817557797 0 2 0 [(13,30),(127,31),(191,17),(16381,19),(107671,15),(249727,26)]) else none
private def state40 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,249727,524287]
private def pick40 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=24462 then some (quoteOffer s 13631383 93967287 0 2 0 [(13,6),(127,7),(191,6),(16381,12),(131071,7),(524287,23)]) else 
  if tag=23210 then some (quoteOffer s 33548287 295324767 0 2 0 [(13,11),(127,10),(191,6),(16381,8),(131071,18),(249727,10)]) else 
  if tag=26993 then some (quoteOffer s 33548287 757315193 0 2 0 [(13,28),(127,16),(191,16),(131071,46),(249727,24)]) else 
  if tag=30419 then some (quoteOffer s 33548287 254045779 0 4 0 [(13,19),(127,11),(191,11),(107671,10),(249727,16),(4194271,61)]) else none
private def state41 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,776221,3445471,4194271,33554167]
private def pick41 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2619 then some (quoteOffer s 1073733343 17149075333 2147483646 2 0 [(13,10),(1951,17),(524287,10),(397425151,22)]) else none
private def state42 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,776221,3445471,4194271]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=754 then some (quoteOffer s 872413567 17170437737 2147483646 2 0 [(13,10),(1951,17),(524287,10),(397425151,22)]) else none
private def state43 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,776221,3995647,4194271,33548287,33554167]
private def state44 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,776221,3995647,4194271]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2152 then some (quoteOffer s 33554167 470705515 0 2 0 [(13,18),(107671,9),(776221,19)]) else none
private def state45 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,776221]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2177 then some (quoteOffer s 4194271 220349785 0 2 0 [(13,9),(1951,7),(16381,27),(524287,53),(776221,9),(4194271,27)]) else none
private def state46 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,1048573,3104887,3445471]
private def state47 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671,131071,388111,524287,1048573]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=527 then some (quoteOffer s 13631383 216336403 0 2 0 [(13,8),(16381,26),(131071,13)]) else none
private def state48 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381,107671]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3178 then some (quoteOffer s 1048573 9029275 0 2 0 [(13,11),(127,8),(191,11),(1951,10),(107671,11),(131071,9)]) else 
  if tag=4021 then some (quoteOffer s 1261363 11506283 0 2 0 [(13,10),(191,10),(1951,12),(107671,14),(131071,11)]) else none
private def state49 : State := follow initial [11,31,43,61,79,127,157,191,313,1951,8191,16381]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=525 then some (quoteOffer s 249727 1548119 524286 16 0 [(13,47),(43,50),(127,88),(191,63),(313,69)]) else 
  if tag=759 then some (quoteOffer s 388111 2560037 524286 2 0 [(43,8),(127,8)]) else 
  if tag=3792 then some (quoteOffer s 349933 1870153 524286 2 0 [(43,6),(127,11),(191,9)]) else 
  if tag=983 then some (quoteOffer s 524287 4529947 0 2 0 [(13,6),(43,14),(127,14),(191,5),(313,6),(131071,5),(524287,18)]) else 
  if tag=490 then some (quoteOffer s 524287 11209849 0 2 0 [(13,5),(43,14),(313,13),(131071,11),(388111,58),(524287,43)]) else 
  if tag=3214 then some (quoteOffer s 776221 14957065 0 256 0 [(131071,1826),(349933,2736),(388111,2467),(524287,7304)]) else none
private def state50 : State := follow initial [11,31,43,61,79,127,157,191,313,1951]
private def pick50 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3373 then some (quoteOffer s 131071 936595 524286 2 0 [(1951,16),(8191,15)]) else 
  if tag=366 then some (quoteOffer s 131071 954091 524286 2 0 [(127,5),(191,5),(1951,16),(8191,15)]) else 
  if tag=2379 then some (quoteOffer s 249727 3195329 524286 2 0 [(43,10),(127,10),(8191,49)]) else none
private def state51 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,101503,262111,524221]
private def state52 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,101503]
private def state53 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,388111,776221,4194271,33554167,397425151,1073733343]
private def state54 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,388111,776221,4194271,33554167]
private def state55 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,388111,776221,4194271]
private def state56 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,388111]
private def pick56 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2086 then some (quoteOffer s 15990781 244449307 0 2 0 [(13,9),(2503,12),(131071,15),(776221,10)]) else 
  if tag=3603 then some (quoteOffer s 82018303 3809536749 2147483646 2 0 [(7995391,60),(33554167,15),(82018303,24)]) else none
private def state57 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,499711]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3575 then some (quoteOffer s 20181823 175079381 0 2 0 [(13,7),(127,8),(191,6),(2503,9),(5503,6),(131071,14),(499711,11)]) else 
  if tag=4074 then some (quoteOffer s 16777183 384770213 0 16 0 [(13,202),(127,214),(191,196),(2503,151),(5503,77),(131071,246),(499711,193)]) else 
  if tag=1347 then some (quoteOffer s 18313951 1436764681 0 2 0 [(127,28),(191,30),(2503,71),(499711,90),(572311,20),(4194271,172)]) else 
  if tag=2286 then some (quoteOffer s 13631383 553162865 0 2 0 [(13,21),(191,17),(5503,17),(131071,33),(499711,35)]) else 
  if tag=3924 then some (quoteOffer s 16777183 613493553 0 2 0 [(13,23),(191,19),(5503,19),(131071,37),(499711,39)]) else 
  if tag=3021 then some (quoteOffer s 13631383 232096817 0 2 0 [(127,5),(191,8),(2503,12),(5503,7),(499711,15)]) else 
  if tag=577 then some (quoteOffer s 16777183 257486713 0 2 0 [(127,6),(191,9),(2503,13),(5503,8),(499711,17)]) else 
  if tag=456 then some (quoteOffer s 20181823 1561176985 0 256 0 [(13,7330),(127,7985),(191,7652),(2503,9746),(5503,4232),(131071,16026),(499711,12497)]) else 
  if tag=348 then some (quoteOffer s 33554167 752079205 0 2 0 [(127,16),(191,16),(2503,37),(499711,48)]) else 
  if tag=1345 then some (quoteOffer s 20181823 602240053 0 2 0 [(2503,30),(131071,36),(499711,38),(20181823,15)]) else none
private def state58 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183,63463423]
private def state59 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183,67268671]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1158 then some (quoteOffer s 436204183 4263897023 2147483646 16 0 [(13,99),(61,94),(127,102),(2503,58),(524221,50),(16777183,40)]) else none
private def state60 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183,82018303,99356671]
private def pick60 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2264 then some (quoteOffer s 2885156863 171802548425 0 16 0 [(13,74),(61,273),(5503,228),(524221,42),(4194271,75),(99356671,459)]) else 
  if tag=3588 then some (quoteOffer s 27358820799 5909505301741 0 2 0 [(13,44),(524221,87),(4194271,172),(656146423,44),(2885156863,65)]) else 
  if tag=3758 then some (quoteOffer s 65489881087 1979297825341 0 2 0 [(13,15),(524221,29),(4194271,58),(656146423,15),(2885156863,22)]) else none
private def state61 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183,82018303,109051903,656146423]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=395 then some (quoteOffer s 83315653891 804973544667 0 16 0 [(191,95),(524221,157),(4194271,188),(2885156863,70)]) else 
  if tag=1728 then some (quoteOffer s 83315653891 1847701426997 0 4 0 [(127,11),(524221,54),(4194271,108),(2885156863,41),(83315653891,89)]) else none
private def state62 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183,82018303]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14059 then some (quoteOffer s 436204183 3650104251 2147483646 4 0 [(13,17),(61,18),(127,18),(5503,12),(524221,12),(16777183,9),(82018303,45)]) else 
  if tag=13158 then some (quoteOffer s 436204183 8195087437 2147483646 2 0 [(61,22),(127,11),(5503,13),(524221,11),(82018303,50),(436204183,10)]) else 
  if tag=2027 then some (quoteOffer s 656146423 4979117893 2147483646 2 0 [(13,12),(61,10),(127,12),(5503,9),(16777183,6)]) else 
  if tag=10355 then some (quoteOffer s 656146423 12541266133 2147483646 2 0 [(61,25),(127,15),(5503,21),(436204183,15)]) else none
private def state63 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,16777183]
private def pick63 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1256 then some (quoteOffer s 116649811 1814668677 0 2 0 [(13,12),(61,8),(127,6),(191,11),(2503,11),(5503,8),(524221,8),(4194271,9)]) else 
  if tag=2639 then some (quoteOffer s 341053927 5836741601 2147483646 16 0 [(61,150),(127,89),(191,289),(2503,279),(5503,146),(524221,178)]) else none
private def state64 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,25985023,33554167]
private def state65 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,31981567,33554167,82018303]
private def pick65 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1298 then some (quoteOffer s 656146423 4155395823 2147483646 2 0 [(13,12),(127,8),(5503,7),(524287,10),(33554167,16)]) else 
  if tag=4047 then some (quoteOffer s 865599487 9886559609 2147483646 16 0 [(13,182),(127,93),(5503,129),(524287,182),(33554167,295)]) else 
  if tag=2766 then some (quoteOffer s 656146423 9708103521 2147483646 4 0 [(13,55),(127,36),(191,10),(5503,29),(524221,14),(524287,45),(33554167,73)]) else 
  if tag=211 then some (quoteOffer s 872413567 12180743529 2147483646 2 0 [(13,7),(127,15),(5503,20),(524287,7),(33554167,46)]) else 
  if tag=1199 then some (quoteOffer s 872413567 39841385377 2147483646 2 0 [(127,47),(5503,65),(33554167,149),(872413567,6)]) else 
  if tag=2541 then some (quoteOffer s 1425925434256 62740723957163 0 2 0 [(5503,10),(31981567,6),(82018303,8),(1073733343,8),(333262615561,24)]) else none
private def state66 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,31981567,33554167]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1742 then some (quoteOffer s 865599487 10107031345 2147483646 2 0 [(13,24),(127,13),(524221,7),(524287,24),(33554167,38)]) else 
  if tag=4083 then some (quoteOffer s 400504843 3232656337 2147483646 16 0 [(127,35),(191,106),(2503,152),(5503,84),(33554167,97)]) else none
private def state67 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,33554167,63463423,67268671]
private def state68 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271,33554167]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2754 then some (quoteOffer s 656146423 4512627237 2147483646 2 0 [(61,13),(127,5),(524221,6),(524287,7),(33554167,17)]) else none
private def state69 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,4194271]
private def pick69 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1312 then some (quoteOffer s 67268671 1049473025 0 2 0 [(13,39),(61,12),(127,17),(191,26),(2503,52),(5503,5),(524221,6),(4194271,5)]) else none
private def state70 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,7995391,10172191,16777183]
private def pick70 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=456 then some (quoteOffer s 109051903 1640237007 0 4 0 [(191,17),(524221,17),(7995391,52),(67108351,25)]) else none
private def state71 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,7995391,13631383]
private def state72 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287,7995391,15990781,16777183]
private def state73 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,524287]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2686 then some (quoteOffer s 16777183 136530641 0 2 0 [(13,9),(61,18),(127,11),(191,8),(2503,7),(5503,7),(131071,11)]) else 
  if tag=1224 then some (quoteOffer s 20181823 223123769 0 2 0 [(13,9),(127,10),(191,7),(2503,11),(5503,7),(131071,18)]) else 
  if tag=2780 then some (quoteOffer s 16777183 178599513 0 2 0 [(13,7),(61,23),(191,6),(5503,9),(131071,11)]) else 
  if tag=1024 then some (quoteOffer s 20181823 167512325 0 2 0 [(13,7),(61,21),(127,8),(191,5),(2503,9),(5503,8),(131071,13)]) else 
  if tag=3132 then some (quoteOffer s 16777183 808957177 0 16 0 [(13,238),(191,193),(5503,193),(131071,386),(524221,33),(7995391,102)]) else 
  if tag=2223 then some (quoteOffer s 33292033 653478541 0 2 0 [(13,24),(127,14),(191,25),(2503,32),(5503,15),(131071,39)]) else 
  if tag=3368 then some (quoteOffer s 33292033 639557109 0 2 0 [(13,24),(127,13),(191,24),(2503,32),(5503,15),(131071,39),(7995391,10)]) else 
  if tag=2861 then some (quoteOffer s 16777183 1460209033 0 2 0 [(13,54),(61,183),(191,46),(5503,83),(131071,88),(524221,8)]) else 
  if tag=2293 then some (quoteOffer s 16777183 211296847 0 16 0 [(61,212),(127,55),(191,52),(2503,83),(5503,78)]) else 
  if tag=4050 then some (quoteOffer s 33292033 371892355 0 256 0 [(13,1747),(191,1416),(2503,2322),(5503,1416),(7995391,745)]) else none
private def state74 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221,572311,4194271,7995391]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2194 then some (quoteOffer s 99356671 3238622789 2147483646 2 0 [(191,17),(524221,17),(7995391,51),(33554167,13),(82018303,20)]) else none
private def state75 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524221]
private def pick75 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3426 then some (quoteOffer s 2289247 20080367 0 4 0 [(61,21),(131071,39),(2289247,36)]) else 
  if tag=1644 then some (quoteOffer s 4194271 31129021 0 2 0 [(13,5),(61,16),(191,5),(131071,5),(2795521,23)]) else none
private def state76 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,572311,4194271,7995391,16777183,33554167,82018303]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1578 then some (quoteOffer s 293023231 5898953249 2147483646 2 0 [(127,6),(33554167,22),(82018303,36),(255852511,47)]) else 
  if tag=779 then some (quoteOffer s 2147483647 63648947445 0 2 0 [(572311,14),(99356671,21),(1023410041,8)]) else none
private def state77 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,572311,4194271,7995391]
private def pick77 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=124 then some (quoteOffer s 99356671 1348498095 0 2 0 [(191,6),(2503,6),(572311,19),(7995391,22),(33554167,6)]) else 
  if tag=2767 then some (quoteOffer s 99356671 1780007975 0 2 0 [(7995391,28),(33554167,7),(82018303,11)]) else 
  if tag=2508 then some (quoteOffer s 99356671 11021599825 2147483646 2 0 [(572311,151),(7995391,173),(33554167,42)]) else none
private def state78 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,572311,4194271]
private def state79 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2542591,7995391]
private def state80 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2795521,5591041,67108351]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=283 then some (quoteOffer s 511703623 8618308501 2147483646 2 0 [(61,17),(191,6),(1048573,17),(67108351,65)]) else 
  if tag=1947 then some (quoteOffer s 45801807871 355181026015 0 2 0 [(61,13),(191,9),(2503,12),(262111,8),(5591041,7),(109051903,15)]) else 
  if tag=125 then some (quoteOffer s 536866807 9944946201 2147483646 2 0 [(61,20),(1048573,19),(489546751,41)]) else 
  if tag=1432 then some (quoteOffer s 11450451967 294797265577 0 2 0 [(13,6),(5591041,26),(67108351,6),(116649811,79)]) else none
private def state81 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2795521,5591041,82018303]
private def state82 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2795521,7995391,13631383]
private def state83 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2795521,7995391,15990781]
private def state84 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573,1397761,2795521]
private def pick84 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1899 then some (quoteOffer s 13631383 394008373 0 2 0 [(13,15),(61,50),(191,5),(2503,20),(131071,24),(2795521,18)]) else 
  if tag=1604 then some (quoteOffer s 116649811 1653997139 0 2 0 [(13,8),(61,15),(191,7),(2503,7),(131071,11),(1048573,9)]) else none
private def state85 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1048573]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=633 then some (quoteOffer s 2542591 68955509 0 2 0 [(13,14),(61,35),(127,14),(191,7),(2503,14),(5503,6),(131071,66)]) else 
  if tag=2012 then some (quoteOffer s 9693631 124094145 0 2 0 [(13,5),(61,16),(2503,7),(1397761,12),(4194271,15)]) else 
  if tag=3764 then some (quoteOffer s 4578493 133124625 0 4 0 [(61,134),(127,51),(2503,55),(4194271,32)]) else none
private def state86 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287,1221463,1397761,2795521]
private def state87 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,262111,524287]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3715 then some (quoteOffer s 10172191 82890853 0 4 0 [(61,21),(127,10),(2503,9),(131071,11),(524287,40),(572311,37)]) else 
  if tag=3691 then some (quoteOffer s 2289247 44617061 0 2 0 [(61,23),(127,9),(2503,9),(131071,43),(524287,11),(2289247,39)]) else 
  if tag=1110 then some (quoteOffer s 4194271 69161241 0 2 0 [(13,13),(61,35),(191,6),(131071,11),(524287,17),(2795521,50)]) else 
  if tag=2942 then some (quoteOffer s 5591041 411430225 0 2 0 [(61,206),(2503,21),(524287,99),(2795521,19),(4194271,50)]) else 
  if tag=1974 then some (quoteOffer s 5591041 54095013 0 16 0 [(13,53),(61,217),(191,53),(524287,104),(4194271,52)]) else 
  if tag=660 then some (quoteOffer s 656146423 15895312485 2147483646 2 0 [(191,12),(5503,23),(1048573,30)]) else none
private def state88 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,851863,4194271,33554167,63963007,127926013]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=549 then some (quoteOffer s 2885156863 45185925867 0 4 0 [(2503,15),(5503,18),(388111,33),(851863,21),(127926013,23)]) else 
  if tag=4072 then some (quoteOffer s 7771534663 479886270361 0 2 0 [(2503,57),(388111,151),(851863,57),(127926013,118),(2885156863,6)]) else none
private def state89 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,851863,4194271,33554167,63963007,198712831]
private def state90 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,851863,4194271]
private def pick90 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=14120 then some (quoteOffer s 82018303 1829844161 0 2 0 [(2503,9),(5503,9),(388111,37),(851863,5),(63963007,58)]) else 
  if tag=8953 then some (quoteOffer s 440768287 22629515029 2147483646 2 0 [(2503,5),(5503,32),(388111,114),(851863,52),(33554167,85),(63963007,45)]) else 
  if tag=11561 then some (quoteOffer s 881536573 4397845135 2147483646 16 0 [(851863,81),(33554167,132),(63963007,69)]) else 
  if tag=111 then some (quoteOffer s 656146423 11197067645 2147483646 2 0 [(5503,16),(851863,26),(33554167,42)]) else 
  if tag=10438 then some (quoteOffer s 881536573 31260644569 2147483646 16 0 [(388111,79),(851863,574),(33554167,932),(63963007,489)]) else none
private def state91 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007,67108351,440768287]
private def state92 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007,67108351]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2724 then some (quoteOffer s 872413567 6582612445 2147483646 2 0 [(5503,10),(63963007,13)]) else 
  if tag=2344 then some (quoteOffer s 872413567 16602615625 2147483646 2 0 [(13,10),(5503,24),(524287,10),(63963007,33)]) else none
private def state93 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007,82018303,127926013,2147483647]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2093 then some (quoteOffer s 8529903511 525049578037 0 2 0 [(13,77),(5503,12),(131071,33),(388111,166),(2096893,75),(127926013,129)]) else none
private def state94 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007,82018303,198712831]
private def state95 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007,82018303]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=159 then some (quoteOffer s 8529903511 64322193207 0 4 0 [(13,19),(388111,41),(2096893,19),(127926013,32)]) else 
  if tag=1032 then some (quoteOffer s 872413567 6662955023 2147483646 2 0 [(5503,10),(63963007,14)]) else none
private def state96 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,63963007]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=123 then some (quoteOffer s 127926013 3813539005 2147483646 4 0 [(13,18),(2503,34),(5503,36),(388111,154),(524287,18),(63963007,15)]) else none
private def state97 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,67108351,82018303,198712831]
private def state98 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2096893,67108351]
private def pick98 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1884 then some (quoteOffer s 198712831 1842413651 0 2 0 [(13,5),(2503,9),(5503,9),(388111,10),(524287,5),(67108351,14)]) else 
  if tag=2328 then some (quoteOffer s 397425661 2398331207 2147483646 2 0 [(13,6),(2503,11),(5503,11),(524287,6),(67108351,18)]) else none
private def state99 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,2289247]
private def pick99 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1881 then some (quoteOffer s 67108351 1179379245 0 2 0 [(2503,58),(388111,24),(63963007,37)]) else 
  if tag=1506 then some (quoteOffer s 127926013 1377285437 0 2 0 [(388111,28),(67108351,11),(82018303,9)]) else none
private def state100 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,3104887,6209773,63963007,82018303,656146423]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2522 then some (quoteOffer s 53217221797 937910518165 0 2 0 [(13,10),(5503,21),(131071,58),(1048447,28),(6209773,19),(656146423,7)]) else none
private def state101 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,3104887,6209773,63963007]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1548 then some (quoteOffer s 2147483647 38396247621 0 256 0 [(13,4130),(5503,6814),(131071,1505),(524287,2497),(1048447,2289),(82018303,1153)]) else none
private def state102 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447,3104887,6209773,67108351,82018303]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1384 then some (quoteOffer s 3489654271 45056968547 0 2 0 [(13,12),(5503,5),(499711,5),(1048447,21),(82018303,10),(536866807,7)]) else none
private def state103 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048447]
private def pick103 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=818 then some (quoteOffer s 16777183 208948221 0 2 0 [(13,8),(2503,11),(131071,13),(499711,14)]) else 
  if tag=833 then some (quoteOffer s 16777183 606841053 0 2 0 [(13,23),(2503,30),(131071,37),(499711,38)]) else 
  if tag=3709 then some (quoteOffer s 16777183 185629789 0 2 0 [(13,7),(2503,10),(499711,12),(4194271,23)]) else 
  if tag=1574 then some (quoteOffer s 109051903 1638033459 0 2 0 [(388111,33),(82018303,10)]) else none
private def state104 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048573,3104887,6209773,63963007,82018303,656146423]
private def state105 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048573,3104887,6209773,63963007,82018303]
private def state106 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048573,3104887,6209773,63963007,127926013,164016583]
private def state107 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048573,3104887,6209773,63963007]
private def pick107 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=302 then some (quoteOffer s 440768287 42037661677 2147483646 2 0 [(5503,59),(8191,45),(131071,34),(1048573,79),(63963007,83)]) else 
  if tag=2755 then some (quoteOffer s 440768287 5664043015 2147483646 2 0 [(13,5),(5503,9),(8191,7),(131071,6),(1048573,11)]) else 
  if tag=204 then some (quoteOffer s 881536573 15020880549 2147483646 2 0 [(13,12),(8191,12),(131071,17),(1048573,28),(127926013,7)]) else none
private def state108 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287,1048573,3104887,6209773,67108351]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=748 then some (quoteOffer s 30521880832 2441750470737 0 2 0 [(13,37),(8191,13),(499711,10),(1048573,11),(6209773,48),(536866807,14),(656146423,15)]) else none
private def state109 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,524287]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=138 then some (quoteOffer s 2289247 163565965 0 2 0 [(13,23),(2503,8),(131071,156),(388111,211),(499711,11),(524287,39)]) else 
  if tag=595 then some (quoteOffer s 16777183 223454967 0 2 0 [(13,9),(2503,11),(131071,14),(499711,14),(776221,9)]) else 
  if tag=864 then some (quoteOffer s 13631383 208823201 0 2 0 [(13,8),(2503,11),(131071,13),(499711,14)]) else 
  if tag=457 then some (quoteOffer s 16777183 681515685 0 2 0 [(2503,34),(8191,9),(499711,43),(776221,28)]) else 
  if tag=2092 then some (quoteOffer s 63963007 670004209 0 2 0 [(13,25),(2503,33),(8191,9),(131071,40),(776221,27)]) else 
  if tag=926 then some (quoteOffer s 67108351 3531507841 2147483646 2 0 [(2503,173),(8191,44),(388111,72),(1048573,7),(63963007,111)]) else 
  if tag=3494 then some (quoteOffer s 67108351 770949097 0 2 0 [(13,29),(2503,38),(8191,10),(776221,32),(63963007,25)]) else 
  if tag=342 then some (quoteOffer s 82018303 4669018333 2147483646 2 0 [(2503,57),(8191,57),(388111,94),(1048573,9),(63963007,146),(67108351,35)]) else 
  if tag=3306 then some (quoteOffer s 82018303 450111213 0 16 0 [(13,133),(2503,44),(8191,44),(776221,145),(63963007,113)]) else 
  if tag=2159 then some (quoteOffer s 127926013 26500167733 2147483646 2 0 [(5503,37),(8191,10),(13631383,61),(63963007,52),(82018303,162)]) else none
private def state110 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,572311,776221,4194271]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=471 then some (quoteOffer s 33554167 635950145 0 2 0 [(2503,32),(8191,8),(499711,40),(572311,9),(776221,26)]) else none
private def state111 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,499711,572311]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=896 then some (quoteOffer s 18313951 235561557 0 2 0 [(2503,12),(131071,15),(499711,15)]) else none
private def state112 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,776221,4194271,7995391,16777183]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2411 then some (quoteOffer s 3179401207 52521991159 0 4 0 [(572311,23),(7995391,26),(164016583,21),(397425151,34)]) else 
  if tag=1589 then some (quoteOffer s 83986578097 1786302515141 0 2 0 [(4194271,52),(1023410041,55)]) else none
private def state113 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,776221,4194271,7995391]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=1389 then some (quoteOffer s 33554167 3113783365 2147483646 2 0 [(2503,152),(8191,38),(572311,43),(776221,126),(7995391,49)]) else 
  if tag=8193 then some (quoteOffer s 99356287 1819724353 0 2 0 [(2503,23),(8191,23),(572311,25),(776221,19),(7995391,29),(33554167,7)]) else 
  if tag=12971 then some (quoteOffer s 99356287 7890689965 2147483646 2 0 [(572311,108),(776221,80),(7995391,124),(33554167,30),(82018303,49)]) else 
  if tag=9796 then some (quoteOffer s 293023231 5372836705 2147483646 2 0 [(33554167,21),(82018303,33),(255852511,42)]) else none
private def state114 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,776221,4194271]
private def state115 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048447,2096893,4194271,33554167,82018303]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4013 then some (quoteOffer s 656146423 3581731199 2147483646 4 0 [(61,17),(388111,37),(524287,11),(33554167,27)]) else 
  if tag=885 then some (quoteOffer s 794851327 10846139193 2147483646 4 0 [(61,60),(388111,15),(524287,26),(33554167,81)]) else 
  if tag=189 then some (quoteOffer s 656146423 25331432905 2147483646 2 0 [(61,73),(388111,128),(524287,27),(572311,6),(33554167,95)]) else none
private def state116 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048447,2096893,7995391]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1455 then some (quoteOffer s 67108351 1406623681 0 2 0 [(2503,69),(388111,29),(7995391,22)]) else 
  if tag=1607 then some (quoteOffer s 82018303 2539478813 2147483646 2 0 [(388111,52),(572311,35),(67108351,19)]) else 
  if tag=1775 then some (quoteOffer s 82018303 992142123 0 2 0 [(388111,20),(7995391,16),(67108351,8)]) else 
  if tag=1366 then some (quoteOffer s 82018303 3402412741 2147483646 4 0 [(388111,137),(67108351,51),(82018303,42)]) else 
  if tag=3375 then some (quoteOffer s 198712831 1494227053 0 16 0 [(388111,61),(7995391,187),(67108351,90),(82018303,73)]) else 
  if tag=2638 then some (quoteOffer s 397425661 4751899765 2147483646 2 0 [(67108351,36),(82018303,29),(255852511,38)]) else none
private def state117 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048447,3104887,4194271]
private def state118 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048447,3104887]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3259 then some (quoteOffer s 82018303 12080985961 2147483646 2 0 [(1048447,6),(7995391,189),(67108351,91),(82018303,74)]) else none
private def state119 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048447]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1692 then some (quoteOffer s 4194271 46913973 0 2 0 [(61,24),(524287,12),(572311,11)]) else 
  if tag=1180 then some (quoteOffer s 7995391 68060425 0 2 0 [(61,9),(524287,17),(572311,15),(4194271,9)]) else none
private def state120 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048573,3104887,4194271,6209773,33554167]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1071 then some (quoteOffer s 1073733343 4822919923 2147483646 2 0 [(61,10),(1048573,9),(164016583,15)]) else 
  if tag=2162 then some (quoteOffer s 1073733343 33662626297 2147483646 2 0 [(61,66),(1048573,63),(164016583,103)]) else none
private def state121 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1048573,3104887]
private def pick121 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2511 then some (quoteOffer s 82018303 14289471733 2147483646 2 0 [(1048573,27),(7995391,224),(82018303,88)]) else none
private def state122 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311,1144621,3104887]
private def state123 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,572311]
private def pick123 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4038 then some (quoteOffer s 1221463 125497345 0 2 0 [(61,63),(2503,7),(131071,120),(388111,162),(524287,30),(572311,28)]) else 
  if tag=3488 then some (quoteOffer s 4194271 136091361 0 2 0 [(61,69),(2503,7),(572311,30),(4194271,17)]) else 
  if tag=1684 then some (quoteOffer s 4194271 118210749 0 2 0 [(61,60),(2503,6),(524287,29),(4194271,15)]) else none
private def state124 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,851863,1048573,31981567,67108351,397425151]
private def state125 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,851863,1048573]
private def pick125 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1204 then some (quoteOffer s 536866807 5608523993 2147483646 2 0 [(5503,8),(851863,13),(1048573,11)]) else 
  if tag=1235 then some (quoteOffer s 99356287 1412074189 0 2 0 [(61,6),(776221,15),(1048573,6),(67108351,11),(82018303,9)]) else 
  if tag=3603 then some (quoteOffer s 656146423 5445075489 2147483646 2 0 [(5503,8),(851863,13),(1048573,11),(397425151,7)]) else 
  if tag=646 then some (quoteOffer s 1744615423 14152532965 2147483646 2 0 [(5503,20),(1048573,27),(397425151,18)]) else 
  if tag=2919 then some (quoteOffer s 1744615423 47848624945 2147483646 2 0 [(5503,67),(1048573,90),(397425151,61)]) else none
private def state126 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,31981567,397425151,2147483647]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=813 then some (quoteOffer s 272956915711 5397017681681 0 2 0 [(13,25),(2503,26),(5503,22),(1048573,25),(4194271,9),(397425151,27),(137422045183,20)]) else 
  if tag=2817 then some (quoteOffer s 272956915711 2698370163045 0 2 0 [(13,13),(2503,12),(5503,12),(1048573,13),(397425151,14)]) else 
  if tag=2754 then some (quoteOffer s 1099376361463 179049496754557 0 2 0 [(1048573,82),(451346726911,199),(1099376361463,82)]) else none
private def state127 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,31981567,397425151]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3790 then some (quoteOffer s 27913852927 624895738973 0 2 0 [(13,7),(2503,5),(1048447,19),(4194271,19),(31981567,6),(2885156863,7)]) else 
  if tag=4077 then some (quoteOffer s 272956915711 2112358884783 0 2 0 [(13,10),(1048573,10),(397425151,11),(2885156863,23)]) else none
private def state128 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,397425151,1073733343,2147477503]
private def state129 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,397425151,1073733343,2147483647,2885156863]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2135 then some (quoteOffer s 272956915711 5485133584437 0 2 0 [(13,25),(61,21),(1048573,25),(1073733343,21),(2885156863,60)]) else none
private def state130 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,397425151,1073733343]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3384 then some (quoteOffer s 5729987743 39086659647 0 2 0 [(13,5),(61,8),(5503,8),(1048447,19),(397425151,13)]) else none
private def state131 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,397425151,2046820351]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3510 then some (quoteOffer s 2885156863 54565259437 0 2 0 [(13,14),(2503,13),(5503,13),(1048447,27),(397425151,69)]) else none
private def state132 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,397425151]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3100 then some (quoteOffer s 2885156863 20463529751 0 2 0 [(13,5),(61,8),(2503,9),(5503,5),(1048447,10),(397425151,26)]) else 
  if tag=1426 then some (quoteOffer s 3179401207 26863046807 0 2 0 [(13,6),(61,11),(2503,12),(5503,7),(1048447,13),(397425151,9)]) else 
  if tag=3097 then some (quoteOffer s 3179401207 29549325049 0 2 0 [(13,7),(61,12),(2503,13),(5503,8),(1048447,14),(397425151,10)]) else 
  if tag=3460 then some (quoteOffer s 2885156863 49748292753 0 2 0 [(13,5),(61,20),(2503,20),(1048447,24),(397425151,63)]) else 
  if tag=33 then some (quoteOffer s 5729987743 42995072555 0 2 0 [(13,5),(61,8),(5503,8),(1048447,21),(397425151,14)]) else 
  if tag=773 then some (quoteOffer s 3179401207 35013001363 0 4 0 [(61,28),(2503,28),(1048447,33),(397425151,23)]) else 
  if tag=4064 then some (quoteOffer s 3179401207 77028513169 0 2 0 [(13,8),(61,31),(2503,31),(1048447,37),(397425151,25)]) else 
  if tag=1542 then some (quoteOffer s 5003116543 130029120165 0 2 0 [(13,14),(61,10),(2503,9),(1048447,61),(397425151,41)]) else 
  if tag=3600 then some (quoteOffer s 5729987743 62072506409 0 16 0 [(13,49),(61,95),(2503,40),(5503,87),(1048447,237)]) else none
private def state133 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,440768287]
private def state134 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167,1073733343]
private def state135 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,33554167]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1780 then some (quoteOffer s 2046820351 17893512833 2147483646 16 0 [(13,34),(61,57),(2503,58),(5503,199),(1048447,67),(1048573,267)]) else none
private def state136 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,42967423]
private def state137 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,82018303,99356287,109051903]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=931 then some (quoteOffer s 53217328663 1984589861973 0 2 0 [(1048447,58),(4194271,58),(2885156863,22)]) else none
private def state138 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271,82018303]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3957 then some (quoteOffer s 109051903 1811508003 0 16 0 [(13,81),(61,60),(776221,146),(1048573,79),(4194271,56),(82018303,89)]) else none
private def state139 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573,4194271]
private def pick139 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2263 then some (quoteOffer s 109051903 1167084117 0 2 0 [(13,7),(61,5),(2503,6),(5503,6),(776221,12),(1048573,6),(4194271,5)]) else none
private def state140 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1048573]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2236 then some (quoteOffer s 15990781 270962659 0 2 0 [(13,10),(2503,14),(131071,17),(776221,11),(7995391,5)]) else 
  if tag=2496 then some (quoteOffer s 67108351 940227457 0 2 0 [(13,35),(2503,46),(5503,5),(776221,38),(1048573,5)]) else none
private def state141 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,1221463]
private def pick141 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2970 then some (quoteOffer s 33554167 450830193 0 2 0 [(13,17),(776221,19),(1221463,12)]) else none
private def state142 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,2096893,2289247,4578493,16777183]
private def state143 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221,1048447,2096893,2289247]
private def state144 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,776221]
private def pick144 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1322 then some (quoteOffer s 2289247 65233185 0 2 0 [(13,13),(61,33),(5503,7),(131071,63),(524287,16)]) else 
  if tag=1878 then some (quoteOffer s 4194271 106741497 0 2 0 [(13,20),(61,54),(2503,6),(5503,11),(131071,17),(524287,26),(776221,5)]) else 
  if tag=1600 then some (quoteOffer s 7995391 156539245 0 2 0 [(13,19),(61,33),(2503,8),(5503,21),(524287,38),(776221,7),(4194271,19)]) else 
  if tag=3005 then some (quoteOffer s 4578493 130641841 0 2 0 [(61,66),(2503,7),(524287,32),(776221,6),(4194271,16)]) else none
private def state145 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,1048447,1048573,1221463]
private def state146 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,1048447,1048573,2096893,2289247,3104887]
private def state147 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,1048447,1048573,2096893]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1361 then some (quoteOffer s 82018303 1012437503 0 2 0 [(388111,21),(7995391,16)]) else 
  if tag=3049 then some (quoteOffer s 198712831 1540743003 0 2 0 [(388111,8),(7995391,25),(33554167,6),(82018303,10)]) else 
  if tag=2251 then some (quoteOffer s 397425661 2495760493 2147483646 4 0 [(1048573,10),(33554167,19),(82018303,31),(255852511,40)]) else 
  if tag=3692 then some (quoteOffer s 511705021 21699783481 2147483646 4 0 [(1048573,81),(33554167,162),(82018303,265),(511705021,170)]) else none
private def state148 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287,1048447,1221463]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2921 then some (quoteOffer s 2289247 127360669 0 2 0 [(13,18),(131071,122),(388111,165),(524287,31),(1221463,53)]) else 
  if tag=47 then some (quoteOffer s 4194271 80267269 0 16 0 [(13,92),(131071,98),(524287,154),(1221463,263),(3104887,414)]) else none
private def state149 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,524287]
private def pick149 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3129 then some (quoteOffer s 1221463 11532539 0 2 0 [(13,11),(61,6),(5503,11),(131071,11),(388111,15)]) else 
  if tag=3123 then some (quoteOffer s 1221463 15689325 0 2 0 [(61,8),(131071,15),(388111,21)]) else 
  if tag=2047 then some (quoteOffer s 2096893 95440369 0 2 0 [(13,88),(61,48),(2503,5),(5503,80),(131071,92),(388111,123),(524287,23)]) else 
  if tag=3373 then some (quoteOffer s 1221463 95436025 0 2 0 [(13,88),(61,48),(2503,5),(5503,80),(131071,92),(388111,123)]) else 
  if tag=280 then some (quoteOffer s 1221463 27172273 0 2 0 [(13,24),(5503,24),(131071,26),(388111,36),(524287,7),(1221463,12)]) else 
  if tag=1364 then some (quoteOffer s 2289247 42450689 0 2 0 [(13,7),(131071,41),(388111,55),(1221463,18)]) else 
  if tag=2685 then some (quoteOffer s 2289247 39258709 0 2 0 [(13,7),(61,20),(5503,6),(131071,38),(388111,51),(524287,10)]) else 
  if tag=537 then some (quoteOffer s 4194271 32286387 0 2 0 [(13,6),(61,17),(5503,5),(131071,5),(3104887,21)]) else 
  if tag=2282 then some (quoteOffer s 3104887 44973565 0 2 0 [(61,23),(131071,43),(524287,11),(2289247,40)]) else 
  if tag=764 then some (quoteOffer s 4194271 168899353 0 2 0 [(61,85),(2503,9),(131071,11),(524287,41),(2289247,148),(3104887,109)]) else 
  if tag=1065 then some (quoteOffer s 4578493 34600481 0 256 0 [(61,2216),(524287,1056),(3104887,2853),(4194271,528)]) else 
  if tag=1820 then some (quoteOffer s 4578493 262762297 0 2 0 [(61,132),(2503,13),(524287,63),(3104887,170),(4194271,32)]) else 
  if tag=1535 then some (quoteOffer s 82018303 4197770569 2147483646 2 0 [(1048573,8),(7995391,66),(33554167,16),(82018303,26)]) else none
private def state150 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,572311,776221,1048447,1144621,2096893]
private def state151 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111,572311]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1383 then some (quoteOffer s 1221463 71783509 0 2 0 [(61,36),(131071,69),(388111,93),(572311,16),(1048447,137)]) else 
  if tag=2163 then some (quoteOffer s 2096893 35534633 0 2 0 [(61,18),(131071,34),(388111,46)]) else none
private def state152 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,388111]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3901 then some (quoteOffer s 1048447 10667795 0 2 0 [(13,10),(5503,10),(131071,11),(388111,14)]) else 
  if tag=1245 then some (quoteOffer s 1221463 8141109 0 2 0 [(13,8),(61,5),(5503,8),(131071,8),(388111,11),(1048447,16)]) else 
  if tag=102 then some (quoteOffer s 2096893 29741557 0 2 0 [(13,27),(5503,26),(131071,29),(388111,39)]) else 
  if tag=29 then some (quoteOffer s 1221463 17761417 0 2 0 [(13,16),(5503,16),(131071,17),(388111,23),(1048447,34),(1221463,8)]) else none
private def state153 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,499711,524287,572311,1048447]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2421 then some (quoteOffer s 18313951 1592675929 0 2 0 [(127,31),(191,34),(2503,78),(499711,100),(572311,22),(4194271,190)]) else 
  if tag=1104 then some (quoteOffer s 4194271 127496085 0 2 0 [(127,24),(2503,27),(499711,8),(524287,31),(572311,28),(4194271,16)]) else 
  if tag=2084 then some (quoteOffer s 33554167 832582133 0 2 0 [(127,17),(191,17),(2503,41),(499711,53)]) else 
  if tag=974 then some (quoteOffer s 16777183 467534493 0 2 0 [(127,10),(191,10),(2503,23),(499711,30),(4194271,56)]) else 
  if tag=1639 then some (quoteOffer s 293023231 10365715869 2147483646 2 0 [(191,7),(1048447,5),(1048573,20),(33554167,39),(63963007,21)]) else none
private def state154 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,499711,524287,1048447,1048573]
private def pick154 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2072 then some (quoteOffer s 5913944 473115645 0 2 0 [(13,18),(2503,24),(499711,30),(4194271,57)]) else none
private def state155 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,499711]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3641 then some (quoteOffer s 572311 6721323 0 16 0 [(13,54),(127,74),(191,44),(5503,82),(8191,206),(131071,52)]) else 
  if tag=2883 then some (quoteOffer s 1048573 10880669 0 4 0 [(13,24),(127,29),(191,18),(5503,35),(131071,21)]) else 
  if tag=387 then some (quoteOffer s 1397761 85434625 0 2 0 [(13,108),(127,18),(191,64),(2503,16),(5503,42),(131071,82),(499711,6),(524287,21),(1048447,163)]) else 
  if tag=3145 then some (quoteOffer s 1397761 33687489 0 2 0 [(13,27),(191,27),(131071,33),(1397761,49)]) else none
private def state156 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071,524287,572311]
private def state157 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,131071]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3632 then some (quoteOffer s 572311 5029961 0 4 0 [(13,13),(61,20),(127,18),(191,9),(2503,17),(5503,15),(8191,39),(131071,10)]) else 
  if tag=375 then some (quoteOffer s 1221463 9668367 0 2 0 [(13,11),(61,5),(127,13),(191,8),(5503,16),(131071,10)]) else 
  if tag=3529 then some (quoteOffer s 1048573 7278727 0 2 0 [(13,8),(61,12),(127,10),(191,6),(2503,12),(5503,12),(131071,7)]) else 
  if tag=3881 then some (quoteOffer s 1221463 8642317 0 4 0 [(13,19),(61,9),(127,23),(191,14),(5503,27),(131071,17),(1048447,33)]) else 
  if tag=2398 then some (quoteOffer s 1048573 17284241 0 2 0 [(13,20),(61,31),(127,22),(191,14),(2503,26),(5503,28),(131071,17)]) else 
  if tag=1540 then some (quoteOffer s 1397761 10634297 0 2 0 [(13,12),(61,6),(191,9),(5503,8),(131071,11),(1048447,21)]) else 
  if tag=1675 then some (quoteOffer s 1221463 56172649 0 4 0 [(13,141),(127,137),(191,85),(5503,185),(131071,108),(524287,27),(1048447,215),(1221463,46)]) else 
  if tag=266 then some (quoteOffer s 1397761 24104597 0 2 0 [(13,29),(191,19),(5503,14),(131071,23),(1048447,46),(1221463,10)]) else 
  if tag=2310 then some (quoteOffer s 1397761 70131781 0 2 0 [(13,59),(61,36),(191,53),(131071,67),(1048447,134),(1397761,101)]) else 
  if tag=399 then some (quoteOffer s 2096893 27655697 0 2 0 [(13,22),(191,22),(131071,27),(1221463,12),(1397761,40)]) else 
  if tag=1991 then some (quoteOffer s 2542591 16928853 0 4 0 [(131071,33),(1221463,14),(1397761,49)]) else none
private def state158 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503,8191,262111,388111]
private def state159 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,5503]
private def pick159 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=325 then some (quoteOffer s 524287 2460567 0 2 0 [(13,9),(61,5),(2503,5),(5503,9),(8191,10),(388111,13)]) else 
  if tag=4225 then some (quoteOffer s 524287 2925183 0 2 0 [(13,11),(61,6),(127,5),(2503,5),(5503,11),(8191,12),(524287,12)]) else 
  if tag=14232 then some (quoteOffer s 524287 8114221 0 2 0 [(13,28),(61,16),(127,14),(191,7),(2503,14),(5503,30),(524287,31)]) else 
  if tag=4841 then some (quoteOffer s 524287 2908033 0 4 0 [(13,21),(5503,21),(8191,23),(388111,30)]) else 
  if tag=14494 then some (quoteOffer s 572311 3243883 0 2 0 [(61,6),(2503,6),(8191,13),(388111,17),(524287,13)]) else 
  if tag=13790 then some (quoteOffer s 524287 3426645 0 2 0 [(13,12),(127,5),(5503,13),(8191,14),(524287,14)]) else 
  if tag=10278 then some (quoteOffer s 524287 10180581 0 2 0 [(13,34),(127,14),(191,9),(5503,39),(524287,39)]) else 
  if tag=3203 then some (quoteOffer s 572311 5030395 0 2 0 [(13,7),(61,10),(127,9),(191,5),(2503,9),(5503,8),(524287,20)]) else 
  if tag=1227 then some (quoteOffer s 572311 7914977 0 2 0 [(13,7),(5503,7),(8191,31),(388111,41),(524287,31)]) else 
  if tag=15711 then some (quoteOffer s 776221 3422267 0 4 0 [(61,12),(2503,12),(8191,27),(388111,9),(524287,27),(572311,24)]) else 
  if tag=14152 then some (quoteOffer s 572311 4867883 0 2 0 [(13,5),(5503,5),(15493,10),(131071,5),(160183,16),(524287,19)]) else 
  if tag=3204 then some (quoteOffer s 572311 6722099 0 2 0 [(13,7),(127,10),(191,6),(5503,11),(524287,26)]) else 
  if tag=4889 then some (quoteOffer s 776221 8708201 0 2 0 [(8191,34),(388111,12),(524287,34),(572311,31)]) else 
  if tag=12299 then some (quoteOffer s 776221 7938233 0 2 0 [(61,13),(2503,13),(8191,31),(524287,31),(572311,28)]) else 
  if tag=7342 then some (quoteOffer s 776221 31677361 0 2 0 [(8191,121),(524287,121),(572311,111)]) else none
private def state160 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,19861,31231]
private def pick160 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3774 then some (quoteOffer s 4194271 45710567 0 2 0 [(43,9),(127,12),(2503,7),(19861,18),(524287,11)]) else 
  if tag=600 then some (quoteOffer s 10168831 62828775 0 2 0 [(43,12),(127,16),(2503,9),(524287,15),(4194271,8)]) else 
  if tag=2662 then some (quoteOffer s 10168831 148612889 0 2 0 [(43,27),(127,39),(2503,20),(524287,36),(4194271,18)]) else none
private def state161 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231,131071,262111,524287,1048573]
private def state162 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231,131071,262111,524287,1271167]
private def pick162 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1814 then some (quoteOffer s 5085841 161375357 0 2 0 [(43,29),(127,30),(20023,18),(131071,13),(524287,39)]) else none
private def state163 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231,131071,262111]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=346 then some (quoteOffer s 1271167 11286109 0 2 0 [(127,7),(9931,12),(20023,18),(131071,11)]) else 
  if tag=2576 then some (quoteOffer s 5084671 524990977 0 2 0 [(43,98),(127,91),(262111,12),(524287,126),(4194271,63),(5084671,52)]) else none
private def state164 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231,131071,524287]
private def pick164 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2413 then some (quoteOffer s 1271167 9653007 0 4 0 [(127,12),(9931,19),(20023,31),(131071,19),(1048447,37)]) else 
  if tag=237 then some (quoteOffer s 1048573 19305477 0 2 0 [(127,12),(9931,61),(20023,31),(131071,19)]) else 
  if tag=2 then some (quoteOffer s 2096893 12538737 0 2 0 [(127,8),(9931,13),(20023,20),(131071,12)]) else 
  if tag=2554 then some (quoteOffer s 2096893 29485265 0 2 0 [(43,6),(127,18),(9931,29),(20023,47),(131071,29)]) else none
private def state165 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231,160183,262111]
private def state166 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931,20023,31231]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2216 then some (quoteOffer s 699007 5139251 0 2 0 [(127,5),(8191,20),(9931,17),(20023,9),(131071,5)]) else 
  if tag=4051 then some (quoteOffer s 524287 22880341 0 2 0 [(43,62),(127,70),(8191,88),(9931,72),(160183,72)]) else 
  if tag=1782 then some (quoteOffer s 524287 2828649 0 2 0 [(43,9),(127,9),(8191,11),(9931,9),(20023,5),(524287,11)]) else 
  if tag=286 then some (quoteOffer s 1048447 11104005 0 2 0 [(127,7),(9931,35),(160183,35),(524287,43)]) else 
  if tag=3662 then some (quoteOffer s 699007 11481217 0 2 0 [(8191,44),(9931,37),(20023,18),(131071,11)]) else 
  if tag=2662 then some (quoteOffer s 1048573 13019037 0 2 0 [(127,8),(9931,41),(160183,41),(1048447,25)]) else none
private def state167 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,9931]
private def pick167 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1949 then some (quoteOffer s 131071 1845061 524286 2 0 [(43,7),(61,16),(127,6),(8191,29),(9931,6),(20023,47)]) else none
private def state168 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,15493,16381,20023]
private def pick168 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=952 then some (quoteOffer s 1048573 15929685 0 2 0 [(13,15),(43,7),(191,12),(15493,33),(131071,16),(160183,50)]) else none
private def state169 : State := follow initial [11,31,43,61,79,127,157,191,313,2503,8191,16381,20023]
private def state170 : State := follow initial [11,31,43,61,79,127,157,191,313,2503]
private def pick170 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1480 then some (quoteOffer s 15493 100217 0 4 0 [(13,11),(43,11),(61,28),(191,11),(2503,41)]) else 
  if tag=1964 then some (quoteOffer s 131071 1124555 524286 2 0 [(43,5),(127,6),(191,6),(6343,5),(8191,18)]) else none
private def state171 : State := follow initial [11,31,43,61,79,127,157,191,313,3301,5503,8191,16381]
private def state172 : State := follow initial [11,31,43,61,79,127,157,191,313,3301,5503,8191]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3733 then some (quoteOffer s 131071 3166601 524286 2 0 [(61,26),(8191,49)]) else none
private def state173 : State := follow initial [11,31,43,61,79,127,157,191,313]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1128 then some (quoteOffer s 8191 120697 0 2 0 [(13,25),(43,6),(61,23),(127,9),(191,25),(313,13),(8191,30)]) else 
  if tag=2991 then some (quoteOffer s 16381 217845 131070 2 0 [(43,9),(61,33),(313,22),(3301,33)]) else 
  if tag=2396 then some (quoteOffer s 9931 173525 131070 2 0 [(13,9),(61,32),(127,14),(191,9),(313,18),(8191,43)]) else none
private def state174 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,249727,524287,1048447]
private def state175 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,249727,524287,1048573]
private def state176 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,249727]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2739 then some (quoteOffer s 1052287 19038869 0 2 0 [(127,19),(1663,28),(8221,24),(20023,30)]) else 
  if tag=2510 then some (quoteOffer s 2096893 26580765 0 4 0 [(127,25),(1663,63),(8221,51),(20023,83)]) else none
private def state177 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,262111,524287,1048573]
private def state178 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,262111,524287]
private def state179 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,263071,524287,1048447,2104567]
private def state180 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,263071,524287,1048447]
private def state181 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,263071,524287,1048573,2104567,5085841]
private def state182 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023,263071,524287]
private def state183 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,8221,20023]
private def pick183 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=31037 then some (quoteOffer s 524287 4344353 0 16 0 [(127,38),(1663,46),(1951,35),(8191,133),(8221,133),(20023,55)]) else 
  if tag=25515 then some (quoteOffer s 1052287 18024421 0 2 0 [(127,18),(1663,26),(1951,19),(8221,22),(20023,29)]) else 
  if tag=19445 then some (quoteOffer s 1048447 53862073 0 2 0 [(127,47),(1663,81),(1951,54),(20023,85),(263071,103)]) else 
  if tag=5248 then some (quoteOffer s 1048573 13190321 0 2 0 [(127,13),(1663,19),(1951,14),(8221,51),(20023,21)]) else 
  if tag=21239 then some (quoteOffer s 3405823 38949509 0 16 0 [(127,165),(1663,69),(1951,312),(8221,297),(20023,81)]) else 
  if tag=31649 then some (quoteOffer s 1052287 73833925 0 2 0 [(127,64),(1663,111),(1951,74),(20023,116)]) else 
  if tag=13439 then some (quoteOffer s 2104567 24512881 0 16 0 [(127,95),(1663,231),(1951,197),(20023,307),(263071,94)]) else 
  if tag=24868 then some (quoteOffer s 1052287 15983085 0 2 0 [(127,16),(1663,23),(1951,17),(8221,20),(20023,25),(1048447,31)]) else 
  if tag=31136 then some (quoteOffer s 1052287 7991339 0 2 0 [(127,8),(1663,12),(1951,9),(8221,10),(20023,13)]) else 
  if tag=13349 then some (quoteOffer s 2096893 10137733 0 2 0 [(1663,12),(1951,11),(8221,10),(20023,16)]) else 
  if tag=23515 then some (quoteOffer s 2562943 14995471 0 16 0 [(127,49),(1663,141),(1951,121),(20023,46),(263071,58)]) else 
  if tag=20921 then some (quoteOffer s 1689607 20256265 0 2 0 [(127,10),(1663,24),(1951,21),(20023,32),(524287,5),(1048447,39)]) else 
  if tag=8990 then some (quoteOffer s 1052287 10127805 0 2 0 [(127,9),(1663,16),(1951,11),(20023,16)]) else 
  if tag=16091 then some (quoteOffer s 2096893 27683973 0 2 0 [(127,14),(1663,33),(1951,28),(20023,44)]) else 
  if tag=53 then some (quoteOffer s 1689607 64881553 0 2 0 [(1951,65),(8221,62),(20023,102),(1048447,124)]) else 
  if tag=12322 then some (quoteOffer s 2088133 62496025 0 2 0 [(1663,74),(1951,63),(20023,98),(1048447,120)]) else 
  if tag=2883 then some (quoteOffer s 2096893 23420757 0 2 0 [(127,12),(1663,28),(1951,24),(8221,23),(20023,37)]) else 
  if tag=12933 then some (quoteOffer s 2562943 36701413 0 4 0 [(127,27),(1663,87),(1951,74),(263071,35)]) else 
  if tag=7057 then some (quoteOffer s 2562943 16950047 0 2 0 [(127,8),(1663,20),(1951,17),(20023,7)]) else none
private def state184 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951,2503,4111,8191,15607]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=214 then some (quoteOffer s 131071 5562133 524286 2 0 [(127,6),(1663,8),(8191,85),(15607,45),(20023,139)]) else 
  if tag=3958 then some (quoteOffer s 160183 1338791 524286 4 0 [(8191,41),(15607,22)]) else none
private def state185 : State := follow initial [11,31,43,61,79,127,157,257,313,1663,1951]
private def state186 : State := follow initial [11,31,43,61,79,127,157,257,313]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=800 then some (quoteOffer s 8191 38883 0 2 0 [(257,10),(1951,10),(2503,8),(3301,6),(8191,10)]) else 
  if tag=3644 then some (quoteOffer s 8191 92605 0 2 0 [(61,16),(127,9),(2503,19),(4111,46),(8191,23)]) else 
  if tag=726 then some (quoteOffer s 8191 82077 0 2 0 [(1951,22),(2503,17),(4111,40),(8191,21)]) else 
  if tag=2121 then some (quoteOffer s 15607 58693 0 2 0 [(2503,12),(3301,9),(4111,8),(8191,15)]) else 
  if tag=2356 then some (quoteOffer s 15607 135585 131070 4 0 [(2503,55),(3301,42),(4111,33),(8191,67)]) else none
private def state187 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,1663,40063,524287]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4071 then some (quoteOffer s 6479047 48572955 0 4 0 [(43,18),(127,33),(487,9),(1531,10),(1663,25),(524287,24)]) else none
private def state188 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,5503,50647,101293,131071,195967,524287]
private def state189 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,5503]
private def state190 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,15583,48991,71551,131071]
private def state191 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,15583,48991]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3285 then some (quoteOffer s 405157 1891749 524286 4 0 [(43,12),(127,11),(2503,9),(262111,29)]) else 
  if tag=2549 then some (quoteOffer s 524287 10341773 0 2 0 [(8191,40),(15583,21),(524287,40)]) else 
  if tag=3790 then some (quoteOffer s 524287 3306155 0 2 0 [(13,5),(43,12),(127,8),(2503,8),(8191,13),(15583,7),(524287,13)]) else 
  if tag=3563 then some (quoteOffer s 405157 3864293 524286 16 0 [(43,109),(127,69),(2503,72),(262111,236)]) else 
  if tag=939 then some (quoteOffer s 524287 9269609 0 2 0 [(13,7),(43,38),(127,21),(2503,22),(15583,19),(131071,9),(524287,36)]) else 
  if tag=2871 then some (quoteOffer s 524287 3689913 0 4 0 [(43,26),(127,17),(2503,18),(8191,29),(524287,29)]) else 
  if tag=2967 then some (quoteOffer s 699007 11600601 0 2 0 [(13,6),(43,28),(2503,27),(15583,24),(131071,12),(524287,45)]) else none
private def state192 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,16381,50647,101293,131071]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=15342 then some (quoteOffer s 4194271 78644555 0 16 0 [(16381,76),(524287,151),(699007,113),(4194271,76)]) else 
  if tag=20760 then some (quoteOffer s 4194271 122266033 0 2 0 [(43,22),(127,32),(2503,17),(16381,15),(524287,30),(810343,5),(4194271,15)]) else none
private def state193 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647,101293,262111]
private def pick193 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=541 then some (quoteOffer s 5085841 143620941 0 2 0 [(43,27),(127,25),(20023,16),(48991,23),(524287,35),(810343,6)]) else none
private def state194 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647,131071,160183,524287,1048447,2096893,16777183,25083391,67108351]
private def state195 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647,131071,160183,524287,1048447,2096893]
private def state196 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647,131071,160183,524287]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2116 then some (quoteOffer s 4194271 67026249 0 4 0 [(43,28),(127,21),(48991,22),(50647,16),(131071,9),(524287,32)]) else 
  if tag=3327 then some (quoteOffer s 4194271 451302421 0 4 0 [(43,218),(127,106),(8191,41),(48991,144),(50647,88),(524287,216),(1281463,23),(4194271,108)]) else none
private def state197 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647,131071]
private def pick197 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3852 then some (quoteOffer s 699007 5132561 0 2 0 [(8191,20),(20023,9),(131071,5),(524287,20)]) else 
  if tag=3100 then some (quoteOffer s 699007 11315789 0 2 0 [(8191,44),(20023,18),(131071,11),(524287,44)]) else 
  if tag=307 then some (quoteOffer s 16777183 89634385 0 2 0 [(20023,9),(48991,15),(699007,17),(4194271,11)]) else 
  if tag=2260 then some (quoteOffer s 4194271 163807409 0 2 0 [(43,37),(127,22),(48991,27),(50647,19),(4194271,20)]) else 
  if tag=818 then some (quoteOffer s 16777183 210509789 0 2 0 [(20023,21),(48991,34),(699007,38),(4194271,26)]) else none
private def state198 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991,50647]
private def pick198 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1584 then some (quoteOffer s 810343 38915281 0 2 0 [(43,7),(127,17),(8191,149),(20023,61),(48991,7),(524287,149)]) else 
  if tag=1907 then some (quoteOffer s 524287 23529541 0 2 0 [(43,68),(127,68),(8191,90),(160183,74),(524287,90)]) else none
private def state199 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,48991]
private def pick199 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3685 then some (quoteOffer s 202591 1358483 524286 2 0 [(8191,21)]) else 
  if tag=3687 then some (quoteOffer s 160183 2335301 524286 16 0 [(13,185),(43,54),(127,54),(487,185),(8191,286),(160183,59)]) else 
  if tag=2360 then some (quoteOffer s 202591 10343953 524286 2 0 [(13,27),(43,30),(127,30),(487,25),(8191,158),(131071,10),(160183,33)]) else 
  if tag=1007 then some (quoteOffer s 202591 1468867 524286 2 0 [(43,5),(127,5),(8191,23)]) else 
  if tag=3244 then some (quoteOffer s 262111 1970875 524286 2 0 [(43,6),(127,6),(8191,8),(160183,7)]) else 
  if tag=322 then some (quoteOffer s 524287 10930593 0 2 0 [(8191,42),(131071,11),(160183,35),(524287,42)]) else none
private def state200 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,50647,101293,131071,160183,195967,262111,524221,524287]
private def state201 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,50647,101293,131071,160183,195967,262111]
private def state202 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,50647,101293,131071,160183]
private def pick202 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1611 then some (quoteOffer s 524287 2571939 0 2 0 [(43,8),(127,8),(8191,10),(101293,13),(160183,9)]) else 
  if tag=1561 then some (quoteOffer s 699007 8094985 0 2 0 [(8191,31),(101293,40),(131071,8),(160183,26)]) else 
  if tag=3063 then some (quoteOffer s 524287 19851289 0 2 0 [(43,57),(127,57),(1531,26),(8191,76),(101293,98),(131071,19),(160183,62),(524287,76)]) else 
  if tag=285 then some (quoteOffer s 810343 11449733 0 2 0 [(8191,44),(131071,11),(160183,36),(524287,44)]) else 
  if tag=1150 then some (quoteOffer s 699007 8574713 0 2 0 [(8191,33),(101293,43),(131071,9),(160183,27)]) else 
  if tag=4043 then some (quoteOffer s 699007 9667945 0 2 0 [(1531,13),(101293,48),(131071,10),(160183,31),(524287,37)]) else 
  if tag=2983 then some (quoteOffer s 810343 43754797 0 2 0 [(1531,56),(131071,42),(160183,137),(524287,167),(699007,8)]) else none
private def state203 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191,20023,50647,101293]
private def pick203 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15730 then some (quoteOffer s 262111 1778661 524286 2 0 [(43,6),(127,6),(8191,7),(101293,9)]) else 
  if tag=3592 then some (quoteOffer s 195967 2811157 524286 2 0 [(43,9),(127,9),(8191,43),(20023,5),(101293,14)]) else 
  if tag=6494 then some (quoteOffer s 524221 1796603 524286 2 0 [(43,6),(127,6),(101293,9),(160183,6)]) else 
  if tag=2021 then some (quoteOffer s 524287 3023471 0 2 0 [(43,9),(127,9),(8191,12),(20023,5),(101293,15),(524287,12)]) else 
  if tag=5356 then some (quoteOffer s 524287 2462987 0 2 0 [(43,8),(127,8),(8191,10),(101293,13),(160183,8),(524287,10)]) else 
  if tag=8135 then some (quoteOffer s 524221 4024181 524286 4 0 [(43,24),(127,24),(1531,11),(101293,40),(160183,26)]) else 
  if tag=14816 then some (quoteOffer s 524287 6665877 0 2 0 [(43,20),(127,20),(101293,33),(160183,21),(524287,26)]) else none
private def state204 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,2503,8191]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2471 then some (quoteOffer s 131071 626257 524286 2 0 [(13,7),(487,7),(1531,13),(8191,10),(20023,16)]) else 
  if tag=632 then some (quoteOffer s 131071 2185741 524286 16 0 [(1531,357),(8191,267),(15583,36)]) else 
  if tag=633 then some (quoteOffer s 131071 2245489 524286 16 0 [(13,87),(43,57),(127,47),(1531,367),(2503,42),(8191,275),(15583,91)]) else 
  if tag=2156 then some (quoteOffer s 131071 1032183 524286 2 0 [(13,11),(487,11),(1531,22)]) else 
  if tag=581 then some (quoteOffer s 195967 1908593 524286 4 0 [(43,12),(127,11),(2503,9),(101293,19)]) else 
  if tag=638 then some (quoteOffer s 202591 2180819 524286 2 0 [(13,6),(43,7),(127,6),(487,6),(2503,6)]) else 
  if tag=544 then some (quoteOffer s 160183 7173229 524286 2 0 [(43,21),(127,21),(1531,147),(8191,110),(20023,12),(131071,7)]) else 
  if tag=3270 then some (quoteOffer s 160183 2031841 524286 4 0 [(43,12),(127,12),(1531,83),(8191,63),(160183,13)]) else 
  if tag=45 then some (quoteOffer s 160183 1003341 524286 4 0 [(1531,41),(8191,31)]) else 
  if tag=636 then some (quoteOffer s 160183 1834317 524286 2 0 [(13,19),(43,6),(127,6),(487,19),(1531,38),(8191,28),(160183,6)]) else 
  if tag=3675 then some (quoteOffer s 195967 1508213 524286 16 0 [(43,35),(127,35),(8191,185),(160183,38)]) else 
  if tag=3022 then some (quoteOffer s 524287 7379961 0 2 0 [(43,28),(127,15),(2503,18),(101293,37),(524287,29)]) else none
private def state205 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,107671,524287]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1504 then some (quoteOffer s 1048573 7621113 0 2 0 [(13,5),(127,10),(487,5),(6121,10),(107671,9),(1048447,15)]) else 
  if tag=427 then some (quoteOffer s 1048573 19097901 0 16 0 [(13,95),(127,189),(487,95),(6121,205),(107671,178),(1048447,292)]) else none
private def state206 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,107671]
private def pick206 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2421 then some (quoteOffer s 783487 4218941 0 2 0 [(13,11),(127,6),(487,11),(6121,6),(8191,17),(107671,5)]) else none
private def state207 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,202591,524287,1048447,1722751]
private def state208 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,202591,524287,1048447]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=736 then some (quoteOffer s 4194271 54760047 0 2 0 [(43,10),(127,10),(6121,18),(524287,14),(4194271,7)]) else none
private def state209 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,202591,524287]
private def state210 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,202591]
private def state211 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,318007,524287,4194271]
private def pick211 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3821 then some (quoteOffer s 16777183 582080401 0 2 0 [(13,22),(43,14),(6121,9),(262111,13),(318007,15),(4194271,70)]) else 
  if tag=2435 then some (quoteOffer s 33554167 1027837633 0 2 0 [(13,38),(43,25),(6121,16),(262111,22),(318007,26),(4194271,5)]) else none
private def state212 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,318007]
private def state213 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,349933]
private def state214 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,699007,12535807]
private def state215 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,699007]
private def pick215 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3158 then some (quoteOffer s 22368223 652298453 0 2 0 [(13,46),(313,34),(6121,9),(131071,39),(699007,8)]) else 
  if tag=1998 then some (quoteOffer s 1744817023 17983249013 2147483646 2 0 [(313,8),(487,8),(6121,23),(22368223,26)]) else none
private def state216 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,783487,4194271,11184127]
private def state217 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,783487,4194271,16777183,33554167,164102143]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3556 then some (quoteOffer s 2147483647 17042569233 0 2 0 [(13,10),(43,8),(127,17),(783487,5),(164102143,7)]) else 
  if tag=4049 then some (quoteOffer s 2147483647 22683140831 0 2 0 [(13,14),(43,10),(127,23),(487,5),(783487,6),(33554167,6),(164102143,8)]) else 
  if tag=3976 then some (quoteOffer s 92341796863 2981996162373 0 4 0 [(43,33),(487,117),(524221,87),(16777183,33),(164102143,34)]) else none
private def state218 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,783487,4194271,16777183,33554167]
private def pick218 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1027 then some (quoteOffer s 865599487 5071732781 2147483646 2 0 [(13,6),(43,5),(127,6),(313,8),(487,5),(524221,8),(16777183,6),(33554167,19)]) else 
  if tag=2848 then some (quoteOffer s 865599487 12484222505 2147483646 2 0 [(13,15),(127,16),(524221,8),(16777183,15),(33554167,47)]) else 
  if tag=543 then some (quoteOffer s 865599487 5955019785 2147483646 16 0 [(13,55),(127,45),(16777183,55),(33554167,178)]) else 
  if tag=849 then some (quoteOffer s 865599487 32586028165 2147483646 4 0 [(13,85),(43,28),(127,88),(313,94),(524221,106),(16777183,65),(33554167,243)]) else 
  if tag=549 then some (quoteOffer s 1073733343 7062046995 2147483646 2 0 [(13,9),(127,8),(524221,6),(16777183,9)]) else none
private def state219 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,783487,4194271]
private def pick219 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1553 then some (quoteOffer s 38717473 448600349 0 2 0 [(13,18),(43,8),(127,8),(313,11),(487,8),(783487,5)]) else 
  if tag=1151 then some (quoteOffer s 38717473 3866415697 2147483646 16 0 [(13,1286),(43,493),(127,463),(313,754),(487,499),(524221,105),(524287,151),(783487,233),(33554167,116)]) else none
private def state220 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,783487]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1214 then some (quoteOffer s 13631383 130756551 0 16 0 [(13,64),(127,50),(313,62),(487,37),(131071,77),(524287,250)]) else 
  if tag=3479 then some (quoteOffer s 536866807 3580930705 2147483646 2 0 [(127,9),(3241471,9),(328203661,22)]) else 
  if tag=2442 then some (quoteOffer s 536866807 26371716997 2147483646 2 0 [(127,81),(524221,14),(783487,7),(3241471,48),(328203661,161)]) else none
private def state221 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,810367,4194271,12535807,16777183]
private def state222 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,810367,4194271]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3178 then some (quoteOffer s 398011903 12587489073 2147483646 2 0 [(127,16),(6121,16),(524221,8),(33554167,47)]) else none
private def state223 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1554733,67108351,2147477503,2147483647]
private def state224 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1554733,67108351]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2935 then some (quoteOffer s 4994859007 37281625287 0 2 0 [(13,11),(43,11),(313,11),(487,5),(1048573,5),(1554733,11)]) else none
private def state225 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1554733,109051903,164102143]
private def state226 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1554733]
private def pick226 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2894 then some (quoteOffer s 510591253 5878683801 2147483646 2 0 [(43,6),(313,9),(487,6),(131071,6),(524221,9),(1048573,11),(1554733,6)]) else 
  if tag=3518 then some (quoteOffer s 510591253 16476346393 2147483646 4 0 [(13,25),(43,15),(487,30),(131071,36),(1048573,62),(164102143,13)]) else none
private def state227 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1722751,13631383]
private def pick227 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2146 then some (quoteOffer s 1744817023 6736094379 2147483646 4 0 [(127,15),(6121,17),(524221,11),(1048573,26)]) else 
  if tag=8591 then some (quoteOffer s 1744817023 13478277533 2147483646 2 0 [(127,17),(6121,17),(524221,9),(1048573,26)]) else 
  if tag=13429 then some (quoteOffer s 1744817023 15090488933 2147483646 16 0 [(127,154),(6121,151),(524221,73),(1048573,225)]) else none
private def state228 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1722751,13782007,436206367]
private def state229 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1722751,13782007,441024223]
private def pick229 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1899 then some (quoteOffer s 2147483647 12891929691 0 2 0 [(13,8),(127,13),(6121,17),(131071,8)]) else 
  if tag=1774 then some (quoteOffer s 2147483647 14928789951 0 2 0 [(13,9),(127,15),(6121,19),(131071,9)]) else none
private def state230 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,1722751,13782007]
private def pick230 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2956 then some (quoteOffer s 1433328727 13016387933 2147483646 4 0 [(13,15),(127,33),(487,29),(6121,40),(131071,29),(524221,17),(1048573,49)]) else 
  if tag=3994 then some (quoteOffer s 2147477503 17193682649 2147483646 2 0 [(13,11),(127,17),(6121,22),(131071,10)]) else 
  if tag=24 then some (quoteOffer s 1526234623 14426459225 2147483646 2 0 [(487,15),(6121,18),(131071,15),(1048573,27)]) else 
  if tag=1533 then some (quoteOffer s 1526234623 39644508697 2147483646 2 0 [(127,54),(487,37),(6121,50),(131071,41),(524221,21),(1048573,74)]) else 
  if tag=3985 then some (quoteOffer s 2147483647 12284028893 0 2 0 [(13,8),(127,12),(6121,16),(131071,8)]) else none
private def state231 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1048573,3241471,4194271,12535807,33554167]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=3268 then some (quoteOffer s 2147483647 19916321189 0 2 0 [(43,6),(127,19),(313,6),(12535807,13),(33554167,5)]) else 
  if tag=7208 then some (quoteOffer s 2147483647 25235424659 0 2 0 [(43,8),(127,24),(313,8),(12535807,16),(33554167,6)]) else none
private def state232 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287,1554733,1722751]
private def state233 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221,524287]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=5751 then some (quoteOffer s 12535807 105585549 0 4 0 [(127,11),(131071,15),(524287,51),(810367,33)]) else 
  if tag=1169 then some (quoteOffer s 4579327 133501017 0 2 0 [(13,19),(43,23),(127,26),(313,8),(487,5),(6121,43),(131071,21)]) else 
  if tag=13951 then some (quoteOffer s 3445501 232472425 0 2 0 [(13,29),(127,10),(6121,75),(131071,222),(524287,56),(1722751,68)]) else 
  if tag=7403 then some (quoteOffer s 11184127 104574985 0 4 0 [(13,13),(313,13),(6121,67),(4194271,25)]) else 
  if tag=14924 then some (quoteOffer s 12535807 120722527 0 2 0 [(13,8),(313,8),(4194271,15),(11184127,22)]) else 
  if tag=13153 then some (quoteOffer s 12535807 318006905 0 2 0 [(13,22),(313,18),(4194271,38),(11184127,57)]) else none
private def state234 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524221]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=61 then some (quoteOffer s 3445501 58784721 0 4 0 [(6121,38),(131071,113),(1620733,37),(1722751,35)]) else none
private def state235 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524287,699007,810367,1620733]
private def state236 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524287,783487,810367,1048573,25931743,67108351]
private def state237 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524287,783487,810367]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1821 then some (quoteOffer s 4194271 502771093 0 2 0 [(127,18),(131071,44),(524287,120),(810367,78),(1722751,146)]) else none
private def state238 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524287,810367,1048573]
private def pick238 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=998 then some (quoteOffer s 4194271 55885519 0 2 0 [(43,10),(127,10),(6121,18),(1620733,18)]) else 
  if tag=4088 then some (quoteOffer s 4194271 140114225 0 16 0 [(6121,358),(810367,173),(1722751,326),(4194271,134)]) else none
private def state239 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,262111,524287]
private def pick239 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11946 then some (quoteOffer s 1554733 12498467 0 2 0 [(13,9),(43,16),(313,14),(487,7),(131071,12)]) else 
  if tag=54 then some (quoteOffer s 4194271 33059115 0 2 0 [(6121,11),(524287,8),(1620733,11),(1722751,10)]) else 
  if tag=2715 then some (quoteOffer s 4194271 69556333 0 2 0 [(13,5),(313,5),(524287,17),(699007,13),(4194271,9)]) else 
  if tag=5387 then some (quoteOffer s 4194271 116616197 0 2 0 [(6121,38),(524287,28),(699007,21),(810367,18),(4194271,14)]) else 
  if tag=6928 then some (quoteOffer s 4194271 42326141 0 4 0 [(6121,28),(524287,21),(1620733,27),(1722751,25),(4194271,11)]) else 
  if tag=4966 then some (quoteOffer s 4194271 385504369 0 2 0 [(6121,124),(524287,92),(1620733,119),(4194271,46)]) else none
private def state240 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,318007,524287,783487]
private def state241 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,318007,524287,810367,1048447,1048573]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2690 then some (quoteOffer s 2147483647 87713594633 0 2 0 [(43,11),(1048447,41),(12535807,55),(162819583,17)]) else none
private def state242 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,524287,699007]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3217 then some (quoteOffer s 810367 13547865 0 2 0 [(13,11),(487,9),(6121,5),(8191,54),(131071,13),(524287,52)]) else none
private def state243 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071,524287]
private def pick243 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3089 then some (quoteOffer s 1048447 5998163 0 2 0 [(43,7),(127,8),(313,7),(6121,8),(131071,6),(524287,23)]) else 
  if tag=1523 then some (quoteOffer s 783487 12915137 0 4 0 [(6121,9),(8191,99),(131071,25),(524287,99),(567943,23)]) else 
  if tag=443 then some (quoteOffer s 1048447 7261631 0 2 0 [(13,5),(43,9),(313,9),(487,5),(131071,7),(524287,28)]) else 
  if tag=1045 then some (quoteOffer s 1048573 6894611 0 2 0 [(13,5),(43,9),(127,9),(313,9),(487,5),(6121,9),(131071,7),(1048447,14)]) else 
  if tag=660 then some (quoteOffer s 1048573 8618227 0 2 0 [(13,6),(43,11),(313,11),(487,6),(131071,9),(1048447,17)]) else 
  if tag=1 then some (quoteOffer s 1554733 7770317 0 16 0 [(43,73),(313,73),(131071,60),(810367,154),(1048447,119)]) else 
  if tag=2653 then some (quoteOffer s 1048573 15540289 0 2 0 [(43,19),(127,20),(313,19),(6121,21),(131071,15),(810367,39)]) else 
  if tag=1290 then some (quoteOffer s 1048573 8105931 0 4 0 [(13,11),(43,19),(127,21),(313,19),(487,11),(6121,21),(131071,16),(1048447,31)]) else 
  if tag=1724 then some (quoteOffer s 1620733 10332029 0 2 0 [(43,12),(313,12),(131071,10),(1048447,20)]) else 
  if tag=1461 then some (quoteOffer s 1048573 21195693 0 2 0 [(13,16),(43,28),(313,22),(487,11),(131071,21),(1048447,41)]) else 
  if tag=765 then some (quoteOffer s 1554733 57222925 0 16 0 [(43,557),(127,82),(313,507),(6121,147),(131071,437),(810367,1130),(1048447,874)]) else 
  if tag=3486 then some (quoteOffer s 1554733 15983657 0 2 0 [(43,19),(313,19),(131071,16),(810367,40),(1048447,31)]) else 
  if tag=914 then some (quoteOffer s 1620733 82254205 0 2 0 [(43,101),(127,15),(313,91),(131071,79),(810367,13),(1048447,157)]) else 
  if tag=4033 then some (quoteOffer s 1620733 24581693 0 2 0 [(43,29),(127,5),(313,29),(131071,24),(524287,6),(1048447,47),(1620733,8)]) else 
  if tag=2247 then some (quoteOffer s 1620733 20276385 0 2 0 [(43,24),(313,24),(131071,20),(1048447,39)]) else 
  if tag=3464 then some (quoteOffer s 1620733 73621477 0 2 0 [(43,86),(313,86),(131071,71),(1048447,141),(1620733,23)]) else none
private def state244 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191,131071]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=863 then some (quoteOffer s 783487 4327641 0 2 0 [(13,11),(43,6),(127,6),(313,6),(487,11),(6121,6),(8191,17),(131071,5)]) else 
  if tag=298 then some (quoteOffer s 783487 11806453 0 2 0 [(13,31),(43,6),(487,28),(8191,47),(131071,12)]) else 
  if tag=329 then some (quoteOffer s 699007 27648613 0 4 0 [(13,141),(487,133),(6121,283),(8191,219),(131071,53),(699007,10)]) else 
  if tag=2053 then some (quoteOffer s 783487 5020975 0 2 0 [(13,13),(43,6),(313,6),(487,13),(8191,20),(131071,5)]) else 
  if tag=2127 then some (quoteOffer s 810367 7465749 0 2 0 [(13,6),(487,5),(8191,30),(131071,8)]) else 
  if tag=2552 then some (quoteOffer s 1048573 12356235 0 2 0 [(13,9),(43,6),(487,7),(131071,12),(1048447,24)]) else none
private def state245 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,8191]
private def pick245 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3350 then some (quoteOffer s 524287 2672919 0 2 0 [(13,7),(43,8),(127,8),(487,7),(6121,14),(8191,11),(524287,11)]) else 
  if tag=3148 then some (quoteOffer s 699007 3589613 0 16 0 [(43,34),(127,37),(313,34),(6121,147),(8191,110),(524287,110)]) else 
  if tag=1265 then some (quoteOffer s 524287 3228829 0 2 0 [(13,8),(43,10),(127,10),(487,8),(6121,17)]) else 
  if tag=560 then some (quoteOffer s 699007 3587511 0 2 0 [(13,9),(43,5),(127,5),(313,5),(487,9),(6121,19),(524287,14)]) else 
  if tag=1503 then some (quoteOffer s 524287 3045589 0 2 0 [(13,8),(487,8),(6121,16),(8191,12),(524287,12)]) else 
  if tag=3724 then some (quoteOffer s 524287 27889201 0 2 0 [(6121,143),(8191,107),(524287,107)]) else 
  if tag=1521 then some (quoteOffer s 699007 25967773 0 2 0 [(13,68),(43,34),(127,32),(313,27),(487,61),(6121,133),(524287,100)]) else 
  if tag=1679 then some (quoteOffer s 699007 3704005 0 16 0 [(13,74),(487,74),(6121,152),(524287,114)]) else none
private def state246 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241,24481,131071]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=214 then some (quoteOffer s 699007 11633249 0 2 0 [(13,30),(43,15),(313,13),(487,29),(131071,12),(524287,45)]) else none
private def state247 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241,40063,50647,131071,391711,524287]
private def state248 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241,40063,50647,131071]
private def state249 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241,40063,50647]
private def state250 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241,50647]
private def pick250 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=940 then some (quoteOffer s 318007 3197673 524286 2 0 [(43,10),(127,10),(12241,33),(101293,16)]) else 
  if tag=2511 then some (quoteOffer s 318007 9958477 524286 2 0 [(12241,102),(101293,50),(131071,10)]) else none
private def state251 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061,6121,12241]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=484 then some (quoteOffer s 202591 1459223 524286 2 0 [(43,5),(127,5),(12241,15)]) else 
  if tag=2136 then some (quoteOffer s 202591 1621505 524286 2 0 [(43,5),(127,5),(12241,17)]) else none
private def state252 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3061]
private def state253 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,5503,15583]
private def state254 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,5503]
private def state255 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,8191,15583,16381,26407,40063,131071,195967,524287]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1957 then some (quoteOffer s 5128063 707898301 0 2 0 [(43,64),(16381,85),(26407,249),(131071,43),(195967,19)]) else 
  if tag=760 then some (quoteOffer s 4194271 75880641 0 2 0 [(43,8),(16381,10),(26407,26),(40063,60),(524287,19),(4194271,10)]) else 
  if tag=1349 then some (quoteOffer s 5128063 144681141 0 2 0 [(43,13),(16381,18),(26407,52),(195967,5),(524287,35),(4194271,18)]) else 
  if tag=3905 then some (quoteOffer s 5128063 67074133 0 2 0 [(43,7),(16381,8),(26407,23),(524287,16)]) else none
private def state256 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,8191,15583,16381,26407,48991,107671,131071,524287]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1452 then some (quoteOffer s 4194271 154951741 0 2 0 [(16381,19),(26407,46),(48991,25),(4194271,19)]) else 
  if tag=3840 then some (quoteOffer s 4194271 57438849 0 2 0 [(16381,7),(26407,17),(48991,10),(524287,14),(4194271,7)]) else none
private def state257 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,8191,15583,16381,26407]
private def pick257 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=752 then some (quoteOffer s 524287 22499625 0 2 0 [(43,19),(15583,46),(26407,22),(40063,18),(131071,22)]) else 
  if tag=2097 then some (quoteOffer s 524287 6254327 0 2 0 [(43,6),(1531,8),(15583,13),(26407,6),(40063,5),(131071,6),(524287,24)]) else 
  if tag=2743 then some (quoteOffer s 1048573 68923621 0 2 0 [(1531,88),(15583,139),(16381,9),(107671,81),(131071,66),(524287,17)]) else none
private def state258 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531,3301,8191]
private def state259 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1531]
private def pick259 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=494 then some (quoteOffer s 15583 110733 0 256 0 [(13,560),(313,1416),(487,560),(1531,1158),(8191,3462)]) else 
  if tag=2612 then some (quoteOffer s 1689607 11253717 0 2 0 [(43,6),(1531,15),(1663,15),(40063,9)]) else 
  if tag=274 then some (quoteOffer s 699007 6563577 0 16 0 [(43,61),(127,48),(313,61),(1663,77),(524287,201)]) else 
  if tag=807 then some (quoteOffer s 1048573 24631945 0 2 0 [(127,19),(487,6),(1663,40),(107671,29),(131071,24)]) else none
private def state260 : State := follow initial [11,31,43,61,79,127,157,313,383,487,1663,2503,8191]
private def pick260 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3220 then some (quoteOffer s 131071 2061357 524286 2 0 [(43,6),(127,6),(8191,32),(15583,5),(20023,52)]) else 
  if tag=3018 then some (quoteOffer s 160183 1465241 524286 2 0 [(43,5),(127,5),(8191,23)]) else 
  if tag=1129 then some (quoteOffer s 160183 1279779 524286 2 0 [(43,10),(383,10),(8191,20)]) else none
private def state261 : State := follow initial [11,31,43,61,79,127,157,313,383,487,2503,3301]
private def state262 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,20023,499423]
private def state263 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,20023,524287]
private def state264 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,24481,131071,499423,524287,571903,4194271,10172191]
private def state265 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,24481,131071,499423,524287,571903]
private def pick265 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=16882 then some (quoteOffer s 16777183 314240277 0 2 0 [(127,10),(2503,16),(16381,38),(24481,7),(499423,20),(571903,18),(4194271,38)]) else 
  if tag=25896 then some (quoteOffer s 33554167 228831623 0 2 0 [(127,7),(2503,12),(16381,7),(499423,15),(571903,13)]) else 
  if tag=24237 then some (quoteOffer s 33548287 1230911173 0 2 0 [(127,44),(2503,61),(16381,31),(24481,25),(499423,78),(571903,68),(4194271,147)]) else 
  if tag=9537 then some (quoteOffer s 12534271 228633725 0 2 0 [(16381,28),(131071,14),(499423,15),(524287,55),(571903,13)]) else 
  if tag=18431 then some (quoteOffer s 33554167 275874931 0 2 0 [(2503,14),(499423,18),(571903,16)]) else 
  if tag=4061 then some (quoteOffer s 33554167 551729985 0 2 0 [(127,19),(2503,27),(16381,15),(499423,35),(571903,31)]) else 
  if tag=8308 then some (quoteOffer s 33548287 1453050673 0 16 0 [(127,161),(2503,567),(24481,232),(499423,728),(571903,636),(4194271,1386)]) else 
  if tag=20121 then some (quoteOffer s 33554167 694500589 0 2 0 [(127,10),(2503,34),(499423,44),(571903,38)]) else none
private def state266 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,24481,131071,499423,524287,1048573,1134871,4194271,12534271]
private def state267 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,16381,24481]
private def state268 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,20023,24481,131071,160183,262111,499423,524221]
private def state269 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,20023,24481,131071,160183,262111]
private def state270 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607,20023,24481,131071]
private def pick270 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2557 then some (quoteOffer s 499423 4172897 524286 2 0 [(127,8),(1117,30),(8191,16),(20023,7)]) else 
  if tag=1421 then some (quoteOffer s 524287 3269323 0 4 0 [(127,12),(1117,46),(8191,25),(160183,21)]) else 
  if tag=2999 then some (quoteOffer s 524287 23975581 0 2 0 [(127,43),(1117,168),(8191,92),(24481,8),(131071,23),(160183,75)]) else 
  if tag=3967 then some (quoteOffer s 571903 8787225 0 2 0 [(127,16),(1117,16),(8191,34),(131071,9),(160183,28),(524287,34)]) else 
  if tag=1580 then some (quoteOffer s 571903 10876077 0 2 0 [(8191,42),(131071,11),(160183,34),(524287,42)]) else 
  if tag=627 then some (quoteOffer s 1048573 46203793 0 2 0 [(127,82),(1117,82),(24481,15),(131071,45),(160183,145),(1048447,89)]) else none
private def state271 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241,15607]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=70 then some (quoteOffer s 160183 7715977 524286 2 0 [(127,14),(1117,54),(8191,118),(15607,62),(20023,13)]) else 
  if tag=2083 then some (quoteOffer s 499423 1716669 524286 4 0 [(1117,25),(8191,14),(160183,11)]) else 
  if tag=764 then some (quoteOffer s 499423 3846505 524286 16 0 [(127,55),(1117,216),(8191,118),(160183,97)]) else none
private def state272 : State := follow initial [11,31,43,61,79,127,157,313,383,1117,1531,1951,2503,3061,6121,8191,12241]
private def state273 : State := follow initial [11,31,43,61,79,127,157,313,383,1531,1663,1951]
private def pick273 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=373 then some (quoteOffer s 5503 51645 8190 2 0 [(313,6),(1951,14),(3061,34)]) else 
  if tag=2026 then some (quoteOffer s 5503 181525 8190 2 0 [(313,19),(1951,47),(3061,119)]) else 
  if tag=2555 then some (quoteOffer s 8191 47269 0 2 0 [(1951,13),(2503,10),(6121,16)]) else 
  if tag=710 then some (quoteOffer s 8191 129193 0 2 0 [(1951,34),(2503,26),(6121,43)]) else 
  if tag=496 then some (quoteOffer s 12241 64867 0 2 0 [(1951,17),(2503,13),(8191,16)]) else none
private def state274 : State := follow initial [11,31,43,61,79,127,157,313,383]
private def pick274 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1680 then some (quoteOffer s 2503 11957 8190 2 0 [(13,8),(43,9),(127,8),(1531,16)]) else 
  if tag=2414 then some (quoteOffer s 2503 15409 8190 4 0 [(43,23),(1531,41)]) else 
  if tag=2549 then some (quoteOffer s 3061 158689 8190 16 0 [(61,230),(127,99),(2503,254),(3061,830)]) else 
  if tag=143 then some (quoteOffer s 3301 133273 8190 16 0 [(43,776),(1951,274),(2503,214),(3061,697)]) else 
  if tag=1348 then some (quoteOffer s 5503 147613 8190 4 0 [(1951,76),(2503,59),(3061,193),(3301,45)]) else 
  if tag=323 then some (quoteOffer s 5503 54673 8190 2 0 [(61,9),(127,6),(2503,11),(3061,36)]) else 
  if tag=1808 then some (quoteOffer s 8191 48439 0 2 0 [(313,5),(1951,13),(6121,16),(8191,12)]) else 
  if tag=1915 then some (quoteOffer s 8191 95317 0 2 0 [(1951,25),(2503,20),(3301,15),(6121,32),(8191,24)]) else none
private def state275 : State := follow initial [11,31,43,61,79,127,157]
private def pick275 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2997 then some (quoteOffer s 1031 5405 0 2 8 [(13,14),(43,6),(61,12),(127,7),(313,9)]) else 
  if tag=895 then some (quoteOffer s 487 4923 0 2 0 [(13,13),(43,5),(61,11),(383,13)]) else 
  if tag=3970 then some (quoteOffer s 487 4539 0 4 31 [(13,23),(43,17),(127,18),(157,14)]) else 
  if tag=2007 then some (quoteOffer s 487 14349 8190 16 0 [(13,303),(43,110),(127,70),(157,92),(383,301)]) else 
  if tag=3723 then some (quoteOffer s 131071 2004005 524286 2 0 [(43,6),(127,6),(8191,31),(15583,5),(20023,51)]) else none
private def state276 : State := follow initial [11,31,43]
private def pick276 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1782 then some (quoteOffer s 127 723 0 2 16 [(79,19)]) else 
  if tag=2284 then some (quoteOffer s 157 2433 0 2 52 [(13,6),(43,9),(61,21),(79,16)]) else 
  if tag=874 then some (quoteOffer s 127 1159 0 2 25 [(5,6),(43,5),(61,10)]) else 
  if tag=3558 then some (quoteOffer s 383 2085 0 2 6 [(13,6),(43,5),(61,18),(79,14),(127,6)]) else none
private def state277 : State := follow initial [11]
private def pick277 (s : State) : Option Offer :=
  let tag := s.den%8191
  if tag=6290 then some (quoteOffer s 127 621 0 2 15 [(11,6),(61,6),(79,16)]) else 
  if tag=4303 then some (quoteOffer s 127 5089 0 2 123 [(13,22),(11,35),(61,42),(79,131),(127,11)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state245,state186,state49,state167,state258,state189,state52,state254,state261,state156] := by
  have checked38 : impossible state38 := replay [] True.intro (fun _ => none) state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state38,state39] ⟨checked38,checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state41] ⟨checked41,True.intro⟩ pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [] True.intro (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state43] ⟨checked43,True.intro⟩ pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state42,state44] ⟨checked42,checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro (fun _ => none) state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state46] ⟨checked46,True.intro⟩ pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state40,state45,state47] ⟨checked40,checked45,checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state48] ⟨checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ (fun _ => none) state52 (by decide +kernel)
  have checked156 : impossible state156 := replay [] True.intro (fun _ => none) state156 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro pick160 state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro (fun _ => none) state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state161,state162] ⟨checked161,checked162,True.intro⟩ pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro pick164 state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [state163,state164,state165] ⟨checked163,checked164,checked165,True.intro⟩ pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state160,state166] ⟨checked160,checked166,True.intro⟩ pick167 state167 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro (fun _ => none) state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro (fun _ => none) state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state174,state175] ⟨checked174,checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state177] ⟨checked177,True.intro⟩ (fun _ => none) state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [] True.intro (fun _ => none) state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [] True.intro (fun _ => none) state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state180,state181] ⟨checked180,checked181,True.intro⟩ (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [state176,state178,state182] ⟨checked176,checked178,checked182,True.intro⟩ pick183 state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state183,state184] ⟨checked183,checked184,True.intro⟩ (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state185] ⟨checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro (fun _ => none) state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ (fun _ => none) state189 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state205] ⟨checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro (fun _ => none) state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [state208] ⟨checked208,True.intro⟩ (fun _ => none) state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state209] ⟨checked209,True.intro⟩ (fun _ => none) state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [state211] ⟨checked211,True.intro⟩ (fun _ => none) state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [] True.intro (fun _ => none) state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro (fun _ => none) state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state214] ⟨checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [state217] ⟨checked217,True.intro⟩ pick218 state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state216,state218] ⟨checked216,checked218,True.intro⟩ pick219 state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state219] ⟨checked219,True.intro⟩ pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro (fun _ => none) state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [state221] ⟨checked221,True.intro⟩ pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro (fun _ => none) state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state223] ⟨checked223,True.intro⟩ pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [] True.intro (fun _ => none) state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [state224,state225] ⟨checked224,checked225,True.intro⟩ pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro pick227 state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro pick229 state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [state228,state229] ⟨checked228,checked229,True.intro⟩ pick230 state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state215,state220,state222,state226,state227,state230,state231,state232] ⟨checked215,checked220,checked222,checked226,checked227,checked230,checked231,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [state233] ⟨checked233,True.intro⟩ pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro (fun _ => none) state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [] True.intro (fun _ => none) state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state236] ⟨checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [state235,state237,state238] ⟨checked235,checked237,checked238,True.intro⟩ pick239 state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro (fun _ => none) state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [] True.intro pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [state242] ⟨checked242,True.intro⟩ pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state210,state212,state213,state234,state239,state240,state241,state243] ⟨checked210,checked212,checked213,checked234,checked239,checked240,checked241,checked243,True.intro⟩ pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state206,state244] ⟨checked206,checked244,True.intro⟩ pick245 state245 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro (fun _ => none) state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [state253] ⟨checked253,True.intro⟩ (fun _ => none) state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [] True.intro pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [] True.intro pick256 state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [state255,state256] ⟨checked255,checked256,True.intro⟩ pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [state257] ⟨checked257,True.intro⟩ (fun _ => none) state258 (by decide +kernel)
  have checked261 : impossible state261 := replay [] True.intro (fun _ => none) state261 (by decide +kernel)
  exact ⟨checked245,checked186,checked49,checked167,checked258,checked189,checked52,checked254,checked261,checked156,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state149,state75,state87,state251,state56,state158,state111,state57,state260,state0] := by
  have checked0 : impossible state0 := replay [] True.intro pick0 state0 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro (fun _ => none) state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53,True.intro⟩ (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state54] ⟨checked54,True.intro⟩ (fun _ => none) state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro (fun _ => none) state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [] True.intro pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [] True.intro pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state60,state61] ⟨checked60,checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [state58,state59,state62] ⟨checked58,checked59,checked62,True.intro⟩ pick63 state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro (fun _ => none) state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [state65] ⟨checked65,True.intro⟩ pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state67] ⟨checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state63,state64,state66,state68] ⟨checked63,checked64,checked66,checked68,True.intro⟩ pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state69,state70,state71,state72] ⟨checked69,checked70,checked71,checked72,True.intro⟩ pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [state73,state74] ⟨checked73,checked74,True.intro⟩ pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [state76] ⟨checked76,True.intro⟩ pick77 state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro (fun _ => none) state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [] True.intro (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro (fun _ => none) state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state80,state81,state82,state83] ⟨checked80,checked81,checked82,checked83,True.intro⟩ pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state79,state84] ⟨checked79,checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state78,state85,state86] ⟨checked78,checked85,checked86,True.intro⟩ pick87 state87 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state110] ⟨checked110,True.intro⟩ pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [state112] ⟨checked112,True.intro⟩ pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state113] ⟨checked113,True.intro⟩ (fun _ => none) state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [] True.intro pick116 state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [] True.intro (fun _ => none) state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [state117] ⟨checked117,True.intro⟩ pick118 state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state115,state116,state118] ⟨checked115,checked116,checked118,True.intro⟩ pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state120] ⟨checked120,True.intro⟩ pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [] True.intro (fun _ => none) state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state114,state119,state121,state122] ⟨checked114,checked119,checked121,checked122,True.intro⟩ pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro (fun _ => none) state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state124] ⟨checked124,True.intro⟩ pick125 state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [state126] ⟨checked126,True.intro⟩ pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [] True.intro (fun _ => none) state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state128,state129] ⟨checked128,checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state130,state131] ⟨checked130,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro (fun _ => none) state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [state132,state133,state134] ⟨checked132,checked133,checked134,True.intro⟩ pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro (fun _ => none) state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state137] ⟨checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [state127,state135,state136,state138] ⟨checked127,checked135,checked136,checked138,True.intro⟩ pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [state139] ⟨checked139,True.intro⟩ pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [] True.intro pick141 state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [] True.intro (fun _ => none) state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [state142] ⟨checked142,True.intro⟩ (fun _ => none) state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state125,state140,state141,state143] ⟨checked125,checked140,checked141,checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro (fun _ => none) state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state146] ⟨checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro pick148 state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [state123,state144,state145,state147,state148] ⟨checked123,checked144,checked145,checked147,checked148,True.intro⟩ pick149 state149 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro (fun _ => none) state158 (by decide +kernel)
  have checked246 : impossible state246 := replay [] True.intro pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [] True.intro (fun _ => none) state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state247] ⟨checked247,True.intro⟩ (fun _ => none) state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [state248] ⟨checked248,True.intro⟩ (fun _ => none) state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state246,state249,state250] ⟨checked246,checked249,checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro pick260 state260 (by decide +kernel)
  exact ⟨checked149,checked75,checked87,checked251,checked56,checked158,checked111,checked57,checked260,checked0,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state37,state109,state204,state272,state155,state151,state172,state187,state169,state168,state273] := by
  have checked1 : impossible state1 := replay [] True.intro pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro pick2 state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2,True.intro⟩ pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [state1,state3] ⟨checked1,checked3,True.intro⟩ (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [] True.intro (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro (fun _ => none) state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state4,state5,state6] ⟨checked4,checked5,checked6,True.intro⟩ pick7 state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [] True.intro (fun _ => none) state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro (fun _ => none) state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro (fun _ => none) state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [] True.intro pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state12,state13] ⟨checked12,checked13,True.intro⟩ pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro (fun _ => none) state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state16,state17] ⟨checked16,checked17,True.intro⟩ (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state15,state18] ⟨checked15,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [state19] ⟨checked19,True.intro⟩ (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [] True.intro pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state20,state21] ⟨checked20,checked21,True.intro⟩ pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state22,state23] ⟨checked22,checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24,True.intro⟩ pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [] True.intro pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [state26,state27] ⟨checked26,checked27,True.intro⟩ pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [state30] ⟨checked30,True.intro⟩ pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state8,state9,state11,state14,state25,state28,state29,state31] ⟨checked8,checked9,checked11,checked14,checked25,checked28,checked29,checked31,True.intro⟩ pick32 state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state32,state33,state34] ⟨checked32,checked33,checked34,True.intro⟩ pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [state7,state35,state36] ⟨checked7,checked35,checked36,True.intro⟩ pick37 state37 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro (fun _ => none) state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state88,state89] ⟨checked88,checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro (fun _ => none) state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state93,state94] ⟨checked93,checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state92,state95] ⟨checked92,checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro (fun _ => none) state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [state97] ⟨checked97,True.intro⟩ pick98 state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state100] ⟨checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [] True.intro pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [state96,state98,state99,state101,state102] ⟨checked96,checked98,checked99,checked101,checked102,True.intro⟩ pick103 state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [] True.intro (fun _ => none) state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state104] ⟨checked104,True.intro⟩ (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state105,state106] ⟨checked105,checked106,True.intro⟩ pick107 state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [state90,state103,state107,state108] ⟨checked90,checked103,checked107,checked108,True.intro⟩ pick109 state109 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro (fun _ => none) state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state150] ⟨checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked153 : impossible state153 := replay [] True.intro pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [state153,state154] ⟨checked153,checked154,True.intro⟩ pick155 state155 (by decide +kernel)
  have checked168 : impossible state168 := replay [] True.intro pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [] True.intro (fun _ => none) state169 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state171] ⟨checked171,True.intro⟩ pick172 state172 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro pick187 state187 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro (fun _ => none) state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state190] ⟨checked190,True.intro⟩ pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [] True.intro pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro pick193 state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro (fun _ => none) state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [state194] ⟨checked194,True.intro⟩ (fun _ => none) state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state195] ⟨checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state196] ⟨checked196,True.intro⟩ pick197 state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state193,state197] ⟨checked193,checked197,True.intro⟩ pick198 state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state198] ⟨checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro (fun _ => none) state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [state200] ⟨checked200,True.intro⟩ (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [state201] ⟨checked201,True.intro⟩ pick202 state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state191,state192,state199,state203] ⟨checked191,checked192,checked199,checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked262 : impossible state262 := replay [] True.intro (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro (fun _ => none) state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [state264] ⟨checked264,True.intro⟩ pick265 state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [] True.intro (fun _ => none) state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [state265,state266] ⟨checked265,checked266,True.intro⟩ (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro (fun _ => none) state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [state268] ⟨checked268,True.intro⟩ (fun _ => none) state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [state262,state263,state267,state270] ⟨checked262,checked263,checked267,checked270,True.intro⟩ pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [state271] ⟨checked271,True.intro⟩ (fun _ => none) state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro pick273 state273 (by decide +kernel)
  exact ⟨checked37,checked109,checked204,checked272,checked155,checked151,checked172,checked187,checked169,checked168,checked273,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked245 : impossible state245 := @group0.1
  have checked186 : impossible state186 := @group0.2.1
  have checked49 : impossible state49 := @group0.2.2.1
  have checked167 : impossible state167 := @group0.2.2.2.1
  have checked258 : impossible state258 := @group0.2.2.2.2.1
  have checked189 : impossible state189 := @group0.2.2.2.2.2.1
  have checked52 : impossible state52 := @group0.2.2.2.2.2.2.1
  have checked254 : impossible state254 := @group0.2.2.2.2.2.2.2.1
  have checked261 : impossible state261 := @group0.2.2.2.2.2.2.2.2.1
  have checked156 : impossible state156 := @group0.2.2.2.2.2.2.2.2.2.1
  have checked149 : impossible state149 := @group1.1
  have checked75 : impossible state75 := @group1.2.1
  have checked87 : impossible state87 := @group1.2.2.1
  have checked251 : impossible state251 := @group1.2.2.2.1
  have checked56 : impossible state56 := @group1.2.2.2.2.1
  have checked158 : impossible state158 := @group1.2.2.2.2.2.1
  have checked111 : impossible state111 := @group1.2.2.2.2.2.2.1
  have checked57 : impossible state57 := @group1.2.2.2.2.2.2.2.1
  have checked260 : impossible state260 := @group1.2.2.2.2.2.2.2.2.1
  have checked0 : impossible state0 := @group1.2.2.2.2.2.2.2.2.2.1
  have checked37 : impossible state37 := @group2.1
  have checked109 : impossible state109 := @group2.2.1
  have checked204 : impossible state204 := @group2.2.2.1
  have checked272 : impossible state272 := @group2.2.2.2.1
  have checked155 : impossible state155 := @group2.2.2.2.2.1
  have checked151 : impossible state151 := @group2.2.2.2.2.2.1
  have checked172 : impossible state172 := @group2.2.2.2.2.2.2.1
  have checked187 : impossible state187 := @group2.2.2.2.2.2.2.2.1
  have checked169 : impossible state169 := @group2.2.2.2.2.2.2.2.2.1
  have checked168 : impossible state168 := @group2.2.2.2.2.2.2.2.2.2.1
  have checked273 : impossible state273 := @group2.2.2.2.2.2.2.2.2.2.2.1
  have checked50 : impossible state50 := replay [state0,state37,state49] ⟨checked0,checked37,checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked152 : impossible state152 := replay [state109,state111,state149,state151] ⟨checked109,checked111,checked149,checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked157 : impossible state157 := replay [state56,state57,state75,state87,state152,state155,state156] ⟨checked56,checked57,checked75,checked87,checked152,checked155,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked159 : impossible state159 := replay [state52,state157,state158] ⟨checked52,checked157,checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked170 : impossible state170 := replay [state159,state167,state168,state169] ⟨checked159,checked167,checked168,checked169,True.intro⟩ pick170 state170 (by decide +kernel)
  have checked173 : impossible state173 := replay [state50,state170,state172] ⟨checked50,checked170,checked172,True.intro⟩ pick173 state173 (by decide +kernel)
  have checked252 : impossible state252 := replay [state245,state251] ⟨checked245,checked251,True.intro⟩ (fun _ => none) state252 (by decide +kernel)
  have checked259 : impossible state259 := replay [state187,state189,state204,state252,state254,state258] ⟨checked187,checked189,checked204,checked252,checked254,checked258,True.intro⟩ pick259 state259 (by decide +kernel)
  have checked274 : impossible state274 := replay [state259,state260,state261,state272,state273] ⟨checked259,checked260,checked261,checked272,checked273,True.intro⟩ pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state173,state186,state274] ⟨checked173,checked186,checked274,True.intro⟩ pick275 state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [state275] ⟨checked275,True.intro⟩ pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state276] ⟨checked276,True.intro⟩ pick277 state277 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state277] ⟨checked277,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT4004.Search


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4 := by
  exact OMA.SuppliersT4004.Search.finish (fun C h64 Q hfit => OMA.SuppliersT4004.Search.checkedInitial C h64 Q hfit)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1.H4 := by
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact hA n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
