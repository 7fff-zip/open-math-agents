import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H3.

/-!
Credit: @epowell40. The normalization in the 17 branch follows @Saevarl
and @aroth01. @LeviathOfNoesia identified the starting ledger in this case.
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersT4002.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,13,17,23,47,137,547}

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
  (decide (547<q) || decide (q∉core ∧ q≠19)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun h => pQ (H.pref.init h)
  have n19 : p≠19 := fun h => C.no19 (h ▸ pP)
  simp [keep,pc,no,n19]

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

def initial : State := ⟨3,[5,13,47],1,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim ((C.closedEnds p pP).1 dv)
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
      · decide
      · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
      · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · decide
  · decide
  · decide +kernel

end OMA.SuppliersT4002.Search

namespace OMA.SuppliersT4002.Search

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

end OMA.SuppliersT4002.Search


namespace OMA.SuppliersT4002.Search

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

end OMA.SuppliersT4002.Search


namespace OMA.SuppliersT4002.Search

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

end OMA.SuppliersT4002.Search

namespace OMA.SuppliersT4002.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
theorem finish (bounded : impossible initial) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  refine ⟨63, fun n h hS he hcls d5 d7 d13 d19 d47 => ?_⟩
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
  have h47P : 47∈P := by simp [P,Nat.mem_primeFactors,d47,hn0,show Nat.Prime 47 by decide]
  have n19P : 19∉P := fun hp => d19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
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
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p hp
    refine ⟨(hP p hp).1,(hP p hp).2,?_⟩
    rintro rfl
    exact h3P hp
  have ends : ∀ p∈P, ¬17∣p+1 ∧ ¬547∣p+1 := fun p hp =>
    ⟨S4 17 (by decide) (by decide) (hn3 (by decide)) hqm p hp,
     S8 547 (by norm_num) (by decide) (hn3 (by decide)) hKd p hp⟩
  let C : Conditions (padicValNat 2 n) P := ⟨pr,sub,ends,E,h13P,n19P⟩
  exact bounded C hm core (start C)

end OMA.SuppliersT4002.Search

namespace OMA.SuppliersT4002.Search

private def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

private def divisors0 (r : ℕ) : List ℕ :=
  (if r < 10 then (if r < 5 then (if r < 2 then (if r < 1 then [509,23,19,41,17,173] else [41,17,23,317,239,67,47]) else (if r < 3 then [37,41,2381,19,1409,59,2671,31,17,471749] else (if r < 4 then [23,373,59,113,359,937,167,17] else [991,79,17,3037,739,619,251677]))) else (if r < 7 then (if r < 6 then [1373,919,73,2357,1489,17,19,67,29] else [83,797,37]) else (if r < 8 then [23,43,37,17,827,61,67,97] else (if r < 9 then [19,59,37,67,31] else [461,17,2029])))) else (if r < 15 then (if r < 12 then (if r < 11 then [1069,239,4993,5639,54881,17,1289] else [61,23,263,109,2243,31,541,53281,107,641491]) else (if r < 13 then [31,11399,23,61,29,109] else (if r < 14 then [211,23,1543,17,53,113171,29] else [19,29,2377]))) else (if r < 17 then (if r < 16 then [17,1867,59,29,13781,31] else [19,29,1123,28927,409,97,17]) else (if r < 18 then [73,433,1033,2971,103,251,36683,53,29] else (if r < 19 then [41,103,997,61,10271,31,6271,37,2143,59,47,17,19] else [367,311,307,17,89,31,29])))))
private def divisors1 (r : ℕ) : List ℕ :=
  (if r < 30 then (if r < 25 then (if r < 22 then (if r < 21 then [157,23,2999] else [17,131,41,1009,42391,191,23]) else (if r < 23 then [223,73,773,29,4349,173,5387] else (if r < 24 then [29,151,89,1109,37,67,41,541] else [1523,199,29,1531,19,5689]))) else (if r < 27 then (if r < 26 then [1861,2137,73] else [191,83,47,857,311197,53419]) else (if r < 28 then [23,1301,17,71] else (if r < 29 then [17,281,37,12227,4817,23] else [23,1801,4651,421,83,67,17])))) else (if r < 35 then (if r < 32 then (if r < 31 then [41,313,197,53,89,4457,1009,479,761,45497,47] else [17,383,23,1283,31,37,1009]) else (if r < 33 then [19,3833,40507,1471,83,1879,109,61] else (if r < 34 then [19,59,1373,11471,17,563] else [17,191,43,19,613,89,31,1423]))) else (if r < 37 then (if r < 36 then [401,23,89,41,1019,29,26557] else [937,19,829,73,103,29,47,179,2861,191,10859,20509,2297]) else (if r < 38 then [17,229,31,19] else (if r < 39 then [17,71,281,727] else [19,29,2417,71,1609])))))
private def divisors2 (r : ℕ) : List ℕ :=
  (if r < 50 then (if r < 45 then (if r < 42 then (if r < 41 then [43,19,397,37,173,61,101,55373,2677] else [31,19,1277,1801,181,331,131,4021,467,67]) else (if r < 43 then [17,31,5791,421,86293,4289,41] else (if r < 44 then [103,41,67,523,151,17,109] else [59,191,19,71,1051]))) else (if r < 47 then (if r < 46 then [17,37,23,53,6131] else [17,53,613,109,701,13367]) else (if r < 48 then [31,17,3617,23,1033] else (if r < 49 then [17,31,53,1549,103,7727,20177,30763,1117,143159,59] else [59,619,1483,2113,503,17])))) else (if r < 55 then (if r < 52 then (if r < 51 then [109,15443,37,23,79,17] else [23,17,101,107,494341]) else (if r < 53 then [17,79,821,167,37,29,10861] else (if r < 54 then [53,1091,373,19,29,6271,229,61] else [17,97,1531,431,367,139,61,37,107]))) else (if r < 57 then (if r < 56 then [19,53,29,41,347,71,3373] else [107,101,643,229,2687]) else (if r < 58 then [37,29,211,23,41,8933,241] else (if r < 59 then [61,683,43,37,47,887] else [29,1291,619,107,13229,37,19,283,47,23])))))
private def divisors3 (r : ℕ) : List ℕ :=
  (if r < 70 then (if r < 65 then (if r < 62 then (if r < 61 then [19,17,71,61,149,30763,4177,698329,677] else [17,1483,19,827,23,21599]) else (if r < 63 then [587,23,1301,31,17,1297,149] else (if r < 64 then [269,521,24337,24317,149] else [127,17,401,8059,19,103,11393,59,5309,4271]))) else (if r < 67 then (if r < 66 then [2087,179,37] else [233,41,277,31643,53,32441]) else (if r < 68 then [269,23,59,17,181,197] else (if r < 69 then [17,149,97,19,607,8819,59,12437,103,29,109] else [17,53,149,257,61,76123,97,101,13291])))) else (if r < 75 then (if r < 72 then (if r < 71 then [17,19,487,41,23,47,1447,433,2111,107] else [17,277,19,61,37,229,317,199,853,311,23]) else (if r < 73 then [29,31,19,17,313,281,151,59,47] else (if r < 74 then [29,31,83,911,467,167,823,73,193,571] else [19,17,353,83,53,13963,20441,677,7052429]))) else (if r < 77 then (if r < 76 then [73,709,2579,11351,829,17,275897,47] else [37,271,15797,28627,33469,41,46643]) else (if r < 78 then [17,29,1459,31,149,167] else (if r < 79 then [37,29,41,67,76039,73,181] else [31,71])))))
private def divisors4 (r : ℕ) : List ℕ :=
  (if r < 90 then (if r < 85 then (if r < 82 then (if r < 81 then [31,181,41,241,191,97,7127,401,43] else [31,647,25307,14303,17,607]) else (if r < 83 then [29,17,5237,83,1327,53,4409,553873,7699] else (if r < 84 then [83,23,19,41] else [229,2153,17]))) else (if r < 87 then (if r < 86 then [17,6151,773,23,29,61] else [53,3299,487,709,157,31,197,2039]) else (if r < 88 then [19,37,41,29,709,140443,1229] else (if r < 89 then [211,29,1217,173,223,90931,71,99089] else [29,41,523,9833,2729,701])))) else (if r < 95 then (if r < 92 then (if r < 91 then [17,19,41,167,4519,109,10729,29] else [23,463,151,6857,373,409,73,53]) else (if r < 93 then [59,17,83,29,37,47] else (if r < 94 then [29,2017,1993,809,23,37,17,1531,8652781] else [17,353,1171,197,37171,521,2713,25999,7963,89,29,31]))) else (if r < 97 then (if r < 96 then [461,83,673,13249,367,17] else [47,137,53,739,45893,19]) else (if r < 98 then [73,107,1091,61,71,97,17,83,23,131] else (if r < 99 then [743,37,2053,19,23,269,31] else [1447,257,127,311,25097,19,97,17])))))
private def divisors5 (r : ℕ) : List ℕ :=
  (if r < 110 then (if r < 105 then (if r < 102 then (if r < 101 then [263,227,383,331,223,59] else [19207,5879,163,47,17,173,131]) else (if r < 103 then [71,17,104879,41,7351,47,43] else (if r < 104 then [23,47,49307,379] else [83,139,2477,1051,17,100391,23]))) else (if r < 107 then (if r < 106 then [29,181,331,37,16453,43,659] else [1123,487,4519,139]) else (if r < 108 then [1613,233,71,263,431,17,80527,23] else (if r < 109 then [97,239,2383,47,59,5903,331,31,79,463] else [103,379,23,7207,17,58099,59,193])))) else (if r < 115 then (if r < 112 then (if r < 111 then [31,569,347,53,71,29311,19,4591,6337] else [233,2153,41,191]) else (if r < 113 then [239,29,17] else (if r < 114 then [31,5927,499,1231,109,131,199,15823,487] else [19,17,197,29,23]))) else (if r < 117 then (if r < 116 then [31,449,29,17] else [17,23,41,31,5231,19,78437]) else (if r < 118 then [41,17,7817] else (if r < 119 then [29,37,47,11351,41,167,89,23] else [19,31,2503,47,103,9851,421,1069,43])))))
private def divisors6 (r : ℕ) : List ℕ :=
  (if r < 130 then (if r < 125 then (if r < 122 then (if r < 121 then [6229,19121,193373] else [19,83,47,1223,331,29,41,449]) else (if r < 123 then [23,2357,199,71,167,283,17] else (if r < 124 then [83,107,227,47,35419,31] else [19,31,17,73,29,127,281,10597,1789]))) else (if r < 127 then (if r < 126 then [43,17,83,23,41,1301] else [4007,16747,31,463,433,1439,179]) else (if r < 128 then [47,2129,37,7907,9013,2003,157,151] else (if r < 129 then [137,19,41,89,1933,17,3491] else [181,617,131,457,3907,79])))) else (if r < 135 then (if r < 132 then (if r < 131 then [29,277,5197,37,71719,17,2311] else [41,43,47,571,19,73,211]) else (if r < 133 then [307,17,887,227,89,53,31,23,7927] else (if r < 134 then [23,131,17,31,727,1049,47,167,71,29,239,2134073] else [37,181,3511,23,421]))) else (if r < 137 then (if r < 136 then [1747,1069,241] else [599,41,563,10193,4217]) else (if r < 138 then [23,1459,1319,59,102593,1873] else (if r < 139 then [3533,1213,3257,29,67,41] else [17,4451,23,64921,19,41])))))
private def divisors7 (r : ℕ) : List ℕ :=
  (if r < 150 then (if r < 145 then (if r < 142 then (if r < 141 then [157,19,79,17,109,61,113,23] else [19,6091,29,53]) else (if r < 143 then [491,47,4463,17359,61] else (if r < 144 then [19,683,7529,41,409,53,2729,18713,887] else [43,89,139,47,17,37,113,653,31,3137,1117]))) else (if r < 147 then (if r < 146 then [31,443,2137,487,12107,317,53,73,59,37,23] else [43,283,53,19,17,47,461]) else (if r < 148 then [37,19,29,193,17,41] else (if r < 149 then [17,23,19,653,3181,31] else [29,503,839,163,13537])))) else (if r < 155 then (if r < 152 then (if r < 151 then [73,23,181,61,139,2819,50549] else [619,157,3677,773,19]) else (if r < 153 then [97,821,101,5437,109,599,17,197] else (if r < 154 then [19,61,1129,8623,23,47,461] else [2017,47,83,71,15889]))) else (if r < 157 then (if r < 156 then [79,151] else [23,877,89,563,1009,239,761,31,19,17,7993,86077]) else (if r < 158 then [3361,7699,461,79,4133,631,59,131,17,19] else (if r < 159 then [211,1693,79,37,31,41,92041] else [5507,55793,43])))))
private def divisors8 (r : ℕ) : List ℕ :=
  (if r < 170 then (if r < 165 then (if r < 162 then (if r < 161 then [151,137,23,967,17,1621,1601,59,19] else [29,2099,61,41,23,31,223,229153]) else (if r < 163 then [17,2099,59,199,431,19,47] else (if r < 164 then [227,73,7247,97,277,31,157] else [19,37,1051,3659,71,53,17,43,23,61,170827,79]))) else (if r < 167 then (if r < 166 then [23,67,181,991,97,29,59,17] else [683,41,59,1439,5351,79,89]) else (if r < 168 then [47,223,19,139,577,8941,29,373,37,124693] else (if r < 169 then [1879,83,149,79,17,53,31,59,1511] else [199,89,587,17])))) else (if r < 175 then (if r < 172 then (if r < 171 then [31,239,4373,311,937] else [109,751,23,6709,101,19,291103]) else (if r < 173 then [37,199,97,61,127,1021,499,17,23,1289,227] else (if r < 174 then [17,53,19,59] else [53,127,19,107]))) else (if r < 177 then (if r < 176 then [131,41,3049,29,14419,17,23,229] else [23,59,19,17,10177,31,37]) else (if r < 178 then [103,43,1997,151,3691,81967,14851,191] else (if r < 179 then [1579,2053,3061,2731,29,1583,257] else [197,17,12163,958289])))))
private def divisors9 (r : ℕ) : List ℕ :=
  (if r < 190 then (if r < 185 then (if r < 182 then (if r < 181 then [19,569,113,37,31,41] else [23,89,29,223,41,2819,293,461,109619,19,127,1825379]) else (if r < 183 then [17,167,6067,1033,1229,229,41,9749] else (if r < 184 then [17,17341,67,41,17761,19,499,233,61] else [59,89]))) else (if r < 187 then (if r < 186 then [181,1213,2239,67,743,24371,43,37,21841] else [19,313,103,619,17,271177]) else (if r < 188 then [127,71,41,19,163,431] else (if r < 189 then [587,19,17,79] else [23,37,17,1093,3533,317,347])))) else (if r < 195 then (if r < 192 then (if r < 191 then [17,983,113,8713,179,19,1753] else [17,251,53,25951,2203,68699,701,479]) else (if r < 193 then [17,137,41,139,23,19,37,96263,29,73,257] else (if r < 194 then [17,397,1931,107,2521,139,210127,138799,2789] else [19,1601,43,1327,7487,37,47]))) else (if r < 197 then (if r < 196 then [23,19,5081,17,101] else [233,197,1033,17,53,5233,1913,311,23,29]) else (if r < 198 then [173,79,5783,2927,233,761] else (if r < 199 then [23,31,127,29,53,359,193] else [769,37,23,181,457])))))
private def divisors10 (r : ℕ) : List ℕ :=
  (if r < 210 then (if r < 205 then (if r < 202 then (if r < 201 then [181,83,149,71,2857] else [31,23,59,19,79,17,37,2213,1153]) else (if r < 203 then [43,19,103,317,2053,577,17,293,347,61,97,349,431,73] else (if r < 204 then [17,41,2791,523,23,67,113] else [17,73,61,1949,25601,137]))) else (if r < 207 then (if r < 206 then [31,14639,2719,29,3079,1499,33479,839] else [19,41,29,349]) else (if r < 208 then [113,67,31,59,79,317,23] else (if r < 209 then [71,37,4507,263,131,2477,67,199] else [857,23,11717,467,821,101,17])))) else (if r < 215 then (if r < 212 then (if r < 211 then [29,17,137,19,271] else [29,17,71,19]) else (if r < 213 then [23,163,97,13441,32381,313,17] else (if r < 214 then [19,137,83,43,211,29,21773,23,199,61,446279] else [2069,109,61,127,31,33533]))) else (if r < 217 then (if r < 216 then [349,43,419,307,57329,2521] else [17,29,23,113,151,3359,79,8147,419,1217,569]) else (if r < 218 then [103,43,17,521,10091] else (if r < 219 then [701,67,24821,19,53,43] else [2711,227,47,26161,23,79,126433,53])))))
private def divisors11 (r : ℕ) : List ℕ :=
  (if r < 230 then (if r < 225 then (if r < 222 then (if r < 221 then [19,5197,67] else [113,233,34883]) else (if r < 223 then [1607,19,71,31,43,23,92959,461,79,67,1439401] else (if r < 224 then [487,17,227,359,163771,149,152617,29] else [97,397,701,113,157,37,859,43,2377,107]))) else (if r < 227 then (if r < 226 then [239,23,643,3617,19,29,641] else [83,23,41,2293,18671]) else (if r < 228 then [97,29,257,8089,26597,71] else (if r < 229 then [37,29,107,1429,1303] else [43,1367,463,97,107])))) else (if r < 235 then (if r < 232 then (if r < 231 then [71,317,457,17,37] else [31,701,331,10289,1439,17]) else (if r < 233 then [67,31,1307,431,6143,47,1123,127,19] else (if r < 234 then [43,59,29,23,709,67,19] else [43,37,131,349313,59]))) else (if r < 237 then (if r < 236 then [3307,19571,31] else [47,29,43]) else (if r < 238 then [83,131,12157,127] else (if r < 239 then [149,61,41,12821,19] else [107,17,83,307])))))
private def divisors12 (r : ℕ) : List ℕ :=
  (if r < 250 then (if r < 245 then (if r < 242 then (if r < 241 then [23,31,28753,199,17] else [89,409,163,10733,35839,41,67]) else (if r < 243 then [41,97,103] else (if r < 244 then [521,23,73,17,113,647,4583] else [19,67,17,59,31,577,89,53,29,5281,389]))) else (if r < 247 then (if r < 246 then [23,19,109,29,577,89,18719] else [17,23,613,211,241,33623]) else (if r < 248 then [569,31,269,21247,89,73,269597] else (if r < 249 then [19,1697,4211,193,47,37] else [137,233,1721,17])))) else (if r < 255 then (if r < 252 then (if r < 251 then [19,101,197,463,2053,1031] else [719,457,487,43]) else (if r < 253 then [139,181,36451,53,233,661] else (if r < 254 then [29,967,3677,31,23,239,61,131] else [19,53,283,6827,23,73,61,103]))) else (if r < 257 then (if r < 256 then [71,53,37,3259,409,23827,19,61] else [41,53,3581,2593,218599,5743]) else (if r < 258 then [23,17] else (if r < 259 then [23,29,47,19,54493] else [661,5749,103,36217])))))
private def divisors13 (r : ℕ) : List ℕ :=
  (if r < 270 then (if r < 265 then (if r < 262 then (if r < 261 then [19,1399,313] else [3259,211,83,29,5879,47,6733,74887]) else (if r < 263 then [17,1033,6899,59,73,29,22291,43,577] else (if r < 264 then [1583,71,41,10711,17] else [41,23,53,9371,79,31]))) else (if r < 267 then (if r < 266 then [17,43,10333,317,41,809,31] else [547,47,2521,397,40993,23,24197,941,113,19]) else (if r < 268 then [23,1423,6571,211,17,37,257,19] else (if r < 269 then [73,337,1499,37,41,61,1367,53] else [31,29,7687,47])))) else (if r < 275 then (if r < 272 then (if r < 271 then [19,20549,17,29,23] else [19,41,31,83,569,367]) else (if r < 273 then [29,1559,19,367,101,57349] else (if r < 274 then [31,19,73,6043,4049,2141,277,9719,17,71] else [17,37,1213,19,61,69779,150889,23]))) else (if r < 277 then (if r < 276 then [23,61,107,31,733,17] else [17,4523]) else (if r < 278 then [17,167,1949,19,1579,367,43] else (if r < 279 then [23,19,433,23053,5527,59,37,114769,11383] else [503,89,17,79,499,4133,29,167,389927])))))
private def divisors14 (r : ℕ) : List ℕ :=
  (if r < 290 then (if r < 285 then (if r < 282 then (if r < 281 then [19,2039,17,23,59393,1381,24169] else [17,433,263,31247,61]) else (if r < 283 then [191,23,127,1031,17,83,3089,541] else (if r < 284 then [17,53,19,337,647,31,677,71] else [19,23,1223,79,101,2297,127,13697]))) else (if r < 287 then (if r < 286 then [173,3539,29,241,17,97,19717] else [1553,31,211,431,4357]) else (if r < 288 then [19,59,47,23,3613,38189,1049] else (if r < 289 then [71,2617,47,20117,19,1151,29,43,109] else [73,157,293,53813,33191,29])))) else (if r < 295 then (if r < 292 then (if r < 291 then [17,109,67,73,2531,31,23,2711,19] else [19,277,1447,83,53,17,359,887]) else (if r < 293 then [19,113,37,71,89] else (if r < 294 then [2003,61,26003,23,19,67] else [31,337,76163,37]))) else (if r < 297 then (if r < 296 then [19,137,43,71,3343,283,37,23,193] else [269,877,179,297023,336571]) else (if r < 298 then [23,5279,179,5749,41,19,1741] else (if r < 299 then [19,367,43,881,23,163] else [19,23,173,1033,233,14897,67,572879])))))
private def divisors15 (r : ℕ) : List ℕ :=
  (if r < 310 then (if r < 305 then (if r < 302 then (if r < 301 then [41,23,18367,19,21407,97,563,1613] else [17,29,113,23,883,19]) else (if r < 303 then [23,227,37,19,2111,17,53,191,31] else (if r < 304 then [47,43,14173,17,53] else [29,1321,1123,593,23,191,17,19]))) else (if r < 307 then (if r < 306 then [2161,43,47,103,109,50647,19,977,37,163] else [41,19,131,23,7057,37,59,79,1447,29,5779]) else (if r < 308 then [179,59,347,277,607,17,97,719] else (if r < 309 then [19,619,53,149,443,29] else [23,29,4327,149,2557,61357,23609])))) else (if r < 315 then (if r < 312 then (if r < 311 then [37,109,25349,41,17,1873] else [17,263,197,8501]) else (if r < 313 then [397,281,97,59,16381] else (if r < 314 then [43,17,241] else [19,53,61,23,709,29]))) else (if r < 317 then (if r < 316 then [19,23,373] else [59,113,17,31,29]) else (if r < 318 then [37,19,23,5861,2909,967,1597] else (if r < 319 then [757,5281,619,41,17,10859] else [23,229,107,53,293,277])))))
private def divisors16 (r : ℕ) : List ℕ :=
  (if r < 330 then (if r < 325 then (if r < 322 then (if r < 321 then [17,19,107,43,83,59,37] else [331,67,1151,29,15217,401]) else (if r < 323 then [29,271,4721,89,26951,97,997] else (if r < 324 then [3613,773,197,118691,297601] else [53,19,31,719,151,761,23,515377,127]))) else (if r < 327 then (if r < 326 then [19,647,5849,2777,23,123791] else [19,12289,183523,773]) else (if r < 328 then [17,59,1039,24443] else (if r < 329 then [113,2239,41,79] else [53,1801,1289,17])))) else (if r < 335 then (if r < 332 then (if r < 331 then [19,29,23,17,127,1607,137,20897,62459] else [47,89,389,151,1103,191,109,79,23,6781]) else (if r < 333 then [17,29,31,18443,79843,53,23567] else (if r < 334 then [149,17,41,19,223,97,23] else [41,37,1319,257]))) else (if r < 337 then (if r < 336 then [41,101,569,847727] else [19,59,41,997,33601]) else (if r < 338 then [23,97,31,109] else (if r < 339 then [47,41,17,3659,883,113] else [19,61,5399,14533,43,37])))))
private def divisors17 (r : ℕ) : List ℕ :=
  (if r < 350 then (if r < 345 then (if r < 342 then (if r < 341 then [61,811,37,73,151,23] else [41,31,6269,41491,42293,2083]) else (if r < 343 then [79,19,23,67,167,103,31,8627,2017,97,739] else (if r < 344 then [37,61,5281,31,4451,41,193] else [47,131,29,1093,23,16301,9007,14083]))) else (if r < 347 then (if r < 346 then [29,17,43,26297,59,9871,23] else [17,23,1453,19,1087,857,13691,120283,67,137,1327,4049]) else (if r < 348 then [191,307,61,3701] else (if r < 349 then [59,4919,23,41] else [173,71,17,41023,257])))) else (if r < 355 then (if r < 352 then (if r < 351 then [19,47,617,41,229,26041,73,113] else [541,197,193,17,983,3571,41,53,109]) else (if r < 353 then [29,31,41,67,10259,9241,311677] else (if r < 354 then [23,181,17,19,89,31,863] else [127,31,61,349,71,101]))) else (if r < 357 then (if r < 356 then [601,2411,283,19,41,1783] else [127,37,71,53,19,23]) else (if r < 358 then [29,41,479,37363,2767,409,1063,231431,2213] else (if r < 359 then [23,1759,461,29,23813,19] else [97,19,331,29,61,349,3229,4271,17,83,23])))))
private def divisors18 (r : ℕ) : List ℕ :=
  (if r < 370 then (if r < 365 then (if r < 362 then (if r < 361 then [17,1013,373,67,43,59,23] else [17,101,8147,23]) else (if r < 363 then [277,113,7607,137,127,3463,19] else (if r < 364 then [19,439,1399,5449,23,13729,293,29,59,5407] else [31,23,317]))) else (if r < 367 then (if r < 366 then [43,27793,17,136739] else [1367,2113,4831,179,157,967,43,23,31,1291,4507,239,2003]) else (if r < 368 then [37,17,10459,3727,19,97,53] else (if r < 369 then [17,271,659,73,83,647,37] else [659,19,29,47,37,23561,1361,5209,1451])))) else (if r < 375 then (if r < 372 then (if r < 371 then [73,107,2731,439,157,89] else [31,887,3083]) else (if r < 373 then [19,61,43] else (if r < 374 then [1289,163,5779,839] else [71,31,2753,1471,727,2927,17,151,953]))) else (if r < 377 then (if r < 376 then [17,43,3329,19,29] else [19,127,30113,61,491,31,17]) else (if r < 378 then [19,31] else (if r < 379 then [3967,251,59,41,569,53,1571] else [19,17,3389,55501,23,3469])))))
private def divisors19 (r : ℕ) : List ℕ :=
  (if r < 390 then (if r < 385 then (if r < 382 then (if r < 381 then [389,31,15149] else [1283,17,53,1021,23,31]) else (if r < 383 then [43,5861,2347,269,23,41] else (if r < 384 then [17,8971,109,53,1171] else [71,367,41,12263,23]))) else (if r < 387 then (if r < 386 then [19,197,673,571,2267,17,179,88747,83,109] else [733,41,35159,2657,17]) else (if r < 388 then [17,71,709,31,43,293,23,2017,2371,61] else (if r < 389 then [577,19,53,3637] else [31,71,89])))) else (if r < 395 then (if r < 392 then (if r < 391 then [17,113,127,1747,61,15193,11071,31,41,131,65701,71,604529] else [19,1381,859,23,110863,89,43,2281,173]) else (if r < 393 then [71,379,78191,37,587] else (if r < 394 then [89,73,29,1567,17,293,37,1439,61] else [859,79,17,41,137]))) else (if r < 397 then (if r < 396 then [47,3989,1871,257,3769,787,19,37] else [17,41,44029,113,1063,283]) else (if r < 398 then [17,29,53,1601,19,2339,5273,101,89,151,569,373] else (if r < 399 then [193,79,12437,151,17,53] else [17,23,43])))))
private def divisors20 (r : ℕ) : List ℕ :=
  (if r < 410 then (if r < 405 then (if r < 402 then (if r < 401 then [17,71,523,131,593,19] else [17,29,4813,313,157,67709]) else (if r < 403 then [31,1307,197,59,1493,53,2473] else (if r < 404 then [23,41,17,157,1321,44617,31,43] else [23,1193,131,3623821]))) else (if r < 407 then (if r < 406 then [17,709,1531,9001,19,67,149] else [89,43,223,53,3593]) else (if r < 408 then [137,701,83,173,163,33773,317,3326593,449117] else (if r < 409 then [] else [41,757,127,47,149,101,419,103,751])))) else (if r < 415 then (if r < 412 then (if r < 411 then [17,337,7561,17713,131,479,2801,1193] else [953,19,29,23,18587,251,113]) else (if r < 413 then [23,811,43,271,449] else (if r < 414 then [37,29,17,113,61,43,1987,19] else [59,37,29]))) else (if r < 417 then (if r < 416 then [17,37,103,389,22091,3169,61] else [89,271,4261,389,173,43,17]) else (if r < 418 then [19,37,193,8233,631,863,3373,29,67,53101] else (if r < 419 then [19,31,3119,1987,43,463] else [17,673,79,103,19,31,37,17183,167,193])))))
private def divisors21 (r : ℕ) : List ℕ :=
  (if r < 430 then (if r < 425 then (if r < 422 then (if r < 421 then [179,499,53,61,17,59] else [151,31,14447,23,547,17359,1973,173]) else (if r < 423 then [17,53,19] else (if r < 424 then [97,61,1447,23] else [709,7583,17489,19]))) else (if r < 427 then (if r < 426 then [17,59,29,103,521,11927,241141] else [109,19,223,35081,401]) else (if r < 428 then [19,47,67,683,677,67939,17,1283,31] else (if r < 429 then [1129,19,2851,23,17,8233] else [43,47,59,659,66697,19])))) else (if r < 435 then (if r < 432 then (if r < 431 then [19,1039,37,83,29,167,43,461,331,2473] else [239,31,101,58153,137,587]) else (if r < 433 then [19,109,3947,263,139,569,73,28729,17] else (if r < 434 then [31,19,241,17,53] else [59,167,19,83]))) else (if r < 437 then (if r < 436 then [97,17,179] else [17,43,109,41,241,31,79]) else (if r < 438 then [19,877,59,17,27827,6581,199,47,43,29,127] else (if r < 439 then [53,2063,1259,139,1223,22037,61,15383] else [37,17,13721,83579,29])))))
private def divisors22 (r : ℕ) : List ℕ :=
  (if r < 450 then (if r < 445 then (if r < 442 then (if r < 441 then [19,23,11593,37] else [17,41,313,557,37,83]) else (if r < 443 then [23,173,31,269,127,19,17,971,257,59] else (if r < 444 then [463,1063,23,19,17,29,908731] else [283,31,1153,79,101,67,23,1051]))) else (if r < 447 then (if r < 446 then [653,773,23,2767,83] else [47,17,29,163]) else (if r < 448 then [71,23] else (if r < 449 then [59,19,37,2003,23,3187] else [571,751,37,9929,53,17327,47,31,4751,173,338993,283])))) else (if r < 455 then (if r < 452 then (if r < 451 then [23,19,2389,337,79,29] else [67,263,2351,17,251,181,19,239,36467,59,43,2333]) else (if r < 453 then [59,23,113,4397,587] else (if r < 454 then [31,29,47,2389,23] else [19,3691,53,17,29]))) else (if r < 457 then (if r < 456 then [43,29,197,23,71,17,18583] else [37,19,241,43,487,1609,17,83,3191,23819,229,3727,23,26627]) else (if r < 458 then [193,89,19,1187,149,23,37] else (if r < 459 then [29,47,167,25463,49927,5647,877,77969,89,443059] else [23,31,17,30869,313])))))
private def divisors23 (r : ℕ) : List ℕ :=
  (if r < 470 then (if r < 465 then (if r < 462 then (if r < 461 then [97,7951,17,67,491] else [331,4003,1301,107,23,103,97,3583,52553]) else (if r < 463 then [17,31,101,23,617,37,61,2351] else (if r < 464 then [79,17,19,83,3089,73999,23,37] else [19,197,947,349,59]))) else (if r < 467 then (if r < 466 then [47,19,223] else [59,149,37,67,1613,1723,2053,17]) else (if r < 468 then [173,1447,29,83,821,41,1039] else (if r < 469 then [1913,53,14947,67,2267,225503,13297,311] else [1069,17,839,149,41,23])))) else (if r < 475 then (if r < 472 then (if r < 471 then [31,479,223,2351,15907,17,47] else [137,251,37,5189,347,7451,83,67]) else (if r < 473 then [37,43,69383,31,59] else (if r < 474 then [101,19,23,41,751,181,43487,239,2447,977,37,71] else [181,18713,71,31,97,313,6217,59,6653,30689]))) else (if r < 477 then (if r < 476 then [29,23,359,773,31,173,41,67,269,17,47] else [157,31,103,67]) else (if r < 478 then [37,103,17,41,2267] else (if r < 479 then [29,23,61,3313] else [17,19,353,277,89,83])))))
private def divisors24 (r : ℕ) : List ℕ :=
  (if r < 490 then (if r < 485 then (if r < 482 then (if r < 481 then [103,190759,47,37] else [19,29,1607,277,41,1223,17,5839,293]) else (if r < 483 then [47,19,3803,31,53,23,137,41] else (if r < 484 then [19,31,29,113,193,10939] else [43,127,19,157,109,151,683]))) else (if r < 487 then (if r < 486 then [37,83,317,1543,379] else [17,61,31,487,2053,19,983,7243,23]) else (if r < 488 then [19,853,97,23,67,1753,41,191,47,29] else (if r < 489 then [41,53,23,221581] else [151,17,59,1093,523,1039,503,157,163,421,97])))) else (if r < 495 then (if r < 492 then (if r < 491 then [761,83,17,1873,1129,8191,227] else [3931,23,227,1709,61]) else (if r < 493 then [61,37,41,311,32467,113,42221] else (if r < 494 then [10223,127,29] else [43,1181,9067,73,61,42967,134219,503]))) else (if r < 497 then (if r < 496 then [23,269] else [17,631,22349,97,83063,41,37,53]) else (if r < 498 then [37,67,229,47,149,101,31] else (if r < 499 then [19,12979,953,48497,17,1667] else [101,17,96757,25169])))))
private def divisors25 (r : ℕ) : List ℕ :=
  (if r < 504 then (if r < 502 then (if r < 501 then [17,7351,79,8429,53,37,701,103,73,1193,19,43] else [19,29,59,2731,17,277,1667,7349,31]) else (if r < 503 then [19,17,79,83,29,53,179897,173,137] else [17,1583,19,59])) else (if r < 506 then (if r < 505 then [3229,277,941,2143,2543] else [19,71,1049,11779,283,40771]) else (if r < 507 then [53,71,17,5431,2953,347] else (if r < 508 then [23,37,31,89,751] else []))))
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
    (done : smartWalk witness pick (fun t => front.contains t) 32 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 32 s done C ha Q fit

private def state0 : State := follow initial [11,31,43,61,79,487,5503]
private def state1 : State := follow initial [11,31,43,61,79,487,8191,15583,59407,131071]
private def pick1 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2897 then some (quoteOffer s 1048573 7686127 0 2 0 [(15583,16),(131071,8),(1048447,15)]) else 
  if tag=1892 then some (quoteOffer s 1048573 9651239 0 16 0 [(13,35),(43,34),(15583,156),(131071,74),(1048447,148)]) else 
  if tag=3615 then some (quoteOffer s 33554167 363088763 0 2 0 [(13,18),(43,11),(59407,7),(262111,9),(1994623,11)]) else none
private def state2 : State := follow initial [11,31,43,61,79,487,8191,15583,71551,131071,262111,524221,524287]
private def state3 : State := follow initial [11,31,43,61,79,487,8191,15583,71551,131071]
private def pick3 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1149 then some (quoteOffer s 770047 8476101 0 2 0 [(47,12),(79,24),(8191,33),(15583,17),(131071,9),(524287,33)]) else 
  if tag=2599 then some (quoteOffer s 950527 46160461 0 16 0 [(47,253),(79,571),(15583,741),(131071,353),(524287,1409)]) else 
  if tag=193 then some (quoteOffer s 770047 10005749 0 16 0 [(79,170),(8191,306),(15583,161),(131071,77),(524287,306)]) else none
private def state4 : State := follow initial [11,31,43,61,79,487,8191,15583,88321,131071,176641]
private def pick4 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1980 then some (quoteOffer s 1048573 19786157 0 16 0 [(15583,318),(131071,151),(176641,113),(524287,38),(1048447,302)]) else none
private def state5 : State := follow initial [11,31,43,61,79,487,8191,15583]
private def pick5 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3712 then some (quoteOffer s 131071 999793 524286 2 0 [(13,5),(47,10),(79,8),(8191,16),(15583,5)]) else 
  if tag=3766 then some (quoteOffer s 1048573 7069149 0 2 0 [(43,5),(79,15),(8191,8),(15583,15),(39103,5)]) else 
  if tag=3846 then some (quoteOffer s 405157 1750769 524286 2 0 [(47,10),(262111,14)]) else 
  if tag=71 then some (quoteOffer s 405157 3537029 524286 2 0 [(47,19),(79,9),(262111,27)]) else 
  if tag=3883 then some (quoteOffer s 1048573 53737477 0 2 0 [(43,26),(79,84),(15583,108),(39103,39),(524287,13),(1048447,103)]) else 
  if tag=3611 then some (quoteOffer s 1048573 17911917 0 2 0 [(43,10),(79,39),(8191,17),(15583,36),(39103,12)]) else none
private def state6 : State := follow initial [11,31,43,61,79,487,8191,16381,50647]
private def pick6 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3315 then some (quoteOffer s 4194271 70824735 0 2 0 [(43,9),(16381,9),(50647,9),(237631,10),(4194271,9)]) else none
private def state7 : State := follow initial [11,31,43,61,79,487,8191,16381]
private def state8 : State := follow initial [11,31,43,61,79,487,8191]
private def pick8 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1580 then some (quoteOffer s 202591 3016773 524286 2 0 [(13,8),(487,8),(8191,47)]) else none
private def state9 : State := follow initial [11,31,43,61,79,751,1117,31231,131071,524287]
private def pick9 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=154 then some (quoteOffer s 16777183 404414301 0 2 0 [(131071,25),(571903,23),(2588671,20),(6152191,33)]) else none
private def state10 : State := follow initial [11,31,43,61,79,751,1663,5503,8191,31231]
private def state11 : State := follow initial [11,31,43,61,79,751,1663,6007,8191,31231,131071,262111]
private def pick11 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1639 then some (quoteOffer s 1048573 10480631 0 2 0 [(43,6),(79,17),(1663,14),(131071,10)]) else 
  if tag=1377 then some (quoteOffer s 1048573 27943777 0 2 0 [(43,11),(79,44),(1663,39),(131071,27)]) else 
  if tag=3352 then some (quoteOffer s 218419634 17473570809 2147483646 65536 0 [(43,327234),(1048573,1066506),(3405823,244355),(49209343,213951),(82837471,864003)]) else none
private def state12 : State := follow initial [11,31,43,61,79,751,1663,8191,10111,16381,20983]
private def pick12 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3599 then some (quoteOffer s 20707327 125078059 0 2 0 [(1663,10),(16381,15),(131071,8),(6152191,11)]) else 
  if tag=2526 then some (quoteOffer s 20707327 308362157 0 2 0 [(1663,23),(16381,37),(131071,19),(6152191,26)]) else none
private def state13 : State := follow initial [11,31,43,61,79,751,1663]
private def pick13 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1766 then some (quoteOffer s 131071 2736217 524286 2 0 [(61,22),(79,5),(8191,42)]) else 
  if tag=2303 then some (quoteOffer s 262111 4155981 524286 2 0 [(79,8),(1663,5),(8191,16),(91621,23)]) else 
  if tag=1838 then some (quoteOffer s 524287 10482577 0 2 0 [(43,6),(79,23),(1663,14),(8191,40),(131071,10),(524287,40)]) else none
private def state14 : State := follow initial [11,31,43,61,79,751,1951,5503,6007,15607,131071,499423,524287]
private def pick14 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=85 then some (quoteOffer s 16777183 216466185 0 4 0 [(6007,36),(499423,28),(572311,95),(2588671,21),(4194271,52)]) else 
  if tag=1916 then some (quoteOffer s 18313951 352713705 0 4 0 [(6007,58),(499423,45),(2588671,35),(4194271,85)]) else none
private def state15 : State := follow initial [11,31,43,61,79,751,1951,5503,6007,15607,131071]
private def pick15 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=790 then some (quoteOffer s 624727 15417645 0 2 0 [(13,14),(79,24),(5503,14),(15607,5),(131071,15),(524287,59)]) else none
private def state16 : State := follow initial [11,31,43,61,79,751,1951,5503,8191,10111,131071]
private def pick16 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4051 then some (quoteOffer s 262111 4463041 524286 2 0 [(13,18),(1951,5),(5503,14),(8191,18),(10111,9),(131071,5)]) else 
  if tag=3165 then some (quoteOffer s 524287 7827129 0 2 0 [(13,33),(751,6),(5503,23),(8191,30),(10111,14),(131071,8),(524287,30)]) else none
private def state17 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271,33548287,63926143]
private def pick17 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3148 then some (quoteOffer s 2147483647 31288608377 0 2 0 [(43,8),(79,6),(1048573,5),(4194271,6),(33548287,6),(63926143,16),(109051903,6)]) else 
  if tag=1043 then some (quoteOffer s 2147483647 324819428389 0 2 0 [(43,106),(79,66),(1048573,12),(4194271,64),(33548287,52),(63926143,159),(109051903,41)]) else none
private def state18 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271,33548287]
private def pick18 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3290 then some (quoteOffer s 163246231 1533071155 0 4 0 [(13,17),(43,12),(79,35),(6007,12),(1048573,40),(4194271,12)]) else 
  if tag=2684 then some (quoteOffer s 662694817 16897109357 2147483646 256 0 [(13,1090),(43,1807),(499423,1341),(1048573,4029),(49209343,1067)]) else none
private def state19 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271,33554167,63926143]
private def state20 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271,33554167,78908833,109051903]
private def state21 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271,33554167]
private def pick21 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1298 then some (quoteOffer s 1073733343 6926050055 2147483646 16 0 [(13,35),(43,81),(79,35),(16381,73),(499423,41),(1048573,104)]) else 
  if tag=1532 then some (quoteOffer s 631270663 4462375755 2147483646 4 0 [(43,13),(16381,13),(1048573,17),(33554167,34)]) else 
  if tag=461 then some (quoteOffer s 1442576383 16515386965 2147483646 2 0 [(13,14),(43,14),(79,9),(499423,11),(1048573,31),(49209343,9)]) else none
private def state22 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287,1048573,4194271]
private def state23 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071,499423,524287]
private def pick23 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=444 then some (quoteOffer s 13631383 271813381 0 2 0 [(13,11),(43,5),(79,22),(6007,23),(16381,33),(131071,31),(499423,18)]) else 
  if tag=2810 then some (quoteOffer s 20709217 185303325 0 2 0 [(79,5),(16381,23),(131071,12),(499423,12)]) else 
  if tag=1813 then some (quoteOffer s 4579327 64176919 0 2 0 [(13,13),(6007,14),(16381,8),(499423,5),(524287,16),(4194271,8)]) else 
  if tag=884 then some (quoteOffer s 4579327 88909857 0 16 0 [(6007,58),(16381,85),(499423,45),(524287,170),(2588671,35),(4194271,85)]) else none
private def state24 : State := follow initial [11,31,43,61,79,751,1951,6007,8191,15607,16381,131071]
private def pick24 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=864 then some (quoteOffer s 33548287 446635041 0 2 0 [(43,7),(6007,37),(405781,7),(2588671,22),(4194271,54)]) else none
private def state25 : State := follow initial [11,31,43,61,79,751,1951]
private def pick25 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1249 then some (quoteOffer s 249727 1346703 524286 2 0 [(13,5),(5503,5),(8191,21)]) else 
  if tag=570 then some (quoteOffer s 131071 2294745 524286 2 0 [(13,8),(1951,37),(6007,8),(8191,36),(10111,5)]) else none
private def state26 : State := follow initial [11,31,43,61,79,751]
private def state27 : State := follow initial [11,31,43,61,79]
private def pick27 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=10813 then some (quoteOffer s 8191 37845 0 2 0 [(47,6),(79,15),(1951,10),(8191,10)]) else 
  if tag=1249 then some (quoteOffer s 5503 57509 8190 2 0 [(47,8),(79,23),(1951,15)]) else 
  if tag=8819 then some (quoteOffer s 249727 3497321 524286 2 0 [(8191,54)]) else 
  if tag=144 then some (quoteOffer s 131071 2140709 524286 4 0 [(47,31),(1951,69),(8191,66)]) else none
private def state28 : State := follow initial [11,31,43,61,103,487,751,823,5503,6007,8191,9739,131071,262111]
private def state29 : State := follow initial [11,31,43,61,103,487,751,823,5503,6007,8191]
private def pick29 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2285 then some (quoteOffer s 524287 4646693 0 2 0 [(823,12),(8191,18),(15583,10)]) else 
  if tag=1261 then some (quoteOffer s 524287 28143625 0 2 0 [(823,67),(8191,108),(9739,91),(131071,27),(524287,108)]) else 
  if tag=495 then some (quoteOffer s 16777183 336960785 0 2 0 [(5503,11),(6007,28),(16381,41),(4194271,41)]) else none
private def state30 : State := follow initial [11,31,43,61,103,487,751,823]
private def pick30 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3383 then some (quoteOffer s 8191 136773 131070 2 0 [(5,32),(43,9),(487,36),(8191,34)]) else none
private def state31 : State := follow initial [11,31,43,61,103,487,751,1279,2557,5113,5503,8191]
private def pick31 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2130 then some (quoteOffer s 131071 991657 524286 2 0 [(103,19),(8191,16)]) else none
private def state32 : State := follow initial [11,31,43,61,103,487,751,1279,2557,5113,6007,8191,13183,16381,131071,524287,1048573,4194271]
private def state33 : State := follow initial [11,31,43,61,103,487,751,1279,2557,5113,6007,8191,13183]
private def pick33 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=701 then some (quoteOffer s 524287 36828433 0 2 0 [(43,17),(5113,15),(8191,141),(13183,17),(15583,74),(524287,141)]) else 
  if tag=3850 then some (quoteOffer s 25680481 153491843 0 2 0 [(6007,13),(16381,19),(131071,10),(10471423,8)]) else 
  if tag=2823 then some (quoteOffer s 25680481 368098009 0 2 0 [(6007,30),(16381,44),(131071,22),(10471423,18)]) else none
private def state34 : State := follow initial [11,31,43,61,103,487,751,1279,2557,5113]
private def state35 : State := follow initial [11,31,43,61,103,487,751,1279]
private def state36 : State := follow initial [11,31,43,61,103,487]
private def pick36 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2039 then some (quoteOffer s 8191 323845 131070 2 0 [(103,99),(487,84),(859,48),(8191,80)]) else none
private def state37 : State := follow initial [11,31,43,61,103,751,823]
private def state38 : State := follow initial [11,31,43,61]
private def pick38 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=148 then some (quoteOffer s 751 4587 0 2 0 [(5,16),(13,12),(47,5),(43,6),(61,10)]) else 
  if tag=2495 then some (quoteOffer s 859 12953 8190 2 0 [(5,41),(13,35),(47,11),(43,13),(127,10)]) else 
  if tag=637 then some (quoteOffer s 859 11313 8190 4 0 [(5,71),(13,60),(43,22),(61,47),(127,16),(751,16)]) else 
  if tag=2867 then some (quoteOffer s 1663 11279 8190 4 0 [(13,14),(43,17),(127,14),(751,16),(1279,36)]) else 
  if tag=3569 then some (quoteOffer s 1663 28601 8190 256 0 [(43,2662),(487,940),(751,2439),(1279,5730)]) else none
private def state39 : State := follow initial [11,31,43,79,103,127,991,131071,156577,524287]
private def pick39 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2276 then some (quoteOffer s 1051308031 10984866593 2147483646 2 0 [(43,16),(103,13),(127,14),(5010463,11),(33554167,41)]) else none
private def state40 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,745231,2588671,4194271]
private def state41 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,770047,2029567,4194271,16777183,33554167]
private def state42 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,770047,2029567,4194271]
private def pick42 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1181 then some (quoteOffer s 174542761 1290099437 0 2 0 [(43,9),(79,9),(127,15),(210943,10),(770047,12)]) else none
private def state43 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,770047]
private def pick43 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3601 then some (quoteOffer s 11184127 243138561 0 2 0 [(43,7),(79,16),(127,10),(131071,32),(210943,7),(524287,58),(2029567,15)]) else none
private def state44 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,1048573,2029567,2588671,4194271,33554167,82837471]
private def pick44 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3469 then some (quoteOffer s 1051308031 10837463981 2147483646 4 0 [(47,17),(43,17),(127,21),(210943,17),(1048573,41),(33554167,81),(82837471,33)]) else 
  if tag=1377 then some (quoteOffer s 1073733343 15779295741 2147483646 2 0 [(127,15),(1048573,30),(82837471,24)]) else none
private def state45 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,1048573,2029567,2588671,4194271,33554167]
private def pick45 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3611 then some (quoteOffer s 1073733343 15185264881 2147483646 2 0 [(127,15),(1048573,29),(72564391,27)]) else none
private def state46 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287,1048573]
private def state47 : State := follow initial [11,31,43,79,103,127,991,131071,210943,524287]
private def pick47 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1141 then some (quoteOffer s 2069503 18864675 0 4 0 [(79,59),(131071,36),(524287,9)]) else 
  if tag=1222 then some (quoteOffer s 11184127 91788961 0 2 0 [(127,5),(131071,7),(524287,22),(745231,16),(2588671,5)]) else 
  if tag=1018 then some (quoteOffer s 4194271 133313077 0 2 0 [(43,24),(127,24),(524287,32),(745231,23),(4194271,16)]) else 
  if tag=1365 then some (quoteOffer s 16777183 154051131 0 2 0 [(131071,10),(1026667,19),(2029567,10),(2588671,8)]) else 
  if tag=3093 then some (quoteOffer s 16777183 789516253 0 2 0 [(131071,48),(745231,133),(2588671,39),(11184127,142)]) else none
private def state48 : State := follow initial [11,31,43,79,103,127,991,131071,210943]
private def pick48 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=548 then some (quoteOffer s 1284223 17876165 0 2 0 [(47,18),(43,18),(79,28),(991,36),(131071,18)]) else 
  if tag=1549 then some (quoteOffer s 1284223 26382393 0 16 0 [(43,38),(79,327),(127,38),(991,416),(131071,202)]) else 
  if tag=2015 then some (quoteOffer s 2029567 18338485 0 2 0 [(79,29),(131071,18),(1026667,36)]) else none
private def state49 : State := follow initial [11,31,43,79,103,127,991,131071,237631,524287]
private def pick49 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3343 then some (quoteOffer s 4194271 238360645 0 2 0 [(103,18),(131071,15),(237631,32),(699007,43)]) else 
  if tag=1506 then some (quoteOffer s 4194271 65167681 0 2 0 [(103,5),(237631,9),(524287,16),(699007,12),(2029567,5),(4194271,8)]) else none
private def state50 : State := follow initial [11,31,43,79,103,127,991,131071,309823,340903,524287]
private def state51 : State := follow initial [11,31,43,79,103,127,991,131071]
private def pick51 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2910 then some (quoteOffer s 699007 4105707 0 2 0 [(47,22),(43,5),(79,10),(127,7),(991,9)]) else 
  if tag=1234 then some (quoteOffer s 1026667 11660197 0 2 0 [(47,12),(43,12),(79,26),(103,6),(127,12),(991,23),(131071,12),(524287,45)]) else 
  if tag=2638 then some (quoteOffer s 1048573 19816573 0 2 0 [(79,45),(127,18),(991,40),(131071,19),(524287,5)]) else 
  if tag=3948 then some (quoteOffer s 1048573 9165941 0 4 0 [(79,39),(103,9),(127,19),(131071,18),(340903,27)]) else 
  if tag=3539 then some (quoteOffer s 950527 13258797 0 2 0 [(79,21),(103,7),(991,27),(131071,13),(524287,51)]) else 
  if tag=3025 then some (quoteOffer s 770047 43147345 0 2 0 [(43,15),(79,94),(103,24),(127,41),(991,86),(131071,42),(524287,165)]) else 
  if tag=788 then some (quoteOffer s 1026667 10871541 0 2 0 [(79,17),(103,6),(991,22),(131071,11),(524287,42),(1026667,22)]) else 
  if tag=225 then some (quoteOffer s 1284223 82161541 0 2 0 [(79,127),(103,39),(127,5),(131071,79),(340903,121),(524287,20)]) else 
  if tag=3679 then some (quoteOffer s 1284223 24210545 0 2 0 [(79,38),(103,12),(131071,24),(340903,36)]) else 
  if tag=170 then some (quoteOffer s 1048573 18955345 0 2 0 [(79,43),(127,17),(991,38),(131071,19),(524287,5)]) else 
  if tag=3167 then some (quoteOffer s 1284223 25309981 0 2 0 [(79,40),(991,50),(131071,25)]) else 
  if tag=498 then some (quoteOffer s 1048573 22655257 0 2 0 [(79,36),(103,11),(991,45),(131071,22),(699007,5)]) else none
private def state52 : State := follow initial [11,31,43,79,103,127,991,156577]
private def state53 : State := follow initial [11,31,43,79,103,127,991]
private def pick53 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=530 then some (quoteOffer s 524287 2484423 0 2 0 [(47,13),(43,11),(79,6),(103,8),(127,8),(991,5),(524287,10)]) else 
  if tag=3588 then some (quoteOffer s 699007 3692407 0 16 0 [(47,154),(43,36),(79,71),(127,44),(991,59),(524287,113)]) else 
  if tag=2250 then some (quoteOffer s 699007 7693089 0 2 0 [(47,40),(79,21),(991,16),(524287,30)]) else none
private def state54 : State := follow initial [11,31,43,79,103,127,3967]
private def pick54 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1425 then some (quoteOffer s 8191 110665 0 2 0 [(47,12),(79,44),(103,34),(127,9),(8191,28)]) else 
  if tag=3680 then some (quoteOffer s 13183 76755 0 16 0 [(47,65),(79,101),(103,83),(127,47),(8191,150)]) else 
  if tag=3752 then some (quoteOffer s 10111 137233 131070 256 0 [(47,1770),(79,2962),(103,5331),(127,1343),(7933,1108),(8191,4290)]) else 
  if tag=2164 then some (quoteOffer s 16273 104947 0 2 0 [(103,9),(127,9),(7933,7),(8191,26)]) else none
private def state55 : State := follow initial [11,31,43,79,103,157,751,991,6007,131071,340903,524287]
private def state56 : State := follow initial [11,31,43,79,103,157,751,991,6007,131071,517471,524287]
private def state57 : State := follow initial [11,31,43,79,103,157,751,991,6007,131071,524287]
private def pick57 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2530 then some (quoteOffer s 1237441 19565381 0 2 0 [(43,10),(103,15),(157,30),(991,39),(6007,12),(131071,19),(524287,5)]) else 
  if tag=2309 then some (quoteOffer s 2029567 11142633 0 2 0 [(43,7),(157,7),(991,5),(131071,11),(1237441,19)]) else none
private def state58 : State := follow initial [11,31,43,79,103,157,751,991,6007,131071]
private def pick58 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2937 then some (quoteOffer s 16777183 280806957 0 2 0 [(103,28),(6007,30),(311173,9),(524287,6),(4194271,34)]) else none
private def state59 : State := follow initial [11,31,43,79,103,157,751,991]
private def pick59 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1214 then some (quoteOffer s 131071 720479 524286 2 0 [(43,5),(103,14),(157,7),(751,6),(991,5),(8191,11)]) else none
private def state60 : State := follow initial [11,31,43,79,103,157,751,3967]
private def state61 : State := follow initial [11,31,43,79,103,157]
private def pick61 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2142 then some (quoteOffer s 6007 27419 8190 16 0 [(31,50),(43,42),(103,67),(157,41)]) else none
private def state62 : State := follow initial [11,31,43,79,103]
private def pick62 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2425 then some (quoteOffer s 8191 39891 0 2 0 [(47,5),(31,8),(43,8),(79,16),(103,13),(8191,10)]) else 
  if tag=1595 then some (quoteOffer s 8191 99873 0 2 0 [(47,12),(31,10),(79,40),(103,31),(127,8),(8191,25)]) else 
  if tag=2273 then some (quoteOffer s 8191 41261 0 2 0 [(47,6),(79,17),(103,13),(8191,11)]) else 
  if tag=111 then some (quoteOffer s 8191 323233 131070 2 0 [(47,28),(79,128),(103,99),(7873,21),(8191,79)]) else none
private def state63 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,318007]
private def state64 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,420367,524287,840733]
private def pick64 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=604 then some (quoteOffer s 164102143 1425005303 0 2 0 [(127,8),(313,12),(7927,7),(524287,9),(67108351,11)]) else none
private def state65 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,524287,625663]
private def state66 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,524287,699007]
private def pick66 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2955 then some (quoteOffer s 4194271 82150113 0 2 0 [(13,13),(313,34),(7927,33),(131071,13),(524287,20),(699007,15)]) else 
  if tag=2501 then some (quoteOffer s 9924601 73309613 0 2 0 [(524287,18),(699007,14),(4194271,9)]) else 
  if tag=1621 then some (quoteOffer s 9924601 190620769 0 2 0 [(13,8),(524287,46),(699007,35),(4194271,23)]) else none
private def state67 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,524287,770047]
private def state68 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071,524287]
private def pick68 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2577 then some (quoteOffer s 1241551 22187345 0 2 0 [(13,10),(47,16),(43,36),(127,17),(313,17),(7927,28),(131071,22),(524287,6)]) else none
private def state69 : State := follow initial [11,31,43,79,127,157,313,991,7927,131071]
private def state70 : State := follow initial [11,31,43,79,127,157,313,991,8191,107671,131071,3445471]
private def state71 : State := follow initial [11,31,43,79,127,157,313,991,8191,107671,131071,4194271,33554167]
private def state72 : State := follow initial [11,31,43,79,127,157,313,991,8191,107671,262111]
private def state73 : State := follow initial [11,31,43,79,127,157,313,991,8191,107671]
private def pick73 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=657 then some (quoteOffer s 524287 8080497 0 2 0 [(13,10),(47,43),(127,9),(991,16),(8191,31),(107671,10)]) else 
  if tag=1337 then some (quoteOffer s 1048447 15272497 0 2 0 [(13,6),(991,32),(107671,18),(524287,59)]) else 
  if tag=2797 then some (quoteOffer s 1048573 7115771 0 16 0 [(13,62),(47,62),(127,62),(991,113),(107671,67),(1048447,109)]) else 
  if tag=2999 then some (quoteOffer s 1048573 19146037 0 2 0 [(13,7),(991,41),(107671,23),(524287,5),(1048447,37)]) else 
  if tag=3159 then some (quoteOffer s 1241551 8768699 0 2 0 [(991,18),(107671,11),(1048447,17)]) else none
private def state74 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,318007,524287]
private def pick74 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2276 then some (quoteOffer s 16777183 251566051 0 2 0 [(13,10),(43,6),(131071,15),(262111,6),(318007,7),(2029567,16)]) else none
private def state75 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,420367,524287]
private def state76 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,625663,4194271,16777183]
private def pick76 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2043 then some (quoteOffer s 325640191 3356831735 2147483646 2 0 [(127,8),(313,6),(524221,6),(625663,14),(33554167,13)]) else none
private def state77 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,699007,2029567,64946143]
private def state78 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,699007,2029567,67108351]
private def state79 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,699007]
private def pick79 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2149 then some (quoteOffer s 8064757 77262747 0 16 0 [(13,91),(313,38),(131071,91),(524287,148),(699007,111)]) else 
  if tag=2476 then some (quoteOffer s 16777183 286436921 0 2 0 [(13,20),(313,16),(699007,52),(4194271,35)]) else none
private def state80 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,745231]
private def pick80 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1283 then some (quoteOffer s 4579327 131915509 0 16 0 [(13,149),(43,181),(127,197),(313,60),(131071,161),(524287,252),(745231,178)]) else 
  if tag=2501 then some (quoteOffer s 11184127 652123441 0 2 0 [(13,46),(43,8),(127,5),(313,33),(524287,156),(745231,110),(4194271,78)]) else 
  if tag=156 then some (quoteOffer s 4579327 92765283 0 2 0 [(127,5),(131071,7),(524287,23),(745231,16)]) else 
  if tag=1022 then some (quoteOffer s 22368253 258420117 0 2 0 [(13,18),(313,14),(745231,44),(4194271,31)]) else 
  if tag=30 then some (quoteOffer s 22368253 986250313 0 2 0 [(13,67),(313,53),(745231,166),(4194271,118)]) else 
  if tag=4083 then some (quoteOffer s 22368253 923432581 0 2 0 [(13,63),(313,49),(524287,6),(745231,155),(4194271,111)]) else none
private def state81 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,770047,2029567,11184127,22368253,67108351]
private def state82 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,770047,2029567,11184127]
private def state83 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,770047,2029567,13631383,16777183]
private def pick83 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3476 then some (quoteOffer s 441024511 4643264927 2147483646 2 0 [(43,9),(127,5),(313,7),(524221,8),(770047,9),(13631383,11)]) else none
private def state84 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,770047,2029567]
private def pick84 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4002 then some (quoteOffer s 33292033 560592133 0 2 0 [(13,39),(43,8),(127,6),(313,30),(131071,34),(770047,6),(2029567,35)]) else 
  if tag=2184 then some (quoteOffer s 64946143 903749441 0 2 0 [(13,38),(43,13),(127,10),(313,23),(131071,54),(770047,9),(2029567,13)]) else 
  if tag=2202 then some (quoteOffer s 33292033 630220681 0 2 0 [(13,43),(43,9),(313,33),(2029567,39)]) else 
  if tag=361 then some (quoteOffer s 64946143 594045515 0 4 0 [(13,49),(43,17),(313,29),(2029567,16)]) else 
  if tag=1588 then some (quoteOffer s 67108351 536750649 0 2 0 [(13,23),(43,7),(127,6),(313,14),(770047,6)]) else 
  if tag=3822 then some (quoteOffer s 67108351 1311994033 0 2 0 [(13,57),(43,15),(127,15),(313,32),(770047,12),(67108351,10)]) else none
private def state85 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,770047]
private def pick85 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3670 then some (quoteOffer s 8064757 67724349 0 2 0 [(13,10),(43,13),(127,13),(313,5),(131071,10),(524287,17)]) else 
  if tag=719 then some (quoteOffer s 16777183 124277719 0 2 0 [(13,8),(313,8),(4194271,15),(11184127,23)]) else 
  if tag=3064 then some (quoteOffer s 164102143 2819688577 2147483646 2 0 [(43,14),(127,31),(313,26),(524221,5),(524287,14),(770047,28),(67108351,22)]) else 
  if tag=3209 then some (quoteOffer s 16777183 305046561 0 2 0 [(13,21),(313,17),(4194271,37),(11184127,55)]) else none
private def state86 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,941503,2029567,4194271,7532023]
private def pick86 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2018 then some (quoteOffer s 872413567 5811515687 2147483646 2 0 [(127,7),(524221,5),(7532023,25)]) else none
private def state87 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,941503,2029567]
private def pick87 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=807 then some (quoteOffer s 16777183 515973597 0 2 0 [(13,21),(43,8),(127,5),(941503,5),(2029567,32),(4194271,62)]) else 
  if tag=3056 then some (quoteOffer s 13631383 920596093 0 2 0 [(13,38),(43,13),(127,30),(131071,81),(524287,220),(2029567,57)]) else 
  if tag=1579 then some (quoteOffer s 13631383 710398597 0 2 0 [(13,27),(131071,43),(524287,170),(2029567,44),(11184127,128)]) else 
  if tag=1097 then some (quoteOffer s 33554167 419102961 0 2 0 [(13,17),(43,7),(2029567,26)]) else 
  if tag=3272 then some (quoteOffer s 64946143 609390219 0 2 0 [(13,25),(43,9),(127,6),(941503,6),(2029567,8)]) else none
private def state88 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1026667]
private def pick88 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2014 then some (quoteOffer s 4194271 74755059 0 2 0 [(13,11),(313,5),(131071,11),(524287,18),(1026667,10),(2029567,5)]) else 
  if tag=1511 then some (quoteOffer s 16777183 296110545 0 2 0 [(13,20),(313,16),(1026667,37),(2029567,19),(4194271,36)]) else 
  if tag=573 then some (quoteOffer s 32853343 392268633 0 2 0 [(13,26),(313,22),(2029567,25),(4194271,47)]) else 
  if tag=1988 then some (quoteOffer s 33333247 470252021 0 2 0 [(13,18),(313,12),(2029567,29),(4194271,57)]) else none
private def state89 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573,2029567,2069503,64946143,525653761]
private def pick89 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2826 then some (quoteOffer s 8533311487 163325937121 0 2 0 [(13,13),(313,16),(131071,10),(64946143,13)]) else 
  if tag=2430 then some (quoteOffer s 27017595487 634872812485 0 2 0 [(13,11),(313,61),(131071,37),(524221,16)]) else none
private def state90 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573,2029567,2069503,64946143]
private def pick90 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3928 then some (quoteOffer s 2147483647 18447855361 0 2 0 [(13,11),(127,18),(313,8),(131071,11),(2069503,7)]) else none
private def state91 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573,2029567,2069503,67108351,536866807]
private def state92 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573,2029567,2069503,67108351]
private def pick92 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1515 then some (quoteOffer s 2147483647 81732213849 0 2 0 [(13,17),(313,23),(2029567,7),(525653761,78)]) else none
private def state93 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573,2029567]
private def pick93 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=827 then some (quoteOffer s 16426687 166982275 0 2 0 [(13,12),(313,9),(2029567,11),(4194271,20)]) else 
  if tag=1675 then some (quoteOffer s 22368253 1378608253 0 2 0 [(13,92),(47,12),(313,75),(1048573,7),(2029567,85),(4194271,165)]) else 
  if tag=2592 then some (quoteOffer s 16426687 355337105 0 2 0 [(13,24),(313,20),(2029567,22),(4194271,43)]) else 
  if tag=1437 then some (quoteOffer s 33554167 401687689 0 2 0 [(13,15),(47,6),(313,10),(2029567,25)]) else none
private def state94 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287,1048573]
private def state95 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221,524287]
private def pick95 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3790 then some (quoteOffer s 4579327 90274857 0 2 0 [(13,13),(43,16),(127,17),(131071,15),(524287,22),(941503,48)]) else 
  if tag=3385 then some (quoteOffer s 9087103 77670517 0 16 0 [(43,112),(127,112),(524287,149),(4194271,75)]) else none
private def state96 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524221]
private def pick96 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3429 then some (quoteOffer s 1241551 20748737 0 2 0 [(13,10),(47,18),(43,34),(313,15),(991,42),(131071,20)]) else none
private def state97 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,567943]
private def state98 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,625663,699007]
private def state99 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,699007,745231,1048573,22368223]
private def state100 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,699007,745231]
private def pick100 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3207 then some (quoteOffer s 381558271 11422464829 2147483646 2 0 [(1048573,22),(13631383,27),(22368223,16)]) else none
private def state101 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,699007,941503]
private def pick101 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4007 then some (quoteOffer s 4194271 341751997 0 2 0 [(13,14),(524287,82),(699007,62),(941503,182),(2029567,22),(4194271,41)]) else 
  if tag=3225 then some (quoteOffer s 436206367 8462923265 2147483646 2 0 [(13,7),(1048573,16),(7532023,37),(33554167,32)]) else none
private def state102 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,699007]
private def pick102 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2433 then some (quoteOffer s 4194271 606754465 0 2 0 [(13,42),(313,31),(524287,145),(699007,109),(2029567,38),(4194271,73)]) else none
private def state103 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287,770047,1048573]
private def state104 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111,524287]
private def pick104 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1793 then some (quoteOffer s 1241551 22822189 0 2 0 [(13,11),(47,20),(43,38),(127,5),(313,16),(991,46),(131071,22),(524287,6)]) else 
  if tag=2052 then some (quoteOffer s 1107937 28635149 0 2 0 [(13,13),(43,13),(127,6),(991,57),(131071,28),(524287,7),(941503,16)]) else 
  if tag=2161 then some (quoteOffer s 2029567 21738007 0 2 0 [(13,10),(43,10),(131071,21),(941503,12)]) else none
private def state105 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,262111]
private def pick105 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3200 then some (quoteOffer s 941503 6940545 0 2 0 [(13,7),(47,10),(43,11),(127,8),(313,7),(991,14),(131071,7)]) else 
  if tag=680 then some (quoteOffer s 770047 8959323 0 2 0 [(13,5),(43,11),(313,11),(991,18),(131071,9)]) else none
private def state106 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,318007,340903,524287,1048447,2727223,4194271,33554167]
private def state107 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,318007,340903,524287,1048573,2727223,4194271,33554167]
private def state108 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,318007,340903,524287]
private def pick108 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3107 then some (quoteOffer s 160169983 1048246353 0 2 0 [(13,6),(318007,26),(1048573,5),(2727223,13),(4194271,5)]) else none
private def state109 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,318007,524287]
private def pick109 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=9391 then some (quoteOffer s 1048573 8836881 0 2 0 [(13,5),(47,9),(43,10),(991,19),(131071,9)]) else 
  if tag=1917 then some (quoteOffer s 2029567 11196025 0 4 0 [(13,10),(47,21),(43,23),(131071,22),(1048447,43)]) else 
  if tag=5751 then some (quoteOffer s 1107937 11195665 0 16 0 [(13,40),(47,83),(43,91),(991,178),(131071,86)]) else 
  if tag=12248 then some (quoteOffer s 2029567 25974173 0 4 0 [(13,23),(47,43),(43,58),(131071,50),(524287,13),(1048447,100)]) else 
  if tag=13852 then some (quoteOffer s 33554167 355955341 0 2 0 [(13,15),(43,6),(318007,9),(2029567,22)]) else 
  if tag=5957 then some (quoteOffer s 33554167 2906586181 2147483646 2 0 [(13,121),(43,39),(318007,72),(770047,6),(1048573,15),(2029567,180),(33554167,11)]) else none
private def state110 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,318007]
private def pick110 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1572 then some (quoteOffer s 770047 5595429 0 2 0 [(13,5),(47,6),(43,6),(991,12),(8191,22),(131071,6)]) else 
  if tag=948 then some (quoteOffer s 770047 14020849 0 2 0 [(13,12),(43,10),(991,32),(8191,55),(131071,14)]) else none
private def state111 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,340903,524287]
private def pick111 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3210 then some (quoteOffer s 1241551 28266341 0 2 0 [(13,5),(131071,27),(340903,42),(1048447,54)]) else none
private def state112 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,349933,524287]
private def pick112 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=628 then some (quoteOffer s 1048447 14958317 0 4 0 [(991,59),(131071,29),(349933,43),(524287,115)]) else 
  if tag=178 then some (quoteOffer s 1048573 18654833 0 2 0 [(991,37),(131071,18),(349933,27),(524287,5),(1048447,36)]) else none
private def state113 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071,524287]
private def pick113 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1736 then some (quoteOffer s 1048447 5735857 0 2 0 [(13,6),(47,8),(43,8),(127,6),(313,6),(991,12),(131071,6),(524287,22)]) else 
  if tag=3837 then some (quoteOffer s 1048447 6586801 0 256 0 [(43,979),(313,979),(991,1662),(131071,805),(524287,3217)]) else 
  if tag=3977 then some (quoteOffer s 941503 38458741 0 2 0 [(13,13),(313,6),(991,81),(8191,147),(131071,37),(524287,147),(699007,7)]) else 
  if tag=1483 then some (quoteOffer s 745231 37919557 0 2 0 [(13,25),(43,51),(127,7),(313,38),(8191,154),(131071,37),(524287,145),(745231,7)]) else 
  if tag=3527 then some (quoteOffer s 764971 11313969 0 2 0 [(991,23),(8191,44),(131071,11),(524287,44)]) else 
  if tag=3234 then some (quoteOffer s 1048447 6904743 0 16 0 [(43,65),(313,65),(991,109),(131071,53),(524287,211)]) else 
  if tag=524 then some (quoteOffer s 941503 12313081 0 2 0 [(47,17),(43,23),(127,9),(313,11),(991,25),(131071,12),(524287,47)]) else 
  if tag=3797 then some (quoteOffer s 941503 36314557 0 4 0 [(13,50),(43,51),(127,13),(991,163),(8191,278),(131071,70),(524287,278),(941503,39)]) else 
  if tag=1155 then some (quoteOffer s 1026667 32253121 0 16 0 [(13,82),(313,41),(991,544),(8191,985),(131071,247),(524287,985),(1026667,503)]) else 
  if tag=101 then some (quoteOffer s 1048573 6550291 0 2 0 [(13,7),(47,9),(43,9),(127,7),(313,7),(991,13),(131071,7),(1048447,13)]) else 
  if tag=2098 then some (quoteOffer s 1048447 15612453 0 2 0 [(991,31),(131071,15),(524287,60),(567943,14)]) else 
  if tag=2941 then some (quoteOffer s 1048447 43578853 0 16 0 [(991,688),(131071,333),(524287,1330),(567943,307),(1048447,666)]) else 
  if tag=136 then some (quoteOffer s 1048573 7814079 0 2 0 [(43,10),(313,10),(991,16),(131071,8),(1048447,15)]) else 
  if tag=316 then some (quoteOffer s 851863 15388929 0 16 0 [(43,143),(313,143),(991,243),(131071,118),(524287,470)]) else 
  if tag=3654 then some (quoteOffer s 1048573 8120109 0 2 0 [(43,10),(313,10),(991,17),(131071,8),(1048447,16)]) else 
  if tag=3591 then some (quoteOffer s 1048573 15268265 0 2 0 [(13,16),(47,22),(43,24),(127,13),(313,12),(991,31),(131071,15),(1048447,30)]) else 
  if tag=2211 then some (quoteOffer s 1048573 19683337 0 2 0 [(991,39),(131071,19),(524287,5),(567943,18),(1048447,38)]) else 
  if tag=800 then some (quoteOffer s 1048573 8216915 0 16 0 [(991,130),(131071,63),(567943,58),(941503,35),(1048447,126)]) else 
  if tag=416 then some (quoteOffer s 1048573 10029955 0 2 0 [(13,5),(991,21),(131071,10),(1048447,20)]) else 
  if tag=1715 then some (quoteOffer s 1048573 19206325 0 2 0 [(43,23),(313,23),(991,38),(131071,19),(1048447,37)]) else 
  if tag=2359 then some (quoteOffer s 1048573 8521633 0 2 0 [(991,17),(131071,9),(941503,5),(1048447,17)]) else 
  if tag=3884 then some (quoteOffer s 1048573 19708957 0 2 0 [(13,9),(43,26),(313,21),(991,40),(131071,19),(1048447,38)]) else 
  if tag=3079 then some (quoteOffer s 1048573 79093561 0 2 0 [(13,27),(313,12),(991,165),(131071,76),(699007,15),(1048447,151)]) else 
  if tag=3715 then some (quoteOffer s 1048573 66037465 0 2 0 [(13,20),(991,141),(131071,63),(699007,12),(941503,36),(1048447,126)]) else 
  if tag=1119 then some (quoteOffer s 2029567 26143593 0 16 0 [(131071,200),(567943,185),(941503,112),(1048447,399)]) else none
private def state114 : State := follow initial [11,31,43,79,127,157,313,991,8191,131071]
private def pick114 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=432 then some (quoteOffer s 699007 8352145 0 2 0 [(13,8),(47,44),(43,13),(127,9),(313,16),(991,17),(8191,32),(131071,8)]) else 
  if tag=320 then some (quoteOffer s 524287 8889473 0 2 0 [(991,18),(8191,34),(131071,9),(420367,43)]) else 
  if tag=584 then some (quoteOffer s 567943 24559801 0 2 0 [(47,128),(313,53),(991,49),(8191,94),(131071,24),(567943,22)]) else 
  if tag=1068 then some (quoteOffer s 625663 9022457 0 2 0 [(43,30),(127,23),(313,11),(991,18),(8191,35),(131071,9)]) else 
  if tag=1763 then some (quoteOffer s 699007 26510257 0 2 0 [(13,16),(47,138),(313,57),(991,57),(8191,109),(131071,26),(699007,5)]) else 
  if tag=636 then some (quoteOffer s 770047 6733495 0 2 0 [(13,5),(8191,27),(131071,7),(340903,10)]) else 
  if tag=2804 then some (quoteOffer s 770047 11803541 0 2 0 [(991,24),(8191,46),(131071,12),(349933,17)]) else none
private def state115 : State := follow initial [11,31,43,79,127,157,313,991,8191,262111]
private def pick115 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3265 then some (quoteOffer s 524287 2688055 0 2 0 [(47,14),(43,8),(127,8),(313,6),(991,6)]) else 
  if tag=3569 then some (quoteOffer s 524287 3134519 0 2 0 [(13,5),(47,17),(43,10),(127,10),(313,7),(991,7)]) else 
  if tag=2130 then some (quoteOffer s 524287 6965453 0 2 0 [(13,9),(47,38),(43,22),(127,20),(313,14),(991,14),(524287,27)]) else 
  if tag=247 then some (quoteOffer s 524287 8632357 0 2 0 [(13,8),(47,48),(43,9),(991,18),(524287,33)]) else 
  if tag=632 then some (quoteOffer s 524287 8419173 0 2 0 [(13,10),(47,45),(127,10),(313,16),(340903,13),(524287,33)]) else 
  if tag=3958 then some (quoteOffer s 699007 8352745 0 2 0 [(13,8),(47,44),(43,13),(127,9),(313,16),(991,17),(524287,32)]) else 
  if tag=532 then some (quoteOffer s 770047 5596027 0 2 0 [(47,6),(43,6),(991,12),(524287,22)]) else 
  if tag=451 then some (quoteOffer s 524287 28571317 0 2 0 [(47,149),(991,57),(349933,41),(524287,109)]) else 
  if tag=1864 then some (quoteOffer s 567943 8187321 0 4 0 [(47,86),(313,35),(991,33),(524287,63),(567943,15)]) else 
  if tag=2263 then some (quoteOffer s 699007 8837497 0 2 0 [(13,5),(47,46),(313,19),(991,18),(524287,34)]) else none
private def state116 : State := follow initial [11,31,43,79,127,157,313,991,8191]
private def pick116 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1771 then some (quoteOffer s 524287 2092089 0 2 0 [(47,11),(43,6),(127,6),(313,5),(991,5),(8191,8)]) else 
  if tag=2948 then some (quoteOffer s 524287 2614315 0 2 0 [(47,14),(43,8),(127,8),(313,6),(991,6),(8191,10),(524287,10)]) else 
  if tag=3451 then some (quoteOffer s 524287 2961541 0 2 0 [(47,16),(991,6),(8191,12),(524287,12)]) else 
  if tag=3196 then some (quoteOffer s 524287 2910965 0 2 0 [(47,16),(313,7),(8191,12),(340903,5),(524287,12)]) else 
  if tag=1170 then some (quoteOffer s 524287 6939557 0 2 0 [(13,7),(47,38),(8191,28),(340903,11),(524287,27)]) else none
private def state117 : State := follow initial [11,31,43,79,127,157,313,1117,7873,8191]
private def state118 : State := follow initial [11,31,43,79,127,157,313,1117,8191,16381]
private def pick118 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1801 then some (quoteOffer s 318007 1653339 524286 2 0 [(313,5),(1117,12),(23311,9)]) else none
private def state119 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,131071,699007]
private def pick119 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3294 then some (quoteOffer s 22368223 1456985845 0 65536 0 [(47,504680),(1663,3504477),(2503,2328384),(8191,1433039),(63487,300442),(4194271,5691397)]) else none
private def state120 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,131071,1048447,2096893,4194271]
private def pick120 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3344 then some (quoteOffer s 33554167 539942441 0 2 0 [(47,5),(43,15),(127,19),(1663,45),(2503,30),(63487,16)]) else 
  if tag=818 then some (quoteOffer s 36612607 2027688289 0 2 0 [(47,20),(43,35),(127,72),(1663,149),(2503,113),(63487,55),(2096893,8),(33554167,8)]) else none
private def state121 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,131071,1048447,2096893]
private def state122 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,131071,1048447]
private def state123 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,131071]
private def pick123 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3557 then some (quoteOffer s 11184127 177749687 0 2 0 [(43,8),(127,9),(2503,9),(8191,8),(63487,6),(131071,14)]) else 
  if tag=1740 then some (quoteOffer s 11184127 142739963 0 2 0 [(43,7),(127,5),(1663,11),(2503,7),(8191,7),(63487,5),(4194271,18)]) else 
  if tag=2767 then some (quoteOffer s 10172191 395772589 0 2 0 [(43,16),(1663,30),(8191,20),(4194271,48)]) else 
  if tag=3737 then some (quoteOffer s 22368253 188661983 0 2 0 [(1663,14),(2503,10),(4194271,23)]) else 
  if tag=1245 then some (quoteOffer s 22368253 1478325601 0 2 0 [(1663,109),(2503,73),(8191,33),(63487,10),(4194271,177)]) else none
private def state124 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,262111,524221,524287]
private def pick124 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=417 then some (quoteOffer s 6758431 154451329 0 4 0 [(43,56),(127,81),(1663,25),(2503,41),(63487,10),(524287,74)]) else none
private def state125 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,63487,262111]
private def state126 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,253951,262111,312643,507901,524221]
private def pick126 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=841 then some (quoteOffer s 16777183 591395309 0 2 0 [(43,10),(127,11),(2503,34),(507901,10),(2501143,8),(4194271,71)]) else none
private def state127 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,253951,262111,312643,524221,524287]
private def pick127 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=41 then some (quoteOffer s 4194271 517086805 0 2 0 [(2503,26),(131071,31),(253951,255),(699007,93)]) else 
  if tag=3786 then some (quoteOffer s 2501143 27614651 0 2 0 [(43,5),(127,6),(2503,5),(131071,27),(253951,14)]) else 
  if tag=1479 then some (quoteOffer s 4194271 49102269 0 2 0 [(253951,25),(524287,12),(699007,9),(4194271,6)]) else none
private def state128 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,253951,262111,312643]
private def state129 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,253951,262111,507901,524221,524287]
private def pick129 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2706 then some (quoteOffer s 1048573 10913679 0 2 0 [(47,10),(43,12),(127,8),(1663,18),(131071,11)]) else 
  if tag=3125 then some (quoteOffer s 1048573 28590317 0 16 0 [(47,195),(43,249),(127,153),(1663,390),(2503,41),(131071,219)]) else 
  if tag=3478 then some (quoteOffer s 2288287 49456333 0 2 0 [(43,9),(127,19),(1663,59),(2503,8),(131071,48)]) else 
  if tag=3724 then some (quoteOffer s 1073733343 14819179229 2147483646 2 0 [(1048573,28),(22368223,21),(33299911,14)]) else none
private def state130 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,253951,262111]
private def pick130 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2046 then some (quoteOffer s 524287 4075221 0 4 0 [(47,43),(43,28),(127,19),(1663,11),(2503,18)]) else 
  if tag=1855 then some (quoteOffer s 770047 11127845 0 2 0 [(47,15),(43,32),(127,13),(1663,19),(2503,20),(131071,11),(253951,6),(524287,43)]) else 
  if tag=964 then some (quoteOffer s 861031 14816765 0 4 0 [(47,40),(43,44),(127,33),(1663,51),(131071,29),(524287,114)]) else 
  if tag=2736 then some (quoteOffer s 861031 14665413 0 16 0 [(47,156),(43,173),(127,130),(1663,200),(131071,112),(253951,58),(524287,448)]) else 
  if tag=2456 then some (quoteOffer s 861031 18963045 0 2 0 [(43,8),(127,13),(1663,33),(131071,19),(524287,73)]) else 
  if tag=1400 then some (quoteOffer s 861031 18715841 0 2 0 [(43,8),(127,13),(1663,33),(131071,18),(253951,10),(524287,72)]) else 
  if tag=227 then some (quoteOffer s 1048573 30925841 0 2 0 [(127,24),(1663,51),(131071,30),(253951,16)]) else none
private def state131 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191,131071,262111]
private def pick131 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1958 then some (quoteOffer s 524287 2908429 0 2 0 [(47,16),(31,8),(43,10),(127,7),(2503,11)]) else 
  if tag=2643 then some (quoteOffer s 524287 3376791 0 4 0 [(47,36),(31,19),(43,24),(127,16),(2503,25)]) else 
  if tag=895 then some (quoteOffer s 620743 7428789 0 2 0 [(47,39),(31,10),(43,28),(127,16),(1663,12),(2503,15),(131071,8),(524287,29)]) else 
  if tag=1298 then some (quoteOffer s 699007 8854685 0 16 0 [(47,368),(31,92),(43,195),(127,72),(1663,110),(2503,135),(131071,68),(524287,271)]) else 
  if tag=1630 then some (quoteOffer s 620743 7816429 0 2 0 [(47,41),(43,23),(127,22),(1663,12),(131071,8),(524287,30),(620743,7)]) else 
  if tag=992 then some (quoteOffer s 699007 9606973 0 2 0 [(47,50),(43,14),(127,12),(1663,16),(131071,10),(524287,37),(620743,8)]) else none
private def state132 : State := follow initial [11,31,43,79,127,157,313,1663,2503,8191]
private def pick132 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=6881 then some (quoteOffer s 262111 1428715 524286 2 0 [(47,11),(31,6),(43,6),(127,6),(1663,8),(2503,5),(8191,6)]) else 
  if tag=5539 then some (quoteOffer s 699007 7621753 0 2 0 [(47,40),(43,21),(127,10),(1663,12),(2503,15),(8191,30)]) else 
  if tag=10834 then some (quoteOffer s 524287 2276837 0 2 0 [(47,12),(31,7),(43,8),(127,6),(2503,8),(8191,9)]) else 
  if tag=10037 then some (quoteOffer s 312643 3386669 524286 2 0 [(47,18),(43,12),(127,8),(1663,5),(2503,8),(8191,13),(253951,27)]) else 
  if tag=4929 then some (quoteOffer s 338581 1683627 524286 256 0 [(47,1120),(31,695),(43,617),(127,617),(2503,695),(262111,1645)]) else 
  if tag=2013 then some (quoteOffer s 861031 10611045 0 2 0 [(47,15),(43,16),(127,13),(1663,18),(8191,41),(524287,41)]) else 
  if tag=1517 then some (quoteOffer s 524287 2934587 0 2 0 [(47,16),(43,10),(127,7),(2503,7),(8191,12)]) else 
  if tag=3126 then some (quoteOffer s 524221 2063661 524286 4 0 [(47,22),(43,13),(127,12),(2503,10)]) else 
  if tag=13608 then some (quoteOffer s 524287 2809541 0 4 0 [(47,30),(31,16),(43,19),(127,14),(2503,21),(8191,22),(524287,22)]) else 
  if tag=4288 then some (quoteOffer s 507901 1771739 524286 2 0 [(43,6),(127,6),(2503,5),(8191,7)]) else 
  if tag=7534 then some (quoteOffer s 524221 1759795 524286 2 0 [(31,6),(43,6),(127,5),(2503,6)]) else 
  if tag=5482 then some (quoteOffer s 524287 3430037 0 4 0 [(47,36),(43,24),(127,16),(1663,9),(2503,16),(8191,27)]) else 
  if tag=13067 then some (quoteOffer s 699007 7506469 0 2 0 [(47,39),(43,21),(127,10),(1663,12),(2503,15),(8191,29),(131071,8),(524287,29)]) else 
  if tag=5386 then some (quoteOffer s 524287 6419289 0 2 0 [(31,16),(43,24),(127,13),(2503,26),(8191,25),(131071,7),(312643,11),(524287,25)]) else 
  if tag=5953 then some (quoteOffer s 770047 11786421 0 2 0 [(1663,14),(8191,45),(524287,45)]) else 
  if tag=3343 then some (quoteOffer s 861031 12819069 0 2 0 [(43,6),(127,9),(1663,22),(8191,49),(524287,49)]) else 
  if tag=14555 then some (quoteOffer s 861031 11288937 0 2 0 [(127,9),(1663,18),(8191,44),(524287,44)]) else 
  if tag=9157 then some (quoteOffer s 507901 1988503 524286 2 0 [(43,6),(127,6),(2503,5),(8191,8)]) else 
  if tag=5533 then some (quoteOffer s 524221 1966039 524286 2 0 [(31,7),(43,6),(127,6),(2503,7)]) else 
  if tag=15729 then some (quoteOffer s 699007 9384469 0 2 0 [(43,22),(2503,22),(8191,36),(131071,9),(253951,5),(312643,16),(524287,36)]) else 
  if tag=12979 then some (quoteOffer s 770047 9021609 0 2 0 [(47,12),(43,26),(127,11),(1663,15),(2503,17),(8191,35),(131071,9),(524287,35)]) else 
  if tag=9917 then some (quoteOffer s 699007 3886273 0 2 0 [(47,21),(1663,5),(8191,15),(524287,15)]) else 
  if tag=9889 then some (quoteOffer s 524287 2947991 0 2 0 [(47,16),(43,10),(127,8),(2503,7),(524287,12)]) else 
  if tag=14370 then some (quoteOffer s 770047 44905405 0 2 0 [(1663,53),(8191,172),(524287,172),(699007,9)]) else 
  if tag=12105 then some (quoteOffer s 524287 2934735 0 2 0 [(47,16),(43,10),(127,7),(2503,7),(524287,12)]) else 
  if tag=6844 then some (quoteOffer s 861031 12202837 0 2 0 [(8191,47),(131071,12),(312643,20),(524287,47)]) else 
  if tag=15999 then some (quoteOffer s 699007 5074615 0 16 0 [(8191,155),(131071,39),(312643,65),(524287,155)]) else 
  if tag=7956 then some (quoteOffer s 699007 28833085 0 2 0 [(47,150),(1663,34),(8191,111),(131071,28),(524287,110),(699007,6)]) else 
  if tag=15150 then some (quoteOffer s 770047 31221361 0 2 0 [(43,76),(127,21),(1663,54),(2503,70),(8191,120),(131071,30),(524287,120)]) else 
  if tag=8304 then some (quoteOffer s 524287 3430239 0 4 0 [(47,36),(43,24),(127,16),(1663,9),(2503,16),(524287,27)]) else 
  if tag=11605 then some (quoteOffer s 861031 40041049 0 2 0 [(8191,153),(131071,39),(312643,65),(524287,153)]) else none
private def state133 : State := follow initial [11,31,43,79,127,157,313,1663,2503,10663,20023]
private def state134 : State := follow initial [11,31,43,79,127,157,313,1663,2503]
private def pick134 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1707 then some (quoteOffer s 524287 6709885 0 2 0 [(47,35),(43,26),(1663,8),(2503,15),(7873,14),(131071,7),(524287,26)]) else none
private def state135 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,63463,262111]
private def pick135 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3853 then some (quoteOffer s 2288287 17907631 0 2 0 [(43,7),(127,6),(1663,22),(40063,14),(63463,7)]) else none
private def state136 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,63463,524287,770047,1048447]
private def state137 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,63463,524287]
private def pick137 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1190 then some (quoteOffer s 1048573 30540025 0 2 0 [(43,15),(127,22),(1663,51),(40063,24),(63463,11),(524287,8)]) else 
  if tag=1118 then some (quoteOffer s 2069503 26987437 0 2 0 [(43,13),(127,9),(1663,35),(40063,22),(63463,10),(524287,7),(1048447,52)]) else 
  if tag=2722 then some (quoteOffer s 1689607 13493197 0 4 0 [(47,24),(43,29),(1663,35),(40063,22),(63463,10)]) else 
  if tag=1704 then some (quoteOffer s 1689607 144071545 0 16 0 [(43,585),(127,404),(1663,1431),(8191,52),(40063,900),(63463,337)]) else 
  if tag=3926 then some (quoteOffer s 2288287 19893885 0 16 0 [(43,59),(127,48),(1663,187),(40063,125),(63463,59)]) else 
  if tag=1035 then some (quoteOffer s 2069503 29018965 0 16 0 [(127,69),(1663,273),(40063,182),(524287,56),(1048447,443)]) else none
private def state138 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,63463]
private def pick138 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3242 then some (quoteOffer s 770047 12359517 0 2 0 [(47,17),(43,19),(127,14),(1663,21),(8191,48),(40063,10),(63463,5)]) else 
  if tag=3861 then some (quoteOffer s 770047 15905077 0 2 0 [(43,8),(127,12),(1663,27),(8191,61),(40063,13),(63463,6)]) else none
private def state139 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,131071,262111,312643,524221,524287,699007]
private def state140 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,131071,262111,312643,524221,524287]
private def pick140 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11417 then some (quoteOffer s 2501143 18694227 0 2 0 [(40063,15),(131071,18),(524287,5),(1015423,10)]) else 
  if tag=7431 then some (quoteOffer s 1048573 36852229 0 2 0 [(43,7),(127,7),(40063,29),(131071,36),(312643,59)]) else 
  if tag=10240 then some (quoteOffer s 2501143 45980137 0 2 0 [(43,9),(127,9),(40063,36),(131071,44),(524287,11),(1015423,23)]) else none
private def state141 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,131071,262111,312643]
private def state142 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,40063,131071,262111]
private def pick142 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1224 then some (quoteOffer s 524287 7891157 0 2 0 [(47,41),(43,24),(127,22),(1663,13),(7933,32),(40063,7),(131071,8)]) else 
  if tag=3266 then some (quoteOffer s 699007 9720113 0 2 0 [(47,51),(43,12),(127,10),(1663,16),(7933,39),(40063,8),(131071,10)]) else 
  if tag=2190 then some (quoteOffer s 770047 10691813 0 4 0 [(47,39),(43,26),(127,20),(1663,35),(7933,85),(40063,17),(131071,21),(524287,82)]) else 
  if tag=2513 then some (quoteOffer s 1015423 41752189 0 2 0 [(47,78),(43,53),(127,34),(1663,72),(7933,41),(40063,33),(131071,40),(524287,160)]) else 
  if tag=977 then some (quoteOffer s 770047 12694773 0 2 0 [(43,6),(127,9),(1663,22),(7933,51),(40063,10),(131071,13),(524287,49)]) else 
  if tag=2113 then some (quoteOffer s 770047 16470177 0 2 0 [(127,13),(1663,27),(40063,13),(131071,16),(524287,63)]) else 
  if tag=2734 then some (quoteOffer s 1015423 17514501 0 2 0 [(43,8),(127,12),(1663,30),(40063,14),(131071,17),(524287,67)]) else 
  if tag=1707 then some (quoteOffer s 1026667 49454713 0 2 0 [(47,41),(43,56),(127,34),(1663,84),(40063,39),(131071,48),(524287,189),(1015423,25)]) else 
  if tag=3772 then some (quoteOffer s 1048573 10155487 0 2 0 [(47,14),(1663,12),(7933,14),(40063,8),(131071,10)]) else 
  if tag=3279 then some (quoteOffer s 1048573 10892163 0 2 0 [(43,6),(127,8),(1663,18),(40063,9),(131071,11),(1015423,6)]) else 
  if tag=790 then some (quoteOffer s 1048573 15331505 0 2 0 [(1663,19),(40063,12),(131071,15),(1015423,8)]) else 
  if tag=450 then some (quoteOffer s 1048573 30710457 0 2 0 [(127,23),(1663,50),(40063,24),(131071,30),(682237,6)]) else 
  if tag=3519 then some (quoteOffer s 1048573 28516537 0 2 0 [(43,11),(127,19),(1663,49),(40063,23),(131071,28),(1015423,15)]) else 
  if tag=3888 then some (quoteOffer s 1048573 21111129 0 2 0 [(1663,25),(40063,17),(131071,21),(1015423,11),(1026667,42)]) else none
private def state143 : State := follow initial [11,31,43,79,127,157,313,1663,3967,7933,8191,63463]
private def pick143 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2470 then some (quoteOffer s 131071 2338773 524286 2 0 [(47,20),(43,7),(127,16),(313,14),(1663,11),(8191,36)]) else 
  if tag=1349 then some (quoteOffer s 312643 3454805 524286 2 0 [(47,18),(43,10),(127,24),(313,21),(1663,5),(8191,14)]) else 
  if tag=1655 then some (quoteOffer s 524221 2068139 524286 2 0 [(47,11),(43,6),(127,6),(313,5)]) else 
  if tag=2127 then some (quoteOffer s 524287 3344061 0 2 0 [(47,18),(8191,13),(524287,13)]) else 
  if tag=731 then some (quoteOffer s 524221 4588861 524286 2 0 [(47,24),(43,14),(127,13),(313,10),(1663,7),(131071,5)]) else 
  if tag=1474 then some (quoteOffer s 770047 16193721 0 2 0 [(127,13),(1663,27),(107671,19),(131071,16),(524287,62)]) else none
private def state144 : State := follow initial [11,31,43,79,127,157,313,1663,5503,5827,8191,16381,131071,524287,1397761]
private def state145 : State := follow initial [11,31,43,79,127,157,313,1663,5503,5827,8191,16381,131071,524287,3405823]
private def pick145 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3125 then some (quoteOffer s 13779511 86762217 0 2 0 [(127,8),(313,5),(5827,8),(16381,11),(131071,6),(524287,21)]) else 
  if tag=1115 then some (quoteOffer s 23680927 359373153 0 2 0 [(127,11),(313,20),(5503,11),(16381,43),(4194271,43)]) else 
  if tag=541 then some (quoteOffer s 13779511 92673945 0 16 0 [(127,66),(5827,60),(16381,89),(131071,51),(524287,177)]) else 
  if tag=1891 then some (quoteOffer s 33548287 490782213 0 2 0 [(127,15),(313,28),(5503,14),(5827,5),(16381,21),(4194271,59)]) else none
private def state146 : State := follow initial [11,31,43,79,127,157,313,1663,5503,5827,8191,16381,131071,524287]
private def pick146 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3763 then some (quoteOffer s 6758431 77526251 0 2 0 [(127,7),(1663,8),(5827,9),(16381,10),(131071,5),(524287,19)]) else 
  if tag=149 then some (quoteOffer s 13779511 77485673 0 2 0 [(127,7),(1663,8),(5827,9),(16381,10),(524287,19),(4194271,10)]) else 
  if tag=2072 then some (quoteOffer s 16777183 148711575 0 256 0 [(127,572),(1663,1398),(16381,2270),(3647701,653),(4194271,2270)]) else 
  if tag=1336 then some (quoteOffer s 13779511 97756697 0 16 0 [(313,39),(16381,94),(524287,187),(4194271,94)]) else 
  if tag=107 then some (quoteOffer s 13779511 162288997 0 2 0 [(127,15),(1663,17),(5827,18),(16381,20),(524287,39),(4194271,20)]) else none
private def state147 : State := follow initial [11,31,43,79,127,157,313,1663,5503]
private def pick147 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3508 then some (quoteOffer s 1689607 13523709 0 2 0 [(127,5),(313,10),(1663,16),(5503,7),(5827,8),(131071,13)]) else 
  if tag=3747 then some (quoteOffer s 770047 17742541 0 2 0 [(47,12),(1663,21),(16381,12),(40063,14),(131071,17),(524287,68)]) else none
private def state148 : State := follow initial [11,31,43,79,127,157,313,1663]
private def pick148 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2816 then some (quoteOffer s 262111 3336065 524286 16 0 [(47,225),(43,77),(127,77),(1663,118),(7933,106),(8191,102)]) else 
  if tag=3775 then some (quoteOffer s 131071 1027943 524286 2 0 [(47,8),(127,7),(313,7),(1663,6),(7933,5),(8191,16)]) else 
  if tag=1475 then some (quoteOffer s 524287 2866757 0 2 0 [(47,15),(43,9),(127,9),(7933,12),(8191,11)]) else 
  if tag=1607 then some (quoteOffer s 524221 4052401 524286 2 0 [(47,22),(43,12),(127,12),(1663,6),(7933,16)]) else 
  if tag=2660 then some (quoteOffer s 131071 1215169 524286 2 0 [(47,9),(1663,7),(7933,5),(8191,19)]) else 
  if tag=2394 then some (quoteOffer s 524287 3347417 0 2 0 [(43,10),(127,10),(7933,14),(8191,13),(312643,6)]) else 
  if tag=91 then some (quoteOffer s 699007 7305497 0 2 0 [(47,38),(43,9),(127,8),(1663,11),(7933,29),(8191,28),(40063,6),(131071,7),(524287,28)]) else 
  if tag=1551 then some (quoteOffer s 524221 4392961 524286 2 0 [(43,13),(127,13),(7933,18),(312643,8)]) else 
  if tag=70 then some (quoteOffer s 699007 9042377 0 2 0 [(7933,36),(8191,35),(40063,8),(131071,9),(312643,15),(524287,35)]) else 
  if tag=943 then some (quoteOffer s 682237 3780727 0 2 0 [(47,20),(127,5),(1663,5),(8191,15),(524287,15)]) else 
  if tag=324 then some (quoteOffer s 699007 22609213 0 2 0 [(47,118),(1663,27),(7933,90),(8191,87),(40063,18),(131071,22),(524287,87),(699007,5)]) else 
  if tag=2353 then some (quoteOffer s 524287 2866899 0 2 0 [(47,15),(43,9),(127,9),(7933,12),(524287,11)]) else 
  if tag=2768 then some (quoteOffer s 1015423 4853949 0 2 0 [(8191,19),(131071,5),(312643,8),(524287,19)]) else 
  if tag=3206 then some (quoteOffer s 1015423 11194309 0 2 0 [(8191,43),(40063,9),(131071,11),(312643,18),(524287,43),(1015423,6)]) else none
private def state149 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,7933,20023,131071,160183,524287]
private def state150 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,7933,20023,131071]
private def pick150 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1020 then some (quoteOffer s 770047 4527527 0 4 0 [(47,13),(43,9),(7933,36),(20023,15),(131071,9),(524287,35)]) else none
private def state151 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,7933,26407,52813,131071,524287,1015423]
private def pick151 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=417 then some (quoteOffer s 20234251 683617253 0 2 0 [(47,9),(43,11),(2503,40),(52813,26),(131071,41)]) else none
private def state152 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,7933,26407,52813,131071,524287]
private def pick152 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=957 then some (quoteOffer s 20234251 1582924693 0 2 0 [(47,22),(43,79),(2503,90),(7933,70),(52813,59),(131071,95)]) else none
private def state153 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,7933,26407]
private def pick153 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2740 then some (quoteOffer s 770047 3669929 0 2 0 [(47,5),(43,9),(2503,9),(7933,15),(524287,14)]) else none
private def state154 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,16381,126943]
private def state155 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,16381,131071,524287,2031103,4194271]
private def pick155 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=51 then some (quoteOffer s 290699263 5098012473 2147483646 4 0 [(47,27),(43,51),(3301,45),(16381,51),(2031103,27),(82018303,63)]) else 
  if tag=3747 then some (quoteOffer s 290699263 2549912605 2147483646 2 0 [(47,9),(43,12),(3301,5),(2031103,8),(33554167,10),(82018303,16)]) else none
private def state156 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,16381,131071,524287]
private def pick156 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2541 then some (quoteOffer s 16777183 1220415517 0 2 0 [(43,17),(2503,73),(3967,10),(16381,146),(4194271,146)]) else 
  if tag=3521 then some (quoteOffer s 16777183 302609605 0 2 0 [(47,23),(43,14),(2503,24),(3301,16),(16381,37),(131071,19)]) else 
  if tag=377 then some (quoteOffer s 16777183 300407225 0 2 0 [(47,23),(43,14),(2503,24),(3301,16),(16381,36),(131071,18)]) else 
  if tag=1449 then some (quoteOffer s 20234251 390696965 0 2 0 [(47,20),(43,7),(2503,22),(3301,20),(16381,47),(131071,24)]) else none
private def state157 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,20023,126943,131071,262111]
private def pick157 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2182 then some (quoteOffer s 16777183 174890507 0 2 0 [(47,9),(43,7),(3301,9),(20023,20),(131071,11)]) else none
private def state158 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,20023,126943,131071,524287,770047]
private def pick158 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=886 then some (quoteOffer s 1059584671 11856200489 2147483646 2 0 [(1048573,23),(16248703,23),(33554167,45)]) else none
private def state159 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,20023,126943]
private def pick159 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=423 then some (quoteOffer s 770047 6049185 0 2 0 [(47,7),(43,6),(3301,5),(8191,24),(20023,10),(131071,6)]) else 
  if tag=2648 then some (quoteOffer s 524287 26165917 0 2 0 [(47,136),(43,17),(3301,22),(8191,100),(126943,7),(160183,82)]) else 
  if tag=2382 then some (quoteOffer s 1048573 9891501 0 2 0 [(47,12),(43,8),(3301,8),(20023,16),(131071,10)]) else 
  if tag=845 then some (quoteOffer s 1048573 25888265 0 2 0 [(47,36),(43,15),(3301,16),(20023,41),(126943,7),(131071,25)]) else 
  if tag=2514 then some (quoteOffer s 1048573 16083397 0 2 0 [(47,21),(43,12),(3301,13),(160183,51),(1048447,31)]) else none
private def state160 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,20023,131071,160183,262111,524287]
private def state161 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,20023,131071,160183]
private def pick161 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1464 then some (quoteOffer s 770047 4745657 0 2 0 [(47,5),(43,5),(3967,10),(8191,19),(131071,5),(160183,15)]) else 
  if tag=3568 then some (quoteOffer s 1281463 9547205 0 4 0 [(47,23),(43,15),(3301,16),(3967,38),(131071,19)]) else 
  if tag=4064 then some (quoteOffer s 1048573 7044055 0 2 0 [(47,8),(43,6),(3301,6),(3967,14),(131071,7),(160183,22)]) else 
  if tag=1539 then some (quoteOffer s 770047 11451705 0 2 0 [(3967,23),(8191,44),(131071,11),(160183,36)]) else 
  if tag=1934 then some (quoteOffer s 1281463 16932069 0 2 0 [(47,22),(43,12),(3301,14),(3967,34),(131071,17),(524287,5),(1048447,33)]) else 
  if tag=2373 then some (quoteOffer s 1048573 50794981 0 2 0 [(47,68),(43,31),(3301,41),(3967,101),(131071,49),(160183,159)]) else 
  if tag=1937 then some (quoteOffer s 2031103 10607015 0 16 0 [(47,101),(43,64),(3301,69),(131071,81),(1048447,162)]) else 
  if tag=1105 then some (quoteOffer s 2031103 10140941 0 2 0 [(47,12),(43,8),(3301,9),(131071,10),(1048447,20)]) else 
  if tag=1702 then some (quoteOffer s 2031103 24399557 0 16 0 [(47,252),(43,127),(3301,158),(131071,187),(1048447,373),(2031103,49)]) else 
  if tag=916 then some (quoteOffer s 2031103 23174525 0 2 0 [(47,30),(43,16),(3301,19),(131071,23),(524287,6),(1048447,45),(2031103,6)]) else none
private def state162 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,126943,262111,524287]
private def state163 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287,861031]
private def pick163 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1882 then some (quoteOffer s 1730576383 7383264705 2147483646 2 0 [(47,6),(262111,5),(16777183,5),(440847871,9),(519962623,8)]) else 
  if tag=2899 then some (quoteOffer s 536866807 14585387293 2147483646 2 0 [(47,12),(3967,5),(52813,34),(262111,7),(16777183,10),(440847871,17)]) else 
  if tag=135 then some (quoteOffer s 536866807 6816131009 2147483646 2 0 [(47,5),(52813,16),(262111,5),(16777183,5),(519962623,7)]) else 
  if tag=3714 then some (quoteOffer s 2147483647 11947302673 0 2 0 [(47,10),(262111,6),(16777183,8),(440847871,14),(519962623,12)]) else 
  if tag=2093 then some (quoteOffer s 1730576383 16751784097 2147483646 2 0 [(47,14),(262111,8),(16777183,11),(440847871,19),(519962623,17)]) else 
  if tag=555 then some (quoteOffer s 2147483647 29564049989 0 2 0 [(47,27),(262111,12),(16777183,19),(440847871,34),(519962623,29)]) else 
  if tag=1722 then some (quoteOffer s 2147483647 31402459485 0 2 0 [(47,28),(262111,12),(16777183,20),(440847871,36),(519962623,31)]) else none
private def state164 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287,1048573,4194271,33554167,82018303,158861503]
private def state165 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287,1048573,4194271,33554167,90166183,158861503]
private def state166 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287,1048573,4194271,33554167]
private def pick166 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3415 then some (quoteOffer s 656146423 4466277367 2147483646 2 0 [(43,5),(52813,11),(1048573,9),(33554167,17),(519962623,5)]) else 
  if tag=241 then some (quoteOffer s 656146423 4275710857 2147483646 2 0 [(43,7),(3967,7),(52813,10),(1048573,8),(33554167,16)]) else 
  if tag=743 then some (quoteOffer s 656146423 10186072813 2147483646 2 0 [(52813,24),(1048573,19),(33554167,38),(519962623,10)]) else 
  if tag=2932 then some (quoteOffer s 1073733343 5382164343 2147483646 2 0 [(43,6),(52813,14),(1048573,11),(519962623,6)]) else 
  if tag=1199 then some (quoteOffer s 1073733343 6153254987 2147483646 2 0 [(43,6),(52813,16),(1048573,12),(519962623,6)]) else 
  if tag=1952 then some (quoteOffer s 1073733343 46823229049 2147483646 4 0 [(52813,217),(1048573,175),(519962623,91)]) else none
private def state167 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287,1048573,4194271]
private def state168 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111,524287]
private def pick168 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1841 then some (quoteOffer s 4541917 53147129 0 2 0 [(47,10),(43,6),(52813,12),(524287,13),(2031103,14)]) else 
  if tag=3761 then some (quoteOffer s 9928843 466737721 0 2 0 [(47,24),(43,57),(2503,41),(52813,46),(262111,11),(524287,112),(2031103,115),(4194271,56)]) else 
  if tag=3534 then some (quoteOffer s 9928843 174127209 0 2 0 [(43,5),(2503,9),(524287,42),(2031103,43),(4194271,21)]) else none
private def state169 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,262111]
private def state170 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813,131071,524287,770047]
private def state171 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191,26407,52813]
private def pick171 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2702 then some (quoteOffer s 770047 10333745 0 2 0 [(47,10),(43,28),(2503,21),(3967,21),(8191,40),(52813,5),(131071,10)]) else 
  if tag=3052 then some (quoteOffer s 524287 2836997 0 2 0 [(47,15),(43,7),(2503,7),(3967,6),(8191,11),(524287,11)]) else 
  if tag=2723 then some (quoteOffer s 861031 6350491 0 2 0 [(3967,13),(8191,25),(131071,7)]) else 
  if tag=2294 then some (quoteOffer s 524287 8113269 0 2 0 [(47,43),(43,21),(2503,17),(3967,16),(524287,31)]) else 
  if tag=2015 then some (quoteOffer s 1048573 19482065 0 4 0 [(47,34),(43,43),(3967,77),(52813,18),(131071,38),(524287,10),(1048447,75)]) else none
private def state172 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967,8191]
private def pick172 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=417 then some (quoteOffer s 160183 2982581 524286 2 0 [(47,16),(3967,6),(8191,46),(20023,5)]) else 
  if tag=1319 then some (quoteOffer s 131071 1389871 524286 2 0 [(47,8),(8191,22)]) else 
  if tag=22158 then some (quoteOffer s 770047 4261547 0 2 0 [(47,5),(43,10),(2503,10),(3967,9),(524287,17)]) else 
  if tag=24929 then some (quoteOffer s 262111 1997299 524286 2 0 [(47,11),(43,5),(2503,5),(8191,8)]) else 
  if tag=11864 then some (quoteOffer s 524287 3355331 0 2 0 [(47,18),(3967,7),(8191,13),(20023,6),(524287,13)]) else 
  if tag=7245 then some (quoteOffer s 524287 2705163 0 2 0 [(47,15),(3967,6),(8191,11),(160183,9),(524287,11)]) else 
  if tag=3609 then some (quoteOffer s 524287 9868989 0 256 0 [(47,6562),(43,929),(3301,939),(3967,2488),(20023,1972),(131071,1205),(524287,4819)]) else 
  if tag=10681 then some (quoteOffer s 524287 7584721 0 2 0 [(47,40),(43,7),(3301,7),(3967,15),(160183,24),(524287,29)]) else 
  if tag=3859 then some (quoteOffer s 770047 12906089 0 2 0 [(47,17),(43,9),(3301,9),(3967,26),(20023,21),(131071,13),(524287,50)]) else 
  if tag=9724 then some (quoteOffer s 770047 4746087 0 2 0 [(47,5),(43,5),(3967,10),(160183,15),(524287,19)]) else 
  if tag=32611 then some (quoteOffer s 770047 16326497 0 16 0 [(3967,258),(20023,204),(131071,125),(524287,499)]) else none
private def state173 : State := follow initial [11,31,43,79,127,157,313,2503,3301,3967]
private def pick173 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1015 then some (quoteOffer s 682237 20561293 0 2 0 [(47,107),(43,14),(3301,17),(7933,81),(160183,65),(524287,79)]) else none
private def state174 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191,16381,20023]
private def pick174 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1775 then some (quoteOffer s 160183 3112929 524286 2 0 [(47,17),(31,50),(20023,5)]) else 
  if tag=3283 then some (quoteOffer s 770047 7311113 0 4 0 [(47,13),(3301,12),(16381,10),(20023,23),(131071,14),(524287,56)]) else none
private def state175 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191,20023,23311,26407,131071,524287]
private def state176 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191,20023,23311,26407]
private def pick176 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3657 then some (quoteOffer s 524287 7009237 0 2 0 [(8191,27),(20023,11),(23311,38),(524287,27)]) else none
private def state177 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191,20023,26407,52813,63487,131071,160183]
private def state178 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191,20023,26407,52813]
private def pick178 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=800 then some (quoteOffer s 160183 914279 524286 2 0 [(47,5),(31,15),(8191,14)]) else 
  if tag=3656 then some (quoteOffer s 160183 9974233 524286 16 0 [(47,415),(8191,1218),(20023,125)]) else 
  if tag=2756 then some (quoteOffer s 160183 6676489 524286 2 0 [(47,35),(31,106),(8191,102),(160183,21)]) else 
  if tag=3961 then some (quoteOffer s 253951 10223197 524286 2 0 [(47,54),(31,14),(8191,157),(131071,10),(160183,32)]) else 
  if tag=1060 then some (quoteOffer s 524287 8236405 0 2 0 [(47,43),(8191,32),(20023,13),(131071,8),(524287,32)]) else 
  if tag=172 then some (quoteOffer s 524287 3243377 0 16 0 [(47,135),(8191,99),(160183,81),(524287,99)]) else 
  if tag=138 then some (quoteOffer s 507901 4188297 524286 2 0 [(47,22),(8191,16),(160183,14)]) else 
  if tag=702 then some (quoteOffer s 262111 11010085 524286 256 0 [(47,7321),(20023,2200),(131071,1345),(253951,11099),(262111,10754)]) else 
  if tag=4074 then some (quoteOffer s 524287 3004227 0 2 0 [(47,16),(8191,12),(160183,10),(524287,12)]) else none
private def state179 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5503,8191]
private def pick179 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2206 then some (quoteOffer s 131071 777455 524286 16 0 [(47,33),(31,98),(8191,95),(20023,156)]) else 
  if tag=3426 then some (quoteOffer s 160183 2961529 524286 2 0 [(47,16),(8191,46),(160183,10)]) else none
private def state180 : State := follow initial [11,31,43,79,127,157,313,2503,3301,5827,8191,16381,20023]
private def state181 : State := follow initial [11,31,43,79,127,157,313,2503,3301]
private def pick181 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=24 then some (quoteOffer s 16381 197905 131070 2 0 [(47,13),(31,22),(2503,40),(3301,30)]) else none
private def state182 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,16381,524287,572311,1048573]
private def state183 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,16381,524287,625663,1015423]
private def state184 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,16381,524287,770047,1015423,1397761,2795521]
private def pick184 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1557 then some (quoteOffer s 16777183 207138667 0 16 0 [(13,61),(2503,81),(16381,198),(2795521,75)]) else none
private def state185 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,16381,524287,770047]
private def state186 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,16381,524287]
private def pick186 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=24118 then some (quoteOffer s 1491403 12523727 0 2 0 [(13,8),(47,9),(7933,8),(16381,9),(1397761,18)]) else none
private def state187 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287,1281463,33292033]
private def pick187 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3619 then some (quoteOffer s 1576865791 18287617613 2147483646 2 0 [(13,18),(47,11),(5503,26),(7933,9),(8191,7),(524287,11)]) else none
private def state188 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287,1281463,67108351,98554111,128958847]
private def pick188 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2997 then some (quoteOffer s 536866807 48394522849 2147483646 2 0 [(5503,68),(98554111,62),(128958847,47)]) else none
private def state189 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287,1281463,67108351,98554111]
private def pick189 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=615 then some (quoteOffer s 1676465023 18646191325 2147483646 2 0 [(13,15),(127,18),(5503,26),(7933,8),(524287,11)]) else 
  if tag=2673 then some (quoteOffer s 1431308287 18067997137 2147483646 2 0 [(127,17),(5503,26),(98554111,23)]) else 
  if tag=3743 then some (quoteOffer s 865599487 5332539777 2147483646 16 0 [(13,101),(127,51),(5503,75),(7933,38),(524287,95),(98554111,55)]) else 
  if tag=1927 then some (quoteOffer s 2147483647 32952172313 0 2 0 [(13,28),(127,31),(5503,46),(7933,12),(524287,19),(536866807,5)]) else none
private def state190 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287,1281463,67108351]
private def pick190 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2325 then some (quoteOffer s 525558511 4255096851 2147483646 2 0 [(47,6),(127,5),(5503,7),(8191,6),(67108351,32)]) else none
private def state191 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287,1397761]
private def pick191 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3430 then some (quoteOffer s 44728351 379375489 0 2 0 [(13,14),(47,9),(8191,8),(131071,23)]) else 
  if tag=1583 then some (quoteOffer s 44728351 962935929 0 2 0 [(13,36),(47,24),(8191,16),(131071,58)]) else none
private def state192 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,524287]
private def pick192 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1455 then some (quoteOffer s 865599487 5765132863 2147483646 2 0 [(13,7),(127,7),(5503,10),(8191,6),(131071,6),(160183,5),(16777183,7)]) else none
private def state193 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,770047]
private def state194 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1015423,1048447,1281463]
private def pick194 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=2618 then some (quoteOffer s 61674251263 921206310409 0 2 0 [(47,13),(127,15),(5503,20),(131071,54),(1015423,11),(1048447,27)]) else 
  if tag=5257 then some (quoteOffer s 2147483647 12657264297 0 4 0 [(13,24),(47,17),(127,24),(5503,36),(131071,15),(1048447,12)]) else 
  if tag=15155 then some (quoteOffer s 533088607 6691974285 2147483646 2 0 [(13,6),(47,10),(5503,10),(131071,8)]) else 
  if tag=15666 then some (quoteOffer s 2147483647 28501940865 0 2 0 [(127,27),(5503,40),(1048447,14),(1577046271,37)]) else 
  if tag=1738 then some (quoteOffer s 2147483647 15700067863 0 2 0 [(127,15),(5503,22),(1048447,8)]) else 
  if tag=12865 then some (quoteOffer s 2147483647 97974478837 0 2 0 [(13,100),(47,55),(127,92),(5503,136),(131071,64),(1015423,5),(1048447,48)]) else 
  if tag=14759 then some (quoteOffer s 2885156863 19412929037 0 16 0 [(127,146),(1048447,73),(1577046271,197)]) else 
  if tag=8596 then some (quoteOffer s 2885156863 46677690113 0 2 0 [(13,5),(127,44),(1048447,23),(1577046271,60)]) else none
private def state195 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1015423,1281463]
private def pick195 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2378 then some (quoteOffer s 44728351 704778553 0 2 0 [(13,26),(47,17),(8191,12),(131071,43),(1281463,18)]) else none
private def state196 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1015423]
private def pick196 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1675 then some (quoteOffer s 44728351 970547645 0 2 0 [(13,36),(47,14),(131071,58),(1397761,8)]) else none
private def state197 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1048447,1281463,1397761,4194271,33554167]
private def state198 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1048447,1281463]
private def state199 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183,1048447,1397761]
private def state200 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,160183]
private def pick200 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=11409 then some (quoteOffer s 536866807 10141089893 2147483646 2 0 [(127,23),(5503,15),(160183,8),(625663,42),(8123383,8)]) else 
  if tag=8975 then some (quoteOffer s 1431308287 13509416389 2147483646 2 0 [(127,14),(5503,19),(851863,31),(11931223,5)]) else 
  if tag=5617 then some (quoteOffer s 1281357823 16155280629 2147483646 4 0 [(127,44),(5503,47),(8191,11),(160183,25),(8123383,21)]) else 
  if tag=8633 then some (quoteOffer s 2147483647 16813633659 0 2 0 [(47,5),(160183,13),(572311,5),(1048447,8),(128958847,17)]) else none
private def state201 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,770047,41007103,67108351,536866807,1431308287]
private def state202 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,770047,41007103,67108351,536866807,2147483647]
private def state203 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,770047,41007103,67108351,536866807]
private def state204 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,770047,41007103]
private def pick204 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=572 then some (quoteOffer s 2147483647 14488039179 0 2 0 [(13,12),(127,14),(5503,21),(7933,7),(524287,8),(770047,6)]) else 
  if tag=3492 then some (quoteOffer s 2147483647 37334813345 0 2 0 [(13,34),(127,36),(5503,52),(7933,11),(524221,7),(524287,16),(770047,15)]) else none
private def state205 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1015423,3764323]
private def pick205 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1934 then some (quoteOffer s 2147483647 40616616949 0 2 0 [(127,39),(5503,57),(3764323,22)]) else 
  if tag=1244 then some (quoteOffer s 1431308287 7750796989 2147483646 2 0 [(127,9),(5503,11),(524221,6),(3764323,5)]) else 
  if tag=3612 then some (quoteOffer s 536866807 8090488401 2147483646 4 0 [(127,21),(5503,25),(524221,12),(3764323,9)]) else none
private def state206 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1015423,4194271,16777183,33554167,41007103]
private def pick206 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1578 then some (quoteOffer s 2147483647 11221808261 0 2 0 [(13,8),(47,11),(127,11),(5503,16),(16777183,8)]) else 
  if tag=515 then some (quoteOffer s 68235819391 914765688851 0 2 0 [(5503,5),(524221,14),(33554167,5),(257917441,28)]) else 
  if tag=1374 then some (quoteOffer s 2147483647 29435309153 0 2 0 [(13,16),(47,31),(127,28),(5503,41),(524221,6),(16777183,17),(41007103,8)]) else 
  if tag=3079 then some (quoteOffer s 2147483647 13891801395 0 2 0 [(13,9),(47,14),(127,14),(5503,20),(16777183,9)]) else 
  if tag=3149 then some (quoteOffer s 2147483647 16552974795 0 2 0 [(47,5),(127,16),(5503,23),(41007103,5)]) else 
  if tag=1576 then some (quoteOffer s 2147483647 114107059753 0 256 0 [(13,7413),(47,15540),(127,13710),(5503,20250),(524221,2791),(1015423,590),(16777183,7607),(41007103,3756)]) else 
  if tag=2194 then some (quoteOffer s 2147483647 45109171609 0 2 0 [(47,12),(127,43),(5503,63),(41007103,12)]) else none
private def state207 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1015423,5085841]
private def pick207 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2604 then some (quoteOffer s 16777183 250767363 0 2 0 [(13,10),(131071,15),(5085841,25)]) else 
  if tag=2992 then some (quoteOffer s 40686727 400377801 0 2 0 [(13,15),(47,5),(131071,24),(5085841,10)]) else none
private def state208 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1015423]
private def pick208 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1144 then some (quoteOffer s 13631383 123548783 0 2 0 [(13,5),(127,6),(20023,13),(131071,10),(524287,30)]) else 
  if tag=911 then some (quoteOffer s 16777183 507413693 0 2 0 [(13,19),(47,7),(127,18),(20023,50),(131071,44)]) else none
private def state209 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1048573,4194271,19388251,33554167,38776501]
private def pick209 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3600 then some (quoteOffer s 2147477503 16367247413 2147483646 2 0 [(127,16),(5503,23),(77553001,27)]) else none
private def state210 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1048573]
private def pick210 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=983 then some (quoteOffer s 19388251 1380629989 0 2 0 [(131071,83),(5085841,136),(19388251,143)]) else none
private def state211 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1397761,2795521,4194271]
private def pick211 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1819 then some (quoteOffer s 2147483647 17887367855 0 2 0 [(47,7),(7933,6),(2795521,13),(41007103,5),(436204183,21)]) else none
private def state212 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1397761,2795521]
private def pick212 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=271 then some (quoteOffer s 2147483647 16753196185 0 2 0 [(13,15),(7933,6),(131071,7),(524287,10),(2795521,12),(3764323,9)]) else 
  if tag=990 then some (quoteOffer s 19388251 147995239 0 2 0 [(20023,15),(131071,9),(2795521,7),(19388251,16)]) else 
  if tag=853 then some (quoteOffer s 3379331071 47529013829 0 16 0 [(13,311),(131071,125),(524287,218),(2795521,266),(3764323,198)]) else 
  if tag=3195 then some (quoteOffer s 1240848127 16153476841 2147483646 16 0 [(13,162),(47,176),(7933,61),(131071,152),(5591041,46),(16777183,135),(41007103,34)]) else none
private def state213 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1397761]
private def pick213 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3775 then some (quoteOffer s 8329567 620002309 0 4 0 [(13,108),(47,79),(7933,71),(20023,121),(524287,296),(1397761,111),(4194271,148)]) else 
  if tag=2784 then some (quoteOffer s 19388251 174138461 0 256 0 [(131071,1329),(1397761,1994),(19388251,2300)]) else none
private def state214 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287,1491403]
private def pick214 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=211 then some (quoteOffer s 8329567 59662679 0 2 0 [(13,9),(20023,6),(131071,9),(524287,15),(1491403,21)]) else 
  if tag=2721 then some (quoteOffer s 8329567 555535513 0 16 0 [(13,164),(20023,434),(524287,1060),(1491403,1490),(4194271,530)]) else none
private def state215 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,524287]
private def state216 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,572311,1015423]
private def state217 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,625663]
private def pick217 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3573 then some (quoteOffer s 1073733343 5307735925 2147483646 2 0 [(127,7),(5503,9),(524221,5),(625663,17)]) else 
  if tag=1228 then some (quoteOffer s 1073733343 12305119729 2147483646 2 0 [(127,17),(5503,19),(524221,8),(625663,39)]) else none
private def state218 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,770047,1015423]
private def state219 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,770047]
private def state220 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221,1015423]
private def pick220 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3925 then some (quoteOffer s 2289247 35343769 0 2 0 [(13,10),(47,13),(127,12),(20023,56),(131071,34),(1015423,18)]) else 
  if tag=1156 then some (quoteOffer s 3764323 39416233 0 2 0 [(127,16),(20023,16),(131071,38),(1015423,20),(2289247,35)]) else 
  if tag=3589 then some (quoteOffer s 4194271 30243467 0 16 0 [(13,60),(20023,57),(131071,36),(1015423,120),(2795521,174)]) else none
private def state221 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524221]
private def pick221 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=12321 then some (quoteOffer s 1491403 24628341 0 2 0 [(13,28),(47,10),(127,9),(5503,16),(7933,14),(20023,39),(131071,24)]) else 
  if tag=9313 then some (quoteOffer s 2562943 85278997 0 2 0 [(13,61),(47,40),(7933,44),(20023,52),(131071,82),(1397761,123)]) else 
  if tag=9422 then some (quoteOffer s 1491403 83792929 0 2 0 [(13,83),(127,26),(5503,65),(20023,131),(131071,80),(1491403,29)]) else 
  if tag=2620 then some (quoteOffer s 2562943 34365089 0 2 0 [(13,9),(20023,8),(131071,33),(1397761,50),(1491403,12)]) else 
  if tag=14964 then some (quoteOffer s 2562943 33602661 0 2 0 [(13,21),(7933,20),(131071,33),(1397761,49)]) else none
private def state222 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,572311,1015423]
private def pick222 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3484 then some (quoteOffer s 8123383 77455593 0 2 0 [(127,5),(20023,8),(131071,5),(524287,19),(572311,17)]) else 
  if tag=3365 then some (quoteOffer s 8123383 203394869 0 2 0 [(127,9),(20023,20),(131071,17),(524287,49),(572311,45)]) else none
private def state223 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,572311,1048573]
private def pick223 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1155 then some (quoteOffer s 4194271 255403157 0 2 0 [(127,10),(131071,21),(572311,56),(3764323,34)]) else none
private def state224 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,572311]
private def pick224 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1403 then some (quoteOffer s 5085841 121558813 0 2 0 [(20023,12),(524287,29),(572311,27),(1491403,41),(4194271,15)]) else 
  if tag=1605 then some (quoteOffer s 11931223 161746173 0 2 0 [(524287,39),(572311,36),(4194271,20),(5085841,16)]) else none
private def state225 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,625663,1015423]
private def pick225 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3426 then some (quoteOffer s 635673607 34174937461 2147483646 2 0 [(127,41),(5503,56),(262111,6),(625663,107),(33554167,128)]) else none
private def state226 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,770047,1015423,1048573]
private def pick226 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=15009 then some (quoteOffer s 2147483647 53574328925 0 2 0 [(127,51),(5503,75),(131071,11),(262111,10),(770047,9)]) else 
  if tag=10608 then some (quoteOffer s 2885156863 36192534307 0 2 0 [(127,34),(5503,7),(131071,8),(262111,7),(770047,6)]) else none
private def state227 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,770047,1015423,2289247]
private def state228 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,770047,1015423]
private def pick228 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3168 then some (quoteOffer s 5085841 45590961 0 2 0 [(13,13),(20023,10),(131071,7),(524287,11),(1015423,23)]) else 
  if tag=556 then some (quoteOffer s 16777183 420898261 0 2 0 [(13,16),(20023,42),(131071,26),(1397761,38)]) else none
private def state229 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,770047,1048573]
private def state230 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,770047,1397761]
private def state231 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1015423,1048573,1397761,2795521]
private def pick231 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2293 then some (quoteOffer s 41007103 351485719 0 2 0 [(13,13),(47,5),(131071,21),(2795521,16)]) else none
private def state232 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1015423,1048573,1397761]
private def state233 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1015423,1048573]
private def pick233 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1702 then some (quoteOffer s 3764323 201519361 0 4 0 [(13,103),(127,121),(20023,197),(131071,385),(1015423,199)]) else none
private def state234 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1015423,1397761]
private def pick234 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=212 then some (quoteOffer s 3764323 25834881 0 2 0 [(13,7),(20023,7),(131071,25),(524287,7),(1015423,13)]) else 
  if tag=424 then some (quoteOffer s 4194271 67194149 0 2 0 [(13,18),(20023,15),(131071,10),(524287,17),(1015423,34),(2795521,49)]) else none
private def state235 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1048573,1397761,1491403]
private def state236 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287,1048573]
private def pick236 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=609 then some (quoteOffer s 2289247 115039861 0 2 0 [(13,81),(47,38),(127,36),(7933,59),(20023,180),(131071,110)]) else none
private def state237 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,524287]
private def pick237 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=65 then some (quoteOffer s 1491403 27089173 0 2 0 [(13,31),(47,11),(127,10),(5503,17),(7933,16),(20023,43),(131071,26),(524287,7)]) else 
  if tag=2870 then some (quoteOffer s 2562943 19437011 0 2 0 [(13,5),(47,9),(127,8),(20023,13),(131071,19),(524287,5),(1015423,10)]) else 
  if tag=2144 then some (quoteOffer s 2562943 94745461 0 2 0 [(13,67),(47,44),(7933,49),(20023,58),(131071,91),(524287,23),(1397761,136)]) else 
  if tag=1828 then some (quoteOffer s 2562943 115967221 0 2 0 [(13,31),(20023,26),(131071,111),(524287,28),(1397761,166),(1491403,39)]) else 
  if tag=2081 then some (quoteOffer s 3764323 131370169 0 2 0 [(127,49),(20023,56),(131071,126),(524287,32),(1015423,65),(2289247,115)]) else 
  if tag=3153 then some (quoteOffer s 2562943 111996313 0 2 0 [(13,73),(47,8),(7933,64),(131071,107),(524287,27),(1397761,161)]) else 
  if tag=9 then some (quoteOffer s 4194271 31229739 0 4 0 [(524287,15),(1491403,21),(2082391,15),(2795521,45)]) else 
  if tag=2429 then some (quoteOffer s 4194271 32295541 0 2 0 [(13,5),(131071,5),(524287,8),(1491403,11),(2795521,24)]) else none
private def state238 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,262111,572311]
private def state239 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287,572311,770047,1015423,1048447,1048573]
private def state240 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287,572311,770047,1015423,1048447,1144621]
private def state241 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287,572311,770047]
private def pick241 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=8416 then some (quoteOffer s 1144621 26109757 0 2 0 [(127,11),(20023,41),(131071,25),(524287,7),(572311,6),(1048447,50)]) else 
  if tag=4615 then some (quoteOffer s 1144621 38474573 0 16 0 [(127,122),(20023,481),(131071,294),(572311,68),(1015423,152)]) else 
  if tag=6651 then some (quoteOffer s 1144621 37048693 0 2 0 [(127,15),(20023,58),(131071,36),(524287,9),(1015423,19)]) else 
  if tag=12520 then some (quoteOffer s 2562943 66000617 0 2 0 [(131071,63),(524287,16),(572311,15),(1015423,33)]) else none
private def state242 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287,572311]
private def pick242 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=225 then some (quoteOffer s 1048573 15047801 0 2 0 [(47,22),(127,6),(7933,19),(20023,24),(131071,15),(572311,53)]) else 
  if tag=3008 then some (quoteOffer s 1048573 18468989 0 2 0 [(47,9),(127,8),(20023,29),(131071,18),(524287,5),(572311,65),(1015423,10)]) else 
  if tag=520 then some (quoteOffer s 1144621 18337669 0 2 0 [(47,27),(127,8),(7933,23),(20023,29),(131071,18),(524287,5),(572311,5),(1048447,35)]) else 
  if tag=2495 then some (quoteOffer s 1144621 23684069 0 2 0 [(47,10),(127,10),(20023,37),(131071,23),(524287,6),(572311,6),(1015423,12),(1048447,46)]) else 
  if tag=779 then some (quoteOffer s 1491403 23467761 0 2 0 [(47,10),(127,10),(20023,37),(131071,23),(572311,6),(1048447,45)]) else 
  if tag=2953 then some (quoteOffer s 1491403 22929489 0 2 0 [(47,10),(127,10),(20023,36),(131071,22),(524287,6),(1048447,44)]) else 
  if tag=1337 then some (quoteOffer s 2096893 33001605 0 2 0 [(47,14),(127,13),(20023,52),(131071,32),(572311,8),(1015423,17)]) else 
  if tag=40 then some (quoteOffer s 2096893 31946973 0 2 0 [(47,13),(127,13),(20023,50),(131071,31),(524287,8),(1015423,16)]) else 
  if tag=3795 then some (quoteOffer s 1144621 31945513 0 2 0 [(47,13),(127,13),(20023,50),(131071,31),(1015423,16)]) else 
  if tag=568 then some (quoteOffer s 2562943 41084009 0 2 0 [(47,16),(127,17),(20023,28),(131071,40),(572311,9),(1015423,21)]) else 
  if tag=1964 then some (quoteOffer s 2562943 19731117 0 2 0 [(47,9),(127,8),(20023,13),(131071,19),(524287,5),(1015423,10)]) else none
private def state243 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287,770047,1015423,1048447]
private def pick243 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=530 then some (quoteOffer s 1397761 68992993 0 2 0 [(13,68),(127,22),(5503,54),(20023,108),(131071,66),(524287,17),(1015423,34),(1048447,132)]) else 
  if tag=243 then some (quoteOffer s 2096893 91896337 0 2 0 [(13,91),(127,29),(5503,71),(20023,144),(131071,88),(1015423,46)]) else 
  if tag=795 then some (quoteOffer s 2096893 25714805 0 2 0 [(13,7),(20023,41),(131071,25),(524287,7),(1015423,13),(1397761,37)]) else 
  if tag=2411 then some (quoteOffer s 2562943 37082113 0 2 0 [(13,10),(20023,9),(131071,36),(1015423,19),(1397761,54)]) else 
  if tag=3336 then some (quoteOffer s 2289247 36729297 0 2 0 [(13,10),(127,13),(20023,58),(131071,36),(1015423,19)]) else 
  if tag=151 then some (quoteOffer s 2096893 91110853 0 2 0 [(13,24),(20023,143),(131071,87),(524287,22),(1015423,45),(1397761,131)]) else 
  if tag=3088 then some (quoteOffer s 2096893 128789269 0 2 0 [(131071,123),(1015423,64),(1397761,185),(2082391,31)]) else 
  if tag=264 then some (quoteOffer s 2562943 135808141 0 2 0 [(13,19),(131071,130),(1015423,67),(1397761,195)]) else 
  if tag=3942 then some (quoteOffer s 2562943 40835413 0 2 0 [(127,17),(20023,17),(131071,39),(1015423,21),(2289247,36)]) else 
  if tag=409 then some (quoteOffer s 2096893 33427145 0 2 0 [(131071,32),(524287,8),(1015423,17),(1397761,48),(2082391,9)]) else 
  if tag=1822 then some (quoteOffer s 4194271 30239687 0 2 0 [(13,8),(20023,8),(131071,5),(1015423,15),(2795521,22)]) else none
private def state244 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,131071,524287]
private def pick244 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1339 then some (quoteOffer s 1048447 12458097 0 2 0 [(13,13),(47,17),(127,16),(5503,20),(7933,18),(20023,20),(131071,12),(524287,48)]) else 
  if tag=3424 then some (quoteOffer s 1048447 14637573 0 2 0 [(127,22),(5503,21),(20023,23),(131071,14),(524287,56)]) else 
  if tag=745 then some (quoteOffer s 1048447 45793045 0 2 0 [(13,54),(127,61),(5503,72),(7933,24),(20023,72),(131071,44),(524287,175)]) else 
  if tag=1820 then some (quoteOffer s 1048447 43429081 0 2 0 [(13,52),(47,26),(127,63),(5503,73),(20023,68),(131071,42),(524287,166),(1015423,22)]) else 
  if tag=184 then some (quoteOffer s 1048573 14402865 0 2 0 [(13,15),(47,19),(127,19),(5503,23),(7933,21),(20023,23),(131071,14),(1048447,28)]) else 
  if tag=1316 then some (quoteOffer s 1048573 8927413 0 2 0 [(127,13),(5503,13),(20023,14),(131071,9),(1015423,5)]) else 
  if tag=2274 then some (quoteOffer s 1048573 17732065 0 2 0 [(127,27),(5503,24),(20023,28),(131071,17),(524287,5),(1048447,34)]) else 
  if tag=1913 then some (quoteOffer s 1048573 8712363 0 2 0 [(127,13),(5503,13),(20023,14),(131071,9)]) else 
  if tag=1410 then some (quoteOffer s 1048573 9204517 0 2 0 [(13,9),(127,12),(5503,16),(20023,15),(131071,9),(1015423,5)]) else 
  if tag=1267 then some (quoteOffer s 1048573 54871033 0 2 0 [(13,66),(127,73),(5503,86),(7933,28),(20023,86),(131071,53),(524287,14),(1048447,105)]) else 
  if tag=3190 then some (quoteOffer s 1048573 8154969 0 2 0 [(47,5),(127,12),(5503,12),(20023,13),(131071,8),(1015423,5)]) else 
  if tag=2374 then some (quoteOffer s 1048573 16207061 0 2 0 [(47,24),(127,25),(5503,23),(7933,21),(20023,26),(131071,16)]) else 
  if tag=568 then some (quoteOffer s 1241551 17170429 0 2 0 [(13,16),(47,8),(127,21),(5503,29),(20023,27),(131071,17),(524287,5),(1015423,9),(1048447,33)]) else 
  if tag=1598 then some (quoteOffer s 1397761 17066753 0 2 0 [(13,19),(47,22),(127,7),(5503,12),(7933,25),(20023,27),(131071,17),(1048447,33)]) else 
  if tag=1859 then some (quoteOffer s 1397761 22683489 0 2 0 [(127,9),(20023,36),(131071,22),(524287,6),(1015423,12),(1048447,44)]) else 
  if tag=3236 then some (quoteOffer s 1048573 22182969 0 2 0 [(127,35),(5503,30),(20023,35),(131071,22),(524287,6),(1015423,11)]) else 
  if tag=3955 then some (quoteOffer s 1048573 22682753 0 2 0 [(127,35),(5503,30),(20023,36),(131071,22),(1015423,12)]) else 
  if tag=85 then some (quoteOffer s 1397761 11242497 0 2 0 [(127,5),(20023,18),(131071,11),(1048447,22)]) else 
  if tag=2244 then some (quoteOffer s 1048573 21993101 0 2 0 [(127,34),(5503,30),(20023,35),(131071,21)]) else 
  if tag=2191 then some (quoteOffer s 1048573 22996977 0 256 0 [(13,2670),(127,3505),(5503,4919),(20023,4595),(131071,2808),(1015423,1450)]) else 
  if tag=3307 then some (quoteOffer s 1397761 68436169 0 2 0 [(13,83),(127,22),(5503,38),(7933,35),(20023,107),(131071,66),(1048447,131)]) else 
  if tag=922 then some (quoteOffer s 1048573 20246433 0 2 0 [(47,9),(127,31),(5503,27),(20023,32),(131071,20),(1015423,10)]) else 
  if tag=662 then some (quoteOffer s 1397761 21095941 0 2 0 [(13,19),(47,9),(127,8),(5503,18),(20023,33),(131071,21),(1015423,11),(1048447,41)]) else 
  if tag=2397 then some (quoteOffer s 1491403 18014781 0 2 0 [(13,12),(47,10),(7933,11),(20023,29),(131071,18),(1048447,35),(1397761,26)]) else 
  if tag=1864 then some (quoteOffer s 2096893 15545325 0 2 0 [(127,7),(20023,25),(131071,15),(1015423,8)]) else 
  if tag=742 then some (quoteOffer s 2096893 25610317 0 2 0 [(20023,40),(131071,25),(524287,7),(1015423,13),(1397761,37)]) else 
  if tag=2174 then some (quoteOffer s 2096893 25329805 0 2 0 [(20023,40),(131071,25),(1397761,37)]) else 
  if tag=2914 then some (quoteOffer s 2096893 25460013 0 2 0 [(13,17),(7933,15),(20023,40),(131071,25),(1397761,37)]) else 
  if tag=993 then some (quoteOffer s 2096893 11574103 0 4 0 [(47,13),(20023,37),(131071,23),(1015423,12),(1397761,34)]) else 
  if tag=1303 then some (quoteOffer s 1491403 19096665 0 2 0 [(13,6),(20023,31),(131071,19),(1048447,37),(1397761,28),(1491403,7)]) else 
  if tag=2796 then some (quoteOffer s 2562943 38757749 0 2 0 [(131071,37),(1015423,20),(1397761,56)]) else 
  if tag=959 then some (quoteOffer s 2562943 37165721 0 2 0 [(131071,36),(1015423,19),(1397761,54)]) else 
  if tag=2295 then some (quoteOffer s 2096893 38163821 0 2 0 [(127,16),(20023,60),(131071,37),(1015423,19)]) else 
  if tag=2051 then some (quoteOffer s 2562943 15421043 0 2 0 [(131071,15),(1015423,8),(1397761,23)]) else 
  if tag=1144 then some (quoteOffer s 2096893 91308493 0 2 0 [(20023,143),(131071,88),(1397761,131)]) else 
  if tag=2038 then some (quoteOffer s 2082391 27047669 0 2 0 [(131071,26),(1048447,52),(1397761,39),(2082391,7)]) else 
  if tag=641 then some (quoteOffer s 2562943 15007759 0 4 0 [(13,19),(7933,19),(131071,29),(1397761,43)]) else 
  if tag=2012 then some (quoteOffer s 2082391 24195369 0 2 0 [(131071,24),(1015423,12),(1048447,47),(1397761,35),(2082391,6)]) else 
  if tag=3324 then some (quoteOffer s 2096893 26853773 0 2 0 [(13,7),(47,14),(20023,42),(131071,26),(1015423,14),(1397761,39)]) else 
  if tag=3558 then some (quoteOffer s 2562943 139616641 0 2 0 [(131071,134),(1015423,69),(1397761,200)]) else 
  if tag=1216 then some (quoteOffer s 2562943 37031377 0 2 0 [(131071,36),(524287,9),(1015423,19),(1397761,53)]) else 
  if tag=2216 then some (quoteOffer s 2562943 35163093 0 2 0 [(13,22),(7933,21),(131071,34),(1397761,51)]) else none
private def state245 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,262111,524221,524287,1015423,1048573,1281463,164027263]
private def pick245 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2342 then some (quoteOffer s 2147483647 30921650389 0 2 0 [(13,26),(47,24),(127,30),(5503,43),(524221,6)]) else 
  if tag=2448 then some (quoteOffer s 2562719743 20739820103 0 2 0 [(127,20),(5503,29)]) else none
private def state246 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,262111,524221,524287,1015423,1048573]
private def pick246 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3220 then some (quoteOffer s 533088607 4606314709 2147483646 2 0 [(13,10),(127,12),(5503,8),(524221,5),(1048573,9)]) else 
  if tag=531 then some (quoteOffer s 533088607 5287997003 2147483646 2 0 [(127,7),(5503,9),(524221,5),(1048573,10)]) else none
private def state247 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,262111,524221,524287]
private def state248 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,262111,524221]
private def state249 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,262111,524287]
private def pick249 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1108 then some (quoteOffer s 1281463 20753597 0 4 0 [(13,45),(47,48),(127,50),(5503,70),(7933,65),(524287,10)]) else none
private def state250 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183,524287,572311]
private def pick250 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=886 then some (quoteOffer s 1048573 5370757 0 2 0 [(47,8),(7933,8),(160183,17),(572311,19)]) else none
private def state251 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023,160183]
private def pick251 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3279 then some (quoteOffer s 572311 20854285 0 2 0 [(13,24),(47,110),(127,25),(5503,35),(7933,83),(8191,80),(160183,66)]) else 
  if tag=1550 then some (quoteOffer s 770047 33015169 0 2 0 [(13,37),(47,37),(127,39),(5503,56),(7933,131),(160183,104)]) else 
  if tag=3399 then some (quoteOffer s 1048447 4733587 0 2 0 [(13,5),(47,7),(127,7),(5503,7),(7933,7),(160183,15),(524287,19)]) else 
  if tag=13 then some (quoteOffer s 770047 22298869 0 2 0 [(47,30),(7933,88),(8191,86),(160183,70),(572311,78)]) else 
  if tag=841 then some (quoteOffer s 1015423 6865207 0 2 0 [(13,7),(127,9),(5503,11),(7933,5),(160183,22)]) else 
  if tag=3969 then some (quoteOffer s 1048447 5253971 0 16 0 [(127,61),(5503,61),(160183,132),(524287,161)]) else 
  if tag=2206 then some (quoteOffer s 1048447 5593123 0 16 0 [(13,40),(127,61),(5503,68),(160183,140),(524287,171)]) else 
  if tag=3226 then some (quoteOffer s 1015423 8753105 0 2 0 [(8191,34),(160183,28),(572311,31)]) else 
  if tag=4091 then some (quoteOffer s 1015423 9895053 0 2 0 [(47,14),(127,15),(5503,15),(7933,14),(160183,31),(524287,38)]) else 
  if tag=527 then some (quoteOffer s 1048447 5358017 0 4 0 [(13,11),(47,9),(127,16),(5503,17),(160183,34),(524287,41)]) else 
  if tag=2671 then some (quoteOffer s 1048573 5335847 0 2 0 [(13,5),(47,8),(127,8),(5503,8),(7933,8),(160183,17),(1048447,11)]) else 
  if tag=507 then some (quoteOffer s 1048447 12271701 0 4 0 [(127,36),(5503,36),(160183,77),(524287,94),(1015423,13)]) else 
  if tag=2624 then some (quoteOffer s 1048573 6103581 0 2 0 [(127,9),(5503,9),(160183,20),(1048447,12)]) else 
  if tag=2967 then some (quoteOffer s 1015423 12044661 0 2 0 [(127,18),(5503,18),(160183,38),(524287,46)]) else 
  if tag=2005 then some (quoteOffer s 1048447 38917837 0 2 0 [(13,35),(127,41),(5503,71),(160183,122),(524287,149),(1015423,20)]) else 
  if tag=1642 then some (quoteOffer s 1048573 6453845 0 2 0 [(13,6),(127,9),(5503,11),(160183,21),(1048447,13)]) else 
  if tag=3908 then some (quoteOffer s 1015423 10115561 0 2 0 [(8191,39),(160183,32),(572311,36),(1015423,5)]) else 
  if tag=3375 then some (quoteOffer s 1015423 11443901 0 2 0 [(127,17),(5503,17),(160183,36),(524287,44),(1015423,6)]) else 
  if tag=1127 then some (quoteOffer s 1048573 6142823 0 2 0 [(13,7),(47,5),(127,9),(5503,10),(160183,20),(1048447,12)]) else 
  if tag=908 then some (quoteOffer s 1048573 12227185 0 2 0 [(13,13),(47,15),(127,16),(5503,20),(7933,19),(160183,39),(1048447,24)]) else 
  if tag=626 then some (quoteOffer s 1048573 14653889 0 2 0 [(127,21),(5503,21),(160183,46),(1015423,8),(1048447,28)]) else 
  if tag=1790 then some (quoteOffer s 1048573 14561617 0 2 0 [(127,21),(5503,21),(160183,46),(1048447,28)]) else 
  if tag=86 then some (quoteOffer s 1048573 15346097 0 4 0 [(13,27),(127,35),(5503,54),(160183,96),(1015423,16),(1048447,59)]) else 
  if tag=3672 then some (quoteOffer s 1048573 45764965 0 2 0 [(13,52),(127,54),(5503,78),(7933,28),(160183,143),(1048447,88)]) else 
  if tag=2625 then some (quoteOffer s 1241551 14393681 0 2 0 [(13,13),(127,17),(5503,25),(160183,45),(1015423,8),(1048447,28)]) else 
  if tag=302 then some (quoteOffer s 1281463 9391039 0 2 0 [(13,9),(127,12),(5503,16),(1015423,5),(1048447,18)]) else none
private def state252 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503,7933,8191,20023]
private def pick252 (s : State) : Option Offer :=
  let tag := s.den%16381
  if tag=237 then some (quoteOffer s 524287 2168631 0 2 0 [(13,8),(47,12),(5503,8),(7933,9),(8191,9)]) else 
  if tag=5451 then some (quoteOffer s 770047 4458805 0 2 0 [(47,6),(127,7),(5503,7),(7933,18),(8191,18),(20023,7),(131071,5)]) else 
  if tag=3555 then some (quoteOffer s 524287 2815751 0 2 0 [(13,10),(47,15),(127,5),(5503,10),(7933,12),(20023,5)]) else 
  if tag=6134 then some (quoteOffer s 524287 5444765 0 2 0 [(13,18),(47,30),(127,8),(5503,21),(7933,22),(8191,21),(20023,9),(524287,21)]) else 
  if tag=16241 then some (quoteOffer s 1015423 15516289 0 2 0 [(13,17),(47,20),(127,20),(5503,25),(7933,22),(20023,25),(131071,15)]) else 
  if tag=4097 then some (quoteOffer s 1015423 9967153 0 2 0 [(47,15),(7933,13),(8191,39),(20023,16),(131071,10),(572311,35)]) else 
  if tag=13956 then some (quoteOffer s 625663 9765725 0 2 0 [(127,14),(5503,14),(7933,39),(8191,38),(20023,16),(131071,10)]) else 
  if tag=9614 then some (quoteOffer s 770047 10426981 0 16 0 [(13,83),(127,104),(5503,135),(7933,329),(8191,319),(20023,131),(131071,80)]) else 
  if tag=4809 then some (quoteOffer s 524287 6619073 0 2 0 [(13,22),(47,36),(127,9),(5503,25),(7933,27),(20023,11)]) else 
  if tag=10105 then some (quoteOffer s 572311 7354365 0 2 0 [(13,8),(47,40),(127,10),(5503,12),(7933,29),(20023,12),(524287,29)]) else 
  if tag=12768 then some (quoteOffer s 1015423 20238497 0 2 0 [(127,31),(5503,27),(20023,32),(131071,20)]) else 
  if tag=13162 then some (quoteOffer s 1015423 62220373 0 2 0 [(13,75),(127,82),(5503,97),(7933,32),(20023,98),(131071,60)]) else 
  if tag=11479 then some (quoteOffer s 1241551 19179749 0 2 0 [(13,18),(47,9),(127,23),(5503,33),(20023,30),(131071,19),(1015423,10)]) else 
  if tag=245 then some (quoteOffer s 1015423 12151661 0 2 0 [(127,5),(8191,47),(20023,19),(131071,12),(572311,43)]) else 
  if tag=14568 then some (quoteOffer s 770047 4459147 0 2 0 [(47,6),(127,7),(5503,7),(7933,18),(20023,7),(524287,18)]) else 
  if tag=3747 then some (quoteOffer s 1015423 11540449 0 2 0 [(47,6),(127,5),(8191,45),(20023,19),(131071,12),(572311,41),(1015423,6)]) else 
  if tag=5272 then some (quoteOffer s 770047 3942781 0 256 0 [(47,677),(7933,1989),(20023,788),(524287,1926),(572311,1764)]) else 
  if tag=1722 then some (quoteOffer s 1397761 27850789 0 2 0 [(13,26),(127,10),(5503,23),(20023,44),(131071,27),(1015423,14)]) else 
  if tag=5459 then some (quoteOffer s 1015423 9968101 0 2 0 [(47,15),(7933,13),(20023,16),(524287,39),(572311,35)]) else 
  if tag=8088 then some (quoteOffer s 625663 9766637 0 2 0 [(127,14),(5503,14),(7933,39),(20023,16),(524287,38)]) else 
  if tag=8276 then some (quoteOffer s 770047 10427913 0 2 0 [(13,11),(127,13),(5503,17),(7933,42),(20023,17),(524287,40)]) else 
  if tag=935 then some (quoteOffer s 770047 9193049 0 2 0 [(7933,37),(20023,15),(524287,36),(572311,33)]) else 
  if tag=13352 then some (quoteOffer s 2562943 34457861 0 2 0 [(131071,33),(1015423,17),(1397761,50)]) else 
  if tag=2207 then some (quoteOffer s 2562943 33379349 0 2 0 [(13,9),(20023,8),(131071,32),(1015423,17),(1397761,48)]) else 
  if tag=16339 then some (quoteOffer s 2082391 114503389 0 2 0 [(131071,110),(1015423,57),(1397761,164),(2082391,28)]) else 
  if tag=6758 then some (quoteOffer s 2562943 40750561 0 4 0 [(13,12),(131071,78),(1015423,41),(1397761,117)]) else none
private def state253 : State := follow initial [11,31,43,79,127,157,313,2503,3967,5503]
private def pick253 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=4088 then some (quoteOffer s 770047 13097309 0 2 0 [(13,14),(47,18),(127,17),(5503,22),(7933,52),(16381,9)]) else 
  if tag=331 then some (quoteOffer s 39103 441177 131070 256 0 [(3967,1780),(20023,1411)]) else none
private def state254 : State := follow initial [11,31,43,79,127,157,313,3301,3967,5503,7933]
private def state255 : State := follow initial [11,31,43,79,127,157,313]
private def pick255 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=124 then some (quoteOffer s 8191 57497 0 2 0 [(47,5),(31,12),(43,11),(2503,12),(8191,15)]) else 
  if tag=2934 then some (quoteOffer s 8191 80985 0 4 0 [(13,9),(47,13),(31,15),(2503,33),(8191,40)]) else 
  if tag=2009 then some (quoteOffer s 524287 3204267 0 4 0 [(13,9),(47,34),(43,19),(127,19),(313,14),(524287,25)]) else 
  if tag=739 then some (quoteOffer s 8191 185653 131070 2 0 [(313,19),(3301,29),(7933,12),(8191,46)]) else none
private def state256 : State := follow initial [11,31,43,79,127,157]
private def pick256 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=691 then some (quoteOffer s 1663 10659 8190 2 0 [(13,7),(31,11),(43,8),(127,7),(157,9),(751,8)]) else 
  if tag=1250 then some (quoteOffer s 3301 32061 8190 4 0 [(43,47),(157,52),(751,43),(991,33)]) else 
  if tag=2363 then some (quoteOffer s 1117 13273 8190 2 0 [(31,14),(157,11),(751,9)]) else 
  if tag=3093 then some (quoteOffer s 1663 13319 8190 16 0 [(31,108),(43,78),(157,85),(751,71)]) else 
  if tag=506 then some (quoteOffer s 5023 16531 8190 16 0 [(43,97),(751,89),(991,67)]) else none
private def state257 : State := follow initial [11,31,61,79,103,127,157,751,15493]
private def pick257 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2678 then some (quoteOffer s 3191557 16881467 0 2 0 [(11,5),(103,5),(157,7),(751,12),(15493,7),(131071,17)]) else none
private def state258 : State := follow initial [11,31,61,79,103,127,157,751,18127]
private def state259 : State := follow initial [11,31,61,79,103,127,157,751,26161,52321,110527,131071]
private def state260 : State := follow initial [11,31,61,79,103,127,157,751,26161,52321,131071,235813,499711,524287,1886503,4194271]
private def state261 : State := follow initial [11,31,61,79,103,127,157,751,26161,52321,131071,235813]
private def state262 : State := follow initial [11,31,61,79,103,127,157,751,26161]
private def state263 : State := follow initial [11,31,61,79,103,127,157,751,27631]
private def state264 : State := follow initial [11,31,61,79,103,127,157,751,31231,32341,131071]
private def pick264 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2462 then some (quoteOffer s 21986623 302781101 0 16 0 [(11,193),(32341,234),(1048573,106),(4194271,289),(6152191,197)]) else 
  if tag=2972 then some (quoteOffer s 21986623 166395093 0 16 0 [(32341,81),(4194271,159),(6152191,109)]) else none
private def state265 : State := follow initial [11,31,61,79,103,127,157,751,31231]
private def state266 : State := follow initial [11,31,61,79,103,127,157,751]
private def pick266 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1021 then some (quoteOffer s 91621 432053 131070 16 0 [(11,63),(103,66),(127,37),(157,63),(751,37)]) else none
private def state267 : State := follow initial [11,31,61,79,103,127,157,823,8191,15493,524287]
private def state268 : State := follow initial [11,31,61,79,103,127,157,823,8191,15493]
private def pick268 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3189 then some (quoteOffer s 1048447 8442877 0 4 0 [(47,12),(823,41),(15493,35)]) else none
private def state269 : State := follow initial [11,31,61,79,103,127,157,823,8191,16381,258421,524287,770047]
private def pick269 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=745 then some (quoteOffer s 31981567 168783541 0 2 0 [(11,11),(61,6),(127,7),(16381,21),(258421,5),(770047,10)]) else 
  if tag=2585 then some (quoteOffer s 33548287 234243557 0 2 0 [(11,15),(61,7),(127,10),(16381,9),(258421,6),(770047,13)]) else 
  if tag=3354 then some (quoteOffer s 135528271 2516237181 2147483646 2 0 [(11,19),(127,29),(770047,24),(7995391,40)]) else 
  if tag=2949 then some (quoteOffer s 135528271 14350532473 2147483646 2 0 [(11,78),(16381,10),(7995391,225)]) else 
  if tag=1247 then some (quoteOffer s 135528271 14125009417 2147483646 2 0 [(11,77),(258421,7),(7995391,221),(66572383,10)]) else none
private def state270 : State := follow initial [11,31,61,79,103,127,157,823,8191,16381,258421,524287]
private def state271 : State := follow initial [11,31,61,79,103,127,157,823,8191,16381,499711,524287]
private def pick271 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1780 then some (quoteOffer s 1048573 23665849 0 2 0 [(47,18),(11,14),(127,21),(157,17),(823,57),(16381,13),(524287,6)]) else 
  if tag=1363 then some (quoteOffer s 33548287 448049865 0 2 0 [(11,34),(127,14),(16381,14),(499711,29),(770047,20),(1033687,5),(1048573,19)]) else 
  if tag=2469 then some (quoteOffer s 16937953 811566421 0 2 0 [(47,32),(11,42),(16381,97),(499711,51),(638047,159),(1048573,30),(1685503,6)]) else 
  if tag=679 then some (quoteOffer s 33548287 503524277 0 2 0 [(11,38),(499711,32),(770047,22),(1048573,21)]) else 
  if tag=2712 then some (quoteOffer s 33882067 275043003 0 2 0 [(11,12),(499711,18),(770047,5),(1048573,12)]) else none
private def state272 : State := follow initial [11,31,61,79,103,127,157,823,8191,16381,524287]
private def pick272 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1743 then some (quoteOffer s 1033687 44596873 0 4 0 [(47,69),(11,71),(61,62),(127,79),(157,62),(823,212),(16381,48),(524287,341)]) else 
  if tag=119 then some (quoteOffer s 1869352 358915885 0 2 0 [(61,180),(524287,86),(638047,71)]) else none
private def state273 : State := follow initial [11,31,61,79,103,127,157,823,8191,16381]
private def pick273 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=539 then some (quoteOffer s 33882067 267812139 0 2 0 [(127,11),(16381,9),(258421,7),(499711,17)]) else 
  if tag=3351 then some (quoteOffer s 16777183 317723469 0 2 0 [(11,19),(127,10),(16381,38),(306463,33),(770047,19)]) else none
private def state274 : State := follow initial [11,31,61,79,103,127,157,823,8191,27631,131071]
private def pick274 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3591 then some (quoteOffer s 221047 8811625 524286 2 0 [(47,46),(61,71),(823,21),(8191,135),(131071,9)]) else 
  if tag=3822 then some (quoteOffer s 262111 3601937 524286 2 0 [(47,19),(61,29),(823,9),(8191,14)]) else none
private def state275 : State := follow initial [11,31,61,79,103,127,157,823,8191,31231,39877,131071,524287,1048447,2096893]
private def state276 : State := follow initial [11,31,61,79,103,127,157,823,8191,31231,39877,131071,524287]
private def pick276 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3938 then some (quoteOffer s 21986623 259938665 0 2 0 [(47,9),(11,13),(8191,6),(131071,16),(1048573,10)]) else none
private def state277 : State := follow initial [11,31,61,79,103,127,157,823,8191,31231,39877,131071]
private def state278 : State := follow initial [11,31,61,79,103,127,157,823,8191,31231,39877]
private def pick278 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=891 then some (quoteOffer s 524287 7716853 0 2 0 [(47,41),(823,19),(8191,30),(524287,30)]) else none
private def state279 : State := follow initial [11,31,61,79,103,127,157,823,8191,31231]
private def pick279 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=97 then some (quoteOffer s 144847 1982721 524286 4 0 [(47,47),(127,13),(157,33),(823,56),(8191,61)]) else 
  if tag=1029 then some (quoteOffer s 258421 1394479 524286 2 0 [(47,8),(127,5),(157,5),(8191,22)]) else 
  if tag=2984 then some (quoteOffer s 258421 3037549 524286 2 0 [(157,5),(823,8),(8191,47)]) else 
  if tag=453 then some (quoteOffer s 154723 3240093 524286 4 0 [(127,21),(157,21),(8191,99),(154723,21)]) else 
  if tag=1185 then some (quoteOffer s 258421 1450735 524286 256 0 [(47,965),(8191,2834)]) else 
  if tag=2471 then some (quoteOffer s 524221 2003803 524286 2 0 [(47,11),(127,7),(157,7)]) else none
private def state280 : State := follow initial [11,31,61,79,103,127,157,823,8191,39877,42943,131071]
private def pick280 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1816 then some (quoteOffer s 524287 6900953 0 2 0 [(47,36),(823,17),(8191,27),(131071,7),(524287,27)]) else 
  if tag=2656 then some (quoteOffer s 770047 9571253 0 2 0 [(823,23),(8191,37),(131071,10),(524287,37)]) else 
  if tag=1383 then some (quoteOffer s 770047 34704841 0 2 0 [(823,83),(8191,133),(131071,34),(524287,133)]) else none
private def state281 : State := follow initial [11,31,61,79,103,127,157,823,8191,39877]
private def pick281 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3021 then some (quoteOffer s 144847 6062905 524286 2 0 [(47,100),(61,75),(823,57),(8191,93),(131071,6)]) else 
  if tag=157 then some (quoteOffer s 144847 6684565 524286 2 0 [(47,64),(61,83),(8191,103),(131071,7)]) else none
private def state282 : State := follow initial [11,31,61,79,103,127,157,823,8191]
private def pick282 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=2994 then some (quoteOffer s 131071 658957 524286 2 0 [(47,10),(11,8),(61,8),(157,6),(823,11),(8191,11)]) else 
  if tag=2026 then some (quoteOffer s 154723 962135 524286 2 0 [(47,5),(157,8),(823,8),(8191,15),(42943,12)]) else 
  if tag=945 then some (quoteOffer s 221047 1158645 524286 4 0 [(47,13),(61,19),(8191,36)]) else 
  if tag=2300 then some (quoteOffer s 154723 1033797 524286 2 0 [(8191,16),(42943,13)]) else none
private def state283 : State := follow initial [11,31,61,79,103,127,157,823]
private def state284 : State := follow initial [11,31,61,79,103,127,157,1033,5023,8191]
private def pick284 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3954 then some (quoteOffer s 131071 1106675 524286 2 0 [(61,9),(1033,5),(8191,17)]) else 
  if tag=3548 then some (quoteOffer s 524287 34651213 0 4 0 [(127,141),(1033,124),(5023,14),(8191,265),(13183,31),(524287,265)]) else 
  if tag=398 then some (quoteOffer s 131071 3363645 524286 4 0 [(8191,103),(52321,17)]) else none
private def state285 : State := follow initial [11,31,61,79,103,127,157,1033,5023,8263]
private def state286 : State := follow initial [11,31,61,79,103,127,157,1033,8191,8263,13183,16381,31231,66103,131071,524287,4194271]
private def pick286 (s : State) : Option Offer :=
  let tag := s.den%32749
  if tag=5940 then some (quoteOffer s 16777183 164094503 0 2 0 [(127,6),(157,5),(13183,5),(16381,20),(66103,5),(4194271,20)]) else 
  if tag=15558 then some (quoteOffer s 33548287 217205703 0 2 0 [(127,8),(157,8),(13183,6),(16381,6),(66103,8),(4194271,26)]) else none
private def state287 : State := follow initial [11,31,61,79,103,127,157,1033,8191,8263,13183,16381,31231,66103]
private def pick287 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1493 then some (quoteOffer s 8461183 82956175 0 256 0 [(127,1619),(13183,1553),(16381,1267),(131071,699),(524287,2532)]) else 
  if tag=1065 then some (quoteOffer s 13393927 109891443 0 2 0 [(127,6),(16381,14),(131071,8),(524287,27)]) else none
private def state288 : State := follow initial [11,31,61,79,103,127,157,1033,8191,8263]
private def state289 : State := follow initial [11,31,61,79,103,127,157]
private def pick289 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=3125 then some (quoteOffer s 8191 46759 0 2 0 [(11,6),(103,15),(1951,12),(8191,12)]) else 
  if tag=220 then some (quoteOffer s 8191 126097 0 2 0 [(11,12),(103,39),(127,10),(1951,33),(8191,31)]) else 
  if tag=418 then some (quoteOffer s 16381 125987 0 2 0 [(61,17),(103,11),(127,10),(157,9)]) else none
private def state290 : State := follow initial [11,31,61,79,103]
private def pick290 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1371 then some (quoteOffer s 157 3621 0 2 0 [(47,20),(11,8),(61,30),(79,23),(103,18)]) else none
private def state291 : State := follow initial [11,31]
private def pick291 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=212 then some (quoteOffer s 127 2249 0 256 0 [(13,1078),(47,1536),(11,943),(61,2370),(79,7382)]) else 
  if tag=317 then some (quoteOffer s 127 2371 0 2 0 [(5,8),(47,13),(31,10),(103,12)]) else 
  if tag=2366 then some (quoteOffer s 157 1855 0 2 0 [(13,7),(47,10),(11,7),(61,16),(79,12)]) else 
  if tag=1116 then some (quoteOffer s 127 1591 0 2 0 [(5,8),(47,9),(11,7),(61,14),(103,8)]) else 
  if tag=1915 then some (quoteOffer s 127 2701 0 2 0 [(47,15),(11,6),(31,11),(79,70),(103,14)]) else 
  if tag=2852 then some (quoteOffer s 631 3533 0 2 0 [(13,9),(47,19),(31,15),(43,5)]) else 
  if tag=1848 then some (quoteOffer s 571 8161 0 2 0 [(13,20),(47,44),(11,18),(61,17),(127,5),(313,14)]) else none
private def pick292 (s : State) : Option Offer :=
  let tag := s.den%4093
  if tag=1718 then some (quoteOffer s 31 215 126 16 37 [(5,89),(13,68),(31,115)]) else none

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor [state116,state62,state200,state244,state238,state118] := by
  have checked39 : impossible state39 := replay [] True.intro pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro (fun _ => none) state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro (fun _ => none) state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state41] ⟨checked41,True.intro⟩ pick42 state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state42] ⟨checked42,True.intro⟩ pick43 state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [state44] ⟨checked44,True.intro⟩ pick45 state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ (fun _ => none) state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state40,state43,state46] ⟨checked40,checked43,checked46,True.intro⟩ pick47 state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [state47] ⟨checked47,True.intro⟩ pick48 state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [] True.intro (fun _ => none) state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [state39,state48,state49,state50] ⟨checked39,checked48,checked49,checked50,True.intro⟩ pick51 state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [] True.intro (fun _ => none) state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [state51,state52] ⟨checked51,checked52,True.intro⟩ pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro pick54 state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [] True.intro (fun _ => none) state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro (fun _ => none) state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [state55,state56,state57] ⟨checked55,checked56,checked57,True.intro⟩ pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state58] ⟨checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro (fun _ => none) state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state59,state60] ⟨checked59,checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [state53,state54,state61] ⟨checked53,checked54,checked61,True.intro⟩ pick62 state62 (by decide +kernel)
  have checked70 : impossible state70 := replay [] True.intro (fun _ => none) state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [] True.intro (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [state70,state71,state72] ⟨checked70,checked71,checked72,True.intro⟩ pick73 state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [] True.intro pick74 state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro (fun _ => none) state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [] True.intro pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [] True.intro (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [state77,state78] ⟨checked77,checked78,True.intro⟩ pick79 state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro pick80 state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state81] ⟨checked81,True.intro⟩ (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [] True.intro pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state82,state83] ⟨checked82,checked83,True.intro⟩ pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [state84] ⟨checked84,True.intro⟩ pick85 state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [] True.intro pick86 state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [state86] ⟨checked86,True.intro⟩ pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [] True.intro pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [state89] ⟨checked89,True.intro⟩ pick90 state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [] True.intro (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ pick92 state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [state90,state92] ⟨checked90,checked92,True.intro⟩ pick93 state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [state93] ⟨checked93,True.intro⟩ (fun _ => none) state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state76,state79,state80,state85,state87,state88,state94] ⟨checked76,checked79,checked80,checked85,checked87,checked88,checked94,True.intro⟩ pick95 state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state95] ⟨checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro (fun _ => none) state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [] True.intro (fun _ => none) state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [state99] ⟨checked99,True.intro⟩ pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [] True.intro pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [state100,state101] ⟨checked100,checked101,True.intro⟩ pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro (fun _ => none) state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state97,state98,state102,state103] ⟨checked97,checked98,checked102,checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state74,state75,state96,state104] ⟨checked74,checked75,checked96,checked104,True.intro⟩ pick105 state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [] True.intro (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [] True.intro (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [state106,state107] ⟨checked106,checked107,True.intro⟩ pick108 state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro pick109 state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [state108,state109] ⟨checked108,checked109,True.intro⟩ pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [] True.intro pick111 state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro pick113 state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [state105,state110,state111,state112,state113] ⟨checked105,checked110,checked111,checked112,checked113,True.intro⟩ pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro pick115 state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [state73,state114,state115] ⟨checked73,checked114,checked115,True.intro⟩ pick116 state116 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro pick118 state118 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro pick187 state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [] True.intro pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state188] ⟨checked188,True.intro⟩ pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [state189] ⟨checked189,True.intro⟩ pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [] True.intro pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state187,state190,state191] ⟨checked187,checked190,checked191,True.intro⟩ pick192 state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro (fun _ => none) state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [] True.intro pick194 state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [state194,state195] ⟨checked194,checked195,True.intro⟩ pick196 state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [] True.intro (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state197] ⟨checked197,True.intro⟩ (fun _ => none) state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [] True.intro (fun _ => none) state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [state192,state193,state196,state198,state199] ⟨checked192,checked193,checked196,checked198,checked199,True.intro⟩ pick200 state200 (by decide +kernel)
  have checked238 : impossible state238 := replay [] True.intro (fun _ => none) state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro (fun _ => none) state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro (fun _ => none) state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state239,state240] ⟨checked239,checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [state241] ⟨checked241,True.intro⟩ pick242 state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro pick243 state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [state242,state243] ⟨checked242,checked243,True.intro⟩ pick244 state244 (by decide +kernel)
  exact ⟨checked116,checked62,checked200,checked244,checked238,checked118,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor [state38,state148,state221,state69,state186] := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [] True.intro pick1 state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro (fun _ => none) state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2,True.intro⟩ pick3 state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro pick4 state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state1,state3,state4] ⟨checked1,checked3,checked4,True.intro⟩ pick5 state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro pick6 state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state6] ⟨checked6,True.intro⟩ (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state5,state7] ⟨checked5,checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro pick9 state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [] True.intro (fun _ => none) state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro pick11 state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro pick12 state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state10,state11,state12] ⟨checked10,checked11,checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state14] ⟨checked14,True.intro⟩ pick15 state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro pick16 state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state17] ⟨checked17,True.intro⟩ pick18 state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro (fun _ => none) state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state19,state20] ⟨checked19,checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state18,state21] ⟨checked18,checked21,True.intro⟩ (fun _ => none) state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [state22] ⟨checked22,True.intro⟩ pick23 state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state23] ⟨checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state15,state16,state24] ⟨checked15,checked16,checked24,True.intro⟩ pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state9,state13,state25] ⟨checked9,checked13,checked25,True.intro⟩ (fun _ => none) state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state0,state8,state26] ⟨checked0,checked8,checked26,True.intro⟩ pick27 state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro (fun _ => none) state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state28] ⟨checked28,True.intro⟩ pick29 state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [state29] ⟨checked29,True.intro⟩ pick30 state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro pick31 state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro (fun _ => none) state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state32] ⟨checked32,True.intro⟩ pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state31,state33] ⟨checked31,checked33,True.intro⟩ (fun _ => none) state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state34] ⟨checked34,True.intro⟩ (fun _ => none) state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state30,state35] ⟨checked30,checked35,True.intro⟩ pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [state27,state36,state37] ⟨checked27,checked36,checked37,True.intro⟩ pick38 state38 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [] True.intro pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro (fun _ => none) state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [] True.intro (fun _ => none) state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [state65,state66,state67] ⟨checked65,checked66,checked67,True.intro⟩ pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state63,state64,state68] ⟨checked63,checked64,checked68,True.intro⟩ (fun _ => none) state69 (by decide +kernel)
  have checked119 : impossible state119 := replay [] True.intro pick119 state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [] True.intro pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [state120] ⟨checked120,True.intro⟩ (fun _ => none) state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state121] ⟨checked121,True.intro⟩ (fun _ => none) state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [state119,state122] ⟨checked119,checked122,True.intro⟩ pick123 state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [] True.intro pick124 state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [state124] ⟨checked124,True.intro⟩ (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [] True.intro pick126 state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro pick127 state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state126,state127] ⟨checked126,checked127,True.intro⟩ (fun _ => none) state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [] True.intro pick129 state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [state128,state129] ⟨checked128,checked129,True.intro⟩ pick130 state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro pick131 state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [state123,state125,state130,state131] ⟨checked123,checked125,checked130,checked131,True.intro⟩ pick132 state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [state132,state133] ⟨checked132,checked133,True.intro⟩ pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [] True.intro pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [] True.intro (fun _ => none) state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [state136] ⟨checked136,True.intro⟩ pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state135,state137] ⟨checked135,checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro (fun _ => none) state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [state139] ⟨checked139,True.intro⟩ pick140 state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state140] ⟨checked140,True.intro⟩ (fun _ => none) state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [state141] ⟨checked141,True.intro⟩ pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro pick143 state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [] True.intro (fun _ => none) state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro pick145 state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [state144,state145] ⟨checked144,checked145,True.intro⟩ pick146 state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [state146] ⟨checked146,True.intro⟩ pick147 state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [state134,state138,state142,state143,state147] ⟨checked134,checked138,checked142,checked143,checked147,True.intro⟩ pick148 state148 (by decide +kernel)
  have checked182 : impossible state182 := replay [] True.intro (fun _ => none) state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro (fun _ => none) state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro pick184 state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state184] ⟨checked184,True.intro⟩ (fun _ => none) state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [state182,state183,state185] ⟨checked182,checked183,checked185,True.intro⟩ pick186 state186 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state201,state202] ⟨checked201,checked202,True.intro⟩ (fun _ => none) state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [state203] ⟨checked203,True.intro⟩ pick204 state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [] True.intro pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [] True.intro pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [] True.intro pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state205,state206,state207] ⟨checked205,checked206,checked207,True.intro⟩ pick208 state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro pick209 state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state209] ⟨checked209,True.intro⟩ pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [] True.intro pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [state211] ⟨checked211,True.intro⟩ pick212 state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state212] ⟨checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state204,state208,state210,state213,state214] ⟨checked204,checked208,checked210,checked213,checked214,True.intro⟩ (fun _ => none) state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [] True.intro pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state218] ⟨checked218,True.intro⟩ (fun _ => none) state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [] True.intro pick220 state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [state215,state216,state217,state219,state220] ⟨checked215,checked216,checked217,checked219,checked220,True.intro⟩ pick221 state221 (by decide +kernel)
  exact ⟨checked38,checked148,checked221,checked69,checked186,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor [state290,state181,state237,state251,state117,state254] := by
  have checked117 : impossible state117 := replay [] True.intro (fun _ => none) state117 (by decide +kernel)
  have checked149 : impossible state149 := replay [] True.intro (fun _ => none) state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [state149] ⟨checked149,True.intro⟩ pick150 state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [] True.intro pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [state151] ⟨checked151,True.intro⟩ pick152 state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state152] ⟨checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [] True.intro (fun _ => none) state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state155] ⟨checked155,True.intro⟩ pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [] True.intro pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state157,state158] ⟨checked157,checked158,True.intro⟩ pick159 state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [] True.intro (fun _ => none) state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [state160] ⟨checked160,True.intro⟩ pick161 state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro (fun _ => none) state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [] True.intro pick163 state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro (fun _ => none) state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [] True.intro (fun _ => none) state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [state164,state165] ⟨checked164,checked165,True.intro⟩ pick166 state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [state166] ⟨checked166,True.intro⟩ (fun _ => none) state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state163,state167] ⟨checked163,checked167,True.intro⟩ pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [state168] ⟨checked168,True.intro⟩ (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [state162,state169,state170] ⟨checked162,checked169,checked170,True.intro⟩ pick171 state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [state154,state156,state159,state161,state171] ⟨checked154,checked156,checked159,checked161,checked171,True.intro⟩ pick172 state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state150,state153,state172] ⟨checked150,checked153,checked172,True.intro⟩ pick173 state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [] True.intro pick174 state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro (fun _ => none) state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state175] ⟨checked175,True.intro⟩ pick176 state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state177] ⟨checked177,True.intro⟩ pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state174,state176,state178] ⟨checked174,checked176,checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [] True.intro (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state173,state179,state180] ⟨checked173,checked179,checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [state222,state223] ⟨checked222,checked223,True.intro⟩ pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [] True.intro pick225 state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro (fun _ => none) state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [state226,state227] ⟨checked226,checked227,True.intro⟩ pick228 state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [] True.intro (fun _ => none) state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [] True.intro (fun _ => none) state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [] True.intro pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [state231] ⟨checked231,True.intro⟩ (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state232] ⟨checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro pick234 state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [] True.intro (fun _ => none) state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state235] ⟨checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [state224,state225,state228,state229,state230,state233,state234,state236] ⟨checked224,checked225,checked228,checked229,checked230,checked233,checked234,checked236,True.intro⟩ pick237 state237 (by decide +kernel)
  have checked245 : impossible state245 := replay [] True.intro pick245 state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state245] ⟨checked245,True.intro⟩ pick246 state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [state246] ⟨checked246,True.intro⟩ (fun _ => none) state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state247] ⟨checked247,True.intro⟩ (fun _ => none) state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [] True.intro pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [] True.intro pick250 state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state248,state249,state250] ⟨checked248,checked249,checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro (fun _ => none) state254 (by decide +kernel)
  have checked257 : impossible state257 := replay [] True.intro pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [] True.intro (fun _ => none) state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [] True.intro (fun _ => none) state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro (fun _ => none) state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ (fun _ => none) state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [state259,state261] ⟨checked259,checked261,True.intro⟩ (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [] True.intro (fun _ => none) state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro pick264 state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [state264] ⟨checked264,True.intro⟩ (fun _ => none) state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state257,state258,state262,state263,state265] ⟨checked257,checked258,checked262,checked263,checked265,True.intro⟩ pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro (fun _ => none) state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [state267] ⟨checked267,True.intro⟩ pick268 state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ (fun _ => none) state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [state270,state271,state272] ⟨checked270,checked271,checked272,True.intro⟩ pick273 state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro pick274 state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [] True.intro (fun _ => none) state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [state275] ⟨checked275,True.intro⟩ pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state276] ⟨checked276,True.intro⟩ (fun _ => none) state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [state277] ⟨checked277,True.intro⟩ pick278 state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state278] ⟨checked278,True.intro⟩ pick279 state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro pick280 state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [state280] ⟨checked280,True.intro⟩ pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [state268,state273,state274,state279,state281] ⟨checked268,checked273,checked274,checked279,checked281,True.intro⟩ pick282 state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [state282] ⟨checked282,True.intro⟩ (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [] True.intro pick284 state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [] True.intro (fun _ => none) state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [] True.intro pick286 state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [state286] ⟨checked286,True.intro⟩ pick287 state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [state287] ⟨checked287,True.intro⟩ (fun _ => none) state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state266,state283,state284,state285,state288] ⟨checked266,checked283,checked284,checked285,checked288,True.intro⟩ pick289 state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [state289] ⟨checked289,True.intro⟩ pick290 state290 (by decide +kernel)
  exact ⟨checked290,checked181,checked237,checked251,checked117,checked254,True.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked116 : impossible state116 := @group0.1
  have checked62 : impossible state62 := @group0.2.1
  have checked200 : impossible state200 := @group0.2.2.1
  have checked244 : impossible state244 := @group0.2.2.2.1
  have checked238 : impossible state238 := @group0.2.2.2.2.1
  have checked118 : impossible state118 := @group0.2.2.2.2.2.1
  have checked38 : impossible state38 := @group1.1
  have checked148 : impossible state148 := @group1.2.1
  have checked221 : impossible state221 := @group1.2.2.1
  have checked69 : impossible state69 := @group1.2.2.2.1
  have checked186 : impossible state186 := @group1.2.2.2.2.1
  have checked290 : impossible state290 := @group2.1
  have checked181 : impossible state181 := @group2.2.1
  have checked237 : impossible state237 := @group2.2.2.1
  have checked251 : impossible state251 := @group2.2.2.2.1
  have checked117 : impossible state117 := @group2.2.2.2.2.1
  have checked254 : impossible state254 := @group2.2.2.2.2.2.1
  have checked252 : impossible state252 := replay [state200,state221,state237,state238,state244,state251] ⟨checked200,checked221,checked237,checked238,checked244,checked251,True.intro⟩ pick252 state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [state186,state252] ⟨checked186,checked252,True.intro⟩ pick253 state253 (by decide +kernel)
  have checked255 : impossible state255 := replay [state69,state116,state117,state118,state148,state181,state253,state254] ⟨checked69,checked116,checked117,checked118,checked148,checked181,checked253,checked254,True.intro⟩ pick255 state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [state255] ⟨checked255,True.intro⟩ pick256 state256 (by decide +kernel)
  have checked291 : impossible state291 := replay [state38,state62,state256,state290] ⟨checked38,checked62,checked256,checked290,True.intro⟩ pick291 state291 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state291] ⟨checked291,True.intro⟩ pick292 initial (by decide +kernel) C ha Q fit

end OMA.SuppliersT4002.Search


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  exact OMA.SuppliersT4002.Search.finish (fun C h64 Q hfit => OMA.SuppliersT4002.Search.checkedInitial C h64 Q hfit)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3 := by
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 _ _ _
  exact hA n h0 h1 h2 h3 h4 h5 h6 h7 h8
