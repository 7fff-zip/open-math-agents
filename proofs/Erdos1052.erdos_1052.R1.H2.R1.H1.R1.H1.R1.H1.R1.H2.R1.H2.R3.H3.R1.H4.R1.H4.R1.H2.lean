import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.Suppliers103.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,43,47,61,103,137,257,547}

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
  noOther : 127 ∉ P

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
  (decide (547<q) || decide (q≠13 ∧ q∉core ∧ q≠37 ∧ q≠127)) && !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have h : s.cut<p ∧ p≠13 ∧ p∉core ∧ p≠37 ∧ p≠127 :=
    ⟨H.pref.cut p hp,fun eq => pQ (eq ▸ H.pref.init (by decide : 13∈core)),fun pc => pQ (H.pref.init pc),fun eq => C.no37 (eq ▸ pP),fun eq => C.noOther (eq ▸ pP)⟩
  obtain ⟨_,h13,hcore,h37,hother⟩ := h
  simp [keep,h13,hcore,h37,hother,no]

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

def initial : State := ⟨3,[19,47,61,103],1,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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

end OMA.Suppliers103.Search

namespace OMA.Suppliers103.Search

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

end OMA.Suppliers103.Search


namespace OMA.Suppliers103.Search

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

end OMA.Suppliers103.Search


namespace OMA.Suppliers103.Search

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
    ⟨shift_complete D fit.pref hp least pk,keep_prime D fit hp factor⟩,rfl⟩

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

end OMA.Suppliers103.Search

namespace OMA.Suppliers103.Search

private def factor0 (q : ℕ) : ℕ :=
  (if q < 7261 then (if q < 3007 then (if q < 1501 then (if q < 1207 then 17 else 17) else (if q < 2047 then 19 else (if q < 2921 then 23 else 23))) else (if q < 3901 then (if q < 3071 then 31 else 37) else (if q < 6583 then 47 else (if q < 7141 then 29 else 37)))) else (if q < 9727 then (if q < 7807 then (if q < 7277 then 53 else 19) else (if q < 9271 then 37 else (if q < 9703 then 73 else 31))) else (if q < 12013 then (if q < 11707 then 71 else 23) else (if q < 12031 then 41 else (if q < 12223 then 53 else 17)))))

private def factor1 (q : ℕ) : ℕ :=
  (if q < 22933 then (if q < 19321 then (if q < 14527 then (if q < 14491 then 37 else 43) else (if q < 17201 then 73 else (if q < 18023 then 103 else 67))) else (if q < 19741 then (if q < 19363 then 139 else 17) else (if q < 19771 then 19 else (if q < 21337 then 17 else 19)))) else (if q < 28991 then (if q < 23423 then (if q < 23411 then 17 else 41) else (if q < 24487 then 59 else (if q < 24511 then 47 else 127))) else (if q < 29111 then (if q < 29047 then 53 else 31) else (if q < 32761 then 43 else (if q < 36031 then 181 else 137)))))

private def factor2 (q : ℕ) : ℕ :=
  (if q < 55387 then (if q < 46847 then (if q < 39463 then (if q < 38911 then 23 else 167) else (if q < 39547 then 19 else (if q < 46603 then 71 else 29))) else (if q < 48967 then (if q < 48127 then 79 else 17) else (if q < 49141 then 23 else (if q < 49151 then 157 else 23)))) else (if q < 62431 then (if q < 57971 then (if q < 57151 then 97 else 67) else (if q < 57983 then 29 else (if q < 58063 then 23 else 31))) else (if q < 68807 then (if q < 68801 then 149 else 107) else (if q < 72187 then 83 else (if q < 73687 then 37 else 31)))))

private def factor3 (q : ℕ) : ℕ :=
  (if q < 98303 then (if q < 93451 then (if q < 79003 then (if q < 78943 then 79 else 89) else (if q < 79007 then 199 else (if q < 79097 then 41 else 19))) else (if q < 93661 then (if q < 93647 then 113 else 37) else (if q < 96127 then 229 else (if q < 98291 then 97 else 227)))) else (if q < 114271 then (if q < 110653 then (if q < 105463 then 197 else 263) else (if q < 113551 then 17 else (if q < 114151 then 23 else 211))) else (if q < 115967 then (if q < 115943 then 229 else 23) else (if q < 116183 then 89 else (if q < 116317 then 223 else 41)))))

private def factor4 (q : ℕ) : ℕ :=
  (if q < 187391 then (if q < 155647 then (if q < 144007 then (if q < 137611 then 37 else 241) else (if q < 144191 then 17 else (if q < 155263 then 19 else 139))) else (if q < 158203 then (if q < 158173 then 317 else 61) else (if q < 170321 then 281 else (if q < 183241 then 181 else 23)))) else (if q < 196571 then (if q < 195583 then (if q < 192223 then 17 else 19) else (if q < 195847 then 131 else (if q < 196093 then 151 else 157))) else (if q < 228043 then (if q < 196607 then 17 else 421) else (if q < 228607 then 457 else (if q < 231337 then 29 else 73)))))

private def factor5 (q : ℕ) : ℕ :=
  (if q < 309151 then (if q < 275137 then (if q < 232447 then (if q < 231887 then 17 else 67) else (if q < 249343 then 191 else (if q < 249877 then 23 else 79))) else (if q < 287743 then (if q < 287263 then 73 else 83) else (if q < 287827 then 59 else (if q < 288121 then 17 else 23)))) else (if q < 315871 then (if q < 309247 then (if q < 309181 then 173 else 41) else (if q < 311257 then 17 else (if q < 314767 then 29 else 53))) else (if q < 316411 then (if q < 315901 then 73 else 103) else (if q < 366943 then 23 else (if q < 373271 then 83 else 31)))))

private def factor6 (q : ℕ) : ℕ :=
  (if q < 464887 then (if q < 393167 then (if q < 391927 then (if q < 384511 then 61 else 29) else (if q < 391933 then 349 else (if q < 392191 then 31 else 173))) else (if q < 456583 then (if q < 401623 then 19 else 223) else (if q < 463871 then 83 else (if q < 464641 then 131 else 229)))) else (if q < 550463 then (if q < 465791 then (if q < 465193 then 397 else 647) else (if q < 499453 then 379 else (if q < 524191 then 19 else 19))) else (if q < 576767 then (if q < 575467 then 71 else 17) else (if q < 577441 then 83 else (if q < 577501 then 97 else 271)))))

private def factor7 (q : ℕ) : ℕ :=
  (if q < 632831 then (if q < 622591 then (if q < 593101 then (if q < 592153 then 53 else 43) else (if q < 603167 then 23 else (if q < 618367 then 31 else 29))) else (if q < 632063 then (if q < 629527 then 17 else 17) else (if q < 632767 then 23 else (if q < 632783 then 53 else 191)))) else (if q < 733951 then (if q < 681907 then (if q < 681287 then 43 else 31) else (if q < 731473 then 31 else (if q < 733573 then 43 else 53))) else (if q < 746131 then (if q < 745663 then 19 else 43) else (if q < 746761 then 263 else (if q < 747127 then 479 else 29)))))

private def factor8 (q : ℕ) : ℕ :=
  (if q < 929923 then (if q < 908227 then (if q < 749311 then (if q < 747973 then 523 else 19) else (if q < 786287 then 163 else (if q < 801601 then 37 else 17))) else (if q < 927551 then (if q < 927481 then 227 else 67) else (if q < 929377 then 31 else (if q < 929471 then 397 else 239)))) else (if q < 999391 then (if q < 998911 then (if q < 930541 then 313 else 79) else (if q < 999121 then 967 else (if q < 999301 then 191 else 181))) else (if q < 999511 then (if q < 999421 then 97 else 53) else (if q < 1048441 then 23 else (if q < 1100551 then 17 else 463)))))

private def factor9 (q : ℕ) : ℕ :=
  (if q < 1265647 then (if q < 1236607 then (if q < 1184863 then (if q < 1184383 then 19 else 107) else (if q < 1205923 then 73 else (if q < 1206091 then 179 else 653))) else (if q < 1245031 then (if q < 1243063 then 71 else 89) else (if q < 1261543 then 353 else (if q < 1265567 then 19 else 61)))) else (if q < 1499087 then (if q < 1498591 then (if q < 1465951 then 19 else 23) else (if q < 1498891 then 41 else (if q < 1499083 then 19 else 41))) else (if q < 1540093 then (if q < 1539907 then 373 else 167) else (if q < 1566841 then 271 else (if q < 1566973 then 29 else 373)))))

private def factor10 (q : ℕ) : ℕ :=
  (if q < 1855103 then (if q < 1607623 then (if q < 1572541 then (if q < 1567711 then 661 else 29) else (if q < 1572671 then 89 else (if q < 1572863 then 23 else 71))) else (if q < 1816267 then (if q < 1687423 then 593 else 29) else (if q < 1826431 then 19 else (if q < 1854967 then 37 else 83)))) else (if q < 1861087 then (if q < 1859581 then (if q < 1858567 then 19 else 71) else (if q < 1860553 then 79 else (if q < 1860631 then 29 else 23))) else (if q < 1998481 then (if q < 1996597 then 733 else 113) else (if q < 1998847 then 37 else (if q < 2096767 then 991 else 233)))))

private def factor11 (q : ℕ) : ℕ :=
  (if q < 2364871 then (if q < 2309767 then (if q < 2201791 then (if q < 2201663 then 19 else 19) else (if q < 2301307 then 661 else (if q < 2305663 then 17 else 1231))) else (if q < 2310127 then (if q < 2309861 then 839 else 97) else (if q < 2357281 then 71 else (if q < 2362201 then 53 else 17)))) else (if q < 2489911 then (if q < 2372407 then (if q < 2372263 then 43 else 557) else (if q < 2412427 then 433 else (if q < 2478583 then 311 else 17))) else (if q < 2526973 then (if q < 2518111 then 23 else 227) else (if q < 2528191 then 29 else (if q < 2531071 then 29 else 89)))))

private def factor12 (q : ℕ) : ℕ :=
  (if q < 2996731 then (if q < 2939413 then (if q < 2727631 then (if q < 2725103 then 67 else 1429) else (if q < 2931871 then 353 else (if q < 2935783 then 17 else 389))) else (if q < 2986681 then (if q < 2981413 then 41 else 769) else (if q < 2989471 then 29 else (if q < 2996723 then 23 else 73)))) else (if q < 3133693 then (if q < 3080191 then (if q < 2997661 then 41 else 17) else (if q < 3133567 then 31 else (if q < 3133687 then 37 else 577))) else (if q < 3137503 then (if q < 3133951 then 79 else 379) else (if q < 3145151 then 17 else (if q < 3145213 then 41 else 761)))))

private def factor13 (q : ℕ) : ℕ :=
  (if q < 3710207 then (if q < 3632911 then (if q < 3215041 then (if q < 3206407 then 61 else 23) else (if q < 3375103 then 31 else (if q < 3536047 then 19 else 59))) else (if q < 3651523 then (if q < 3648703 then 619 else 19) else (if q < 3657727 then 317 else (if q < 3710183 then 83 else 83)))) else (if q < 3997207 then (if q < 3721111 then (if q < 3719101 then 1451 else 31) else (if q < 3721567 then 877 else (if q < 3722167 then 107 else 17))) else (if q < 3998047 then (if q < 3997687 then 53 else 317) else (if q < 4001341 then 233 else (if q < 4193767 then 17 else 41)))))

private def factor14 (q : ℕ) : ℕ :=
  (if q < 4824367 then (if q < 4602127 then (if q < 4403327 then (if q < 4403323 then 89 else 17) else (if q < 4403467 then 23 else (if q < 4596223 then 233 else 41))) else (if q < 4619347 then (if q < 4603903 then 41 else 31) else (if q < 4620247 then 41 else (if q < 4822871 then 1201 else 41)))) else (if q < 4972543 then (if q < 4947967 then (if q < 4946911 then 1061 else 151) else (if q < 4949761 then 23 else (if q < 4949767 then 23 else 457))) else (if q < 5036287 then (if q < 4980697 then 29 else 1747) else (if q < 5043343 then 23 else (if q < 5061631 then 71 else 17)))))

private def factor15 (q : ℕ) : ℕ :=
  (if q < 5993443 then (if q < 5871427 then (if q < 5448991 then (if q < 5062627 then 167 else 1847) else (if q < 5450287 then 19 else (if q < 5859583 then 23 else 1381))) else (if q < 5961853 then (if q < 5871583 then 29 else 1499) else (if q < 5973607 then 23 else (if q < 5978263 then 31 else 29)))) else (if q < 6159631 then (if q < 5994367 then (if q < 5993447 then 881 else 31) else (if q < 5995567 then 19 else (if q < 6159253 then 337 else 17))) else (if q < 6290287 then (if q < 6270973 then 1607 else 23) else (if q < 6290303 then 1019 else (if q < 6291407 then 29 else 1873)))))

private def factor16 (q : ℕ) : ℕ :=
  (if q < 7433263 then (if q < 7267321 then (if q < 6425983 then (if q < 6420607 then 23 else 431) else (if q < 6433663 then 17 else (if q < 7266943 then 811 else 1621))) else (if q < 7304503 then (if q < 7267327 then 127 else 2663) else (if q < 7419871 then 37 else (if q < 7420367 then 17 else 281)))) else (if q < 7960663 then (if q < 7443103 then (if q < 7442527 then 37 else 83) else (if q < 7444351 then 227 else (if q < 7627561 then 17 else 397))) else (if q < 7991293 then (if q < 7990783 then 227 else 59) else (if q < 7993927 then 2647 else (if q < 8006143 then 17 else 137)))))

private def factor17 (q : ℕ) : ℕ :=
  (if q < 9449443 then (if q < 9206683 then (if q < 8388607 then (if q < 8387551 then 107 else 137) else (if q < 8804227 then 47 else (if q < 9202723 then 1051 else 1427))) else (if q < 9210493 then (if q < 9210307 then 53 else 19) else (if q < 9240031 then 101 else (if q < 9240487 then 1097 else 1609)))) else (if q < 9901183 then (if q < 9478423 then (if q < 9474463 then 1237 else 149) else (if q < 9645743 then 67 else (if q < 9893887 then 31 else 23))) else (if q < 9959647 then (if q < 9959623 then 31 else 37) else (if q < 9960253 then 1747 else (if q < 10125263 then 29 else 29)))))

private def factor18 (q : ℕ) : ℕ :=
  (if q < 11948191 then (if q < 11703583 then (if q < 10900607 then (if q < 10898077 then 139 else 19) else (if q < 10910527 then 29 else (if q < 11695237 then 53 else 2887))) else (if q < 11743231 then (if q < 11727613 then 647 else 67) else (if q < 11938111 then 29 else (if q < 11947093 then 29 else 89)))) else (if q < 11986943 then (if q < 11957821 then (if q < 11956543 then 3307 else 41) else (if q < 11980753 then 19 else (if q < 11986927 then 71 else 37))) else (if q < 12302881 then (if q < 11990647 then 83 else 3371) else (if q < 12304381 then 541 else (if q < 12318511 then 19 else 43)))))

private def factor19 (q : ℕ) : ℕ :=
  (if q < 14163223 then (if q < 12582887 then (if q < 12534751 then (if q < 12534733 then 17 else 449) else (if q < 12541951 then 113 else (if q < 12582883 then 563 else 19))) else (if q < 12841207 then (if q < 12841183 then 47 else 37) else (if q < 12860167 then 19 else (if q < 13497943 then 347 else 101)))) else (if q < 14630911 then (if q < 14584993 then (if q < 14572981 then 29 else 19) else (if q < 14587423 then 37 else (if q < 14610943 then 461 else 19))) else (if q < 14839171 then (if q < 14800831 then 61 else 313) else (if q < 14839807 then 19 else (if q < 14839933 then 23 else 97)))))

private def factor20 (q : ℕ) : ℕ :=
  (if q < 16005343 then (if q < 15985951 then (if q < 14876671 then (if q < 14870047 then 103 else 67) else (if q < 14886271 then 83 else (if q < 15982591 then 17 else 19))) else (if q < 15990661 then (if q < 15988831 then 1249 else 29) else (if q < 15992191 then 223 else (if q < 16004161 then 83 else 257)))) else (if q < 18385981 then (if q < 16775167 then (if q < 16775071 then 59 else 1447) else (if q < 16777087 then 1531 else (if q < 17613247 then 71 else 19))) else (if q < 18412243 then (if q < 18393433 then 131 else 3911) else (if q < 18477391 then 269 else (if q < 18858253 then 2659 else 17)))))

private def factor21 (q : ℕ) : ℕ :=
  (if q < 20249023 then (if q < 19799047 then (if q < 18950143 then (if q < 18917761 then 37 else 139) else (if q < 18979327 then 43 else (if q < 19787623 then 17 else 139))) else (if q < 20246263 then (if q < 20172961 then 181 else 149) else (if q < 20246503 then 29 else (if q < 20248573 then 31 else 107)))) else (if q < 21795967 then (if q < 20250511 then (if q < 20249087 then 17 else 43) else (if q < 20250623 then 23 else (if q < 21789763 then 79 else 23))) else (if q < 21831451 then (if q < 21801151 then 109 else 19) else (if q < 23403271 then 17 else (if q < 23436823 then 17 else 19)))))

private def factor22 (q : ℕ) : ℕ :=
  (if q < 23909923 then (if q < 23514487 then (if q < 23455231 then (if q < 23441713 then 107 else 3389) else (if q < 23485711 then 2381 else (if q < 23507893 then 67 else 29))) else (if q < 23860483 then (if q < 23515273 then 23 else 3823) else (if q < 23884141 then 31 else (if q < 23907607 then 2027 else 223)))) else (if q < 24641347 then (if q < 23973791 then (if q < 23914951 then 19 else 211) else (if q < 24608767 then 17 else (if q < 24638527 then 89 else 43))) else (if q < 25068541 then (if q < 24641503 then 17 else 29) else (if q < 25069567 then 89 else (if q < 25071583 then 1307 else 17)))))

private def factor23 (q : ℕ) : ℕ :=
  (if q < 26968063 then (if q < 25165747 then (if q < 25095691 then (if q < 25080841 then 83 else 59) else (if q < 25160671 then 23 else (if q < 25165631 then 2531 else 233))) else (if q < 25682431 then (if q < 25165823 then 19 else 19) else (if q < 25689121 then 137 else (if q < 25734343 then 19 else 2803)))) else (if q < 29212003 then (if q < 27841873 then (if q < 27000703 then 643 else 157) else (if q < 29060287 then 883 else (if q < 29169991 then 1193 else 67))) else (if q < 29649397 then (if q < 29601631 then 769 else 41) else (if q < 29681471 then 29 else (if q < 29719933 then 29 else 19)))))

private def factor24 (q : ℕ) : ℕ :=
  (if q < 33550303 then (if q < 31981561 then (if q < 31913983 then (if q < 29769997 then 109 else 461) else (if q < 31945567 then 139 else (if q < 31977541 then 17 else 79))) else (if q < 32009101 then (if q < 32008897 then 467 else 241) else (if q < 32010751 then 1777 else (if q < 33550207 then 29 else 761)))) else (if q < 36956287 then (if q < 35111953 then (if q < 33554431 then 29 else 31) else (if q < 35223961 then 17 else (if q < 36780973 then 41 else 31))) else (if q < 37720447 then (if q < 36960127 then 479 else 359) else (if q < 37721071 then 1123 else (if q < 37837951 then 73 else 4451)))))

private def factor25 (q : ℕ) : ℕ :=
  (if q < 40368583 then (if q < 39609343 then (if q < 37956223 then (if q < 37914433 then 37 else 43) else (if q < 39550087 then 17 else (if q < 39575551 then 23 else 47))) else (if q < 39657283 then (if q < 39654463 then 83 else 19) else (if q < 39747583 then 2579 else (if q < 39778303 then 37 else 2693)))) else (if q < 43579903 then (if q < 40431613 then (if q < 40431583 then 383 else 1439) else (if q < 40497151 then 101 else (if q < 40501247 then 19 else 2963))) else (if q < 43602431 then (if q < 43586791 then 157 else 181) else (if q < 46873663 then 179 else (if q < 46971901 then 277 else 17)))))

private def factor26 (q : ℕ) : ℕ :=
  (if q < 50167807 then (if q < 49276867 then (if q < 47947583 then (if q < 47752447 then 251 else 61) else (if q < 47955967 then 19 else (if q < 49274047 then 59 else 37))) else (if q < 50139007 then (if q < 49283071 then 607 else 3659) else (if q < 50143231 then 53 else (if q < 50158621 then 233 else 41)))) else (if q < 50323453 then (if q < 50321407 then (if q < 50200063 then 23 else 53) else (if q < 50322431 then 2213 else (if q < 50323423 then 17 else 4099))) else (if q < 50331263 then (if q < 50331251 then 197 else 2707) else (if q < 50331503 then 97 else (if q < 50331551 then 53 else 19)))))

private def factor27 (q : ℕ) : ℕ :=
  (if q < 56560663 then (if q < 51443761 then (if q < 51360961 then (if q < 50331647 then 1289 else 6563) else (if q < 51361567 then 17 else (if q < 51364813 then 4211 else 67))) else (if q < 53929543 then (if q < 51466423 then 53 else 271) else (if q < 55592023 then 19 else (if q < 55683751 then 17 else 3041)))) else (if q < 59358841 then (if q < 58126213 then (if q < 56653033 then 19 else 79) else (if q < 58291927 then 17 else (if q < 58301623 then 4591 else 887))) else (if q < 59359231 then (if q < 59358847 then 37 else 233) else (if q < 59359711 then 1429 else (if q < 59362943 then 23 else 61)))))

private def factor28 (q : ℕ) : ℕ :=
  (if q < 63951421 then (if q < 61015573 then (if q < 59456863 then (if q < 59441023 then 661 else 61) else (if q < 59473423 then 23 else (if q < 59554687 then 23 else 47))) else (if q < 63832063 then (if q < 61019281 then 23 else 1049) else (if q < 63930367 then 47 else (if q < 63943807 then 3109 else 37)))) else (if q < 64016647 then (if q < 63961087 then (if q < 63955327 then 97 else 5821) else (if q < 63963013 then 19 else (if q < 63963127 then 31 else 619))) else (if q < 64049113 then (if q < 64021303 then 113 else 17) else (if q < 64126903 then 2879 else (if q < 67096573 then 89 else 397)))))

private def factor29 (q : ℕ) : ℕ :=
  (if q < 73912567 then (if q < 73537693 then (if q < 70171427 then (if q < 67108333 then 29 else 17) else (if q < 70453247 then 17 else (if q < 70455487 then 67 else 557))) else (if q < 73561951 then (if q < 73543927 then 23 else 19) else (if q < 73584481 then 29 else (if q < 73909567 then 43 else 2971)))) else (if q < 75795673 then (if q < 75440863 then (if q < 75433087 then 2879 else 1151) else (if q < 75440887 then 3539 else (if q < 75671047 then 19 else 2129))) else (if q < 75917311 then (if q < 75826903 then 17 else 359) else (if q < 77165951 then 8009 else (if q < 79142911 then 43 else 79)))))

private def factor30 (q : ℕ) : ℕ :=
  (if q < 80986111 then (if q < 79560703 then (if q < 79203463 then (if q < 79196287 then 641 else 1913) else (if q < 79209343 then 43 else (if q < 79550983 then 67 else 113))) else (if q < 79691167 then (if q < 79681933 then 23 else 103) else (if q < 80699263 then 41 else (if q < 80863231 then 367 else 3041)))) else (if q < 93547483 then (if q < 81002111 then (if q < 80996351 then 41 else 173) else (if q < 87203327 then 19 else (if q < 87204847 then 23 else 103))) else (if q < 93622663 then (if q < 93613087 then 211 else 31) else (if q < 93753343 then 79 else (if q < 93805303 then 53 else 17)))))

private def factor31 (q : ℕ) : ℕ :=
  (if q < 98406673 then (if q < 95583391 then (if q < 93945853 then (if q < 93942847 then 859 else 2039) else (if q < 94072183 then 1307 else (if q < 95546053 then 6779 else 4289))) else (if q < 95909887 then (if q < 95845993 then 29 else 83) else (if q < 95929081 then 157 else (if q < 95929087 then 19 else 43)))) else (if q < 98565391 then (if q < 98423053 then (if q < 98417047 then 23 else 2731) else (if q < 98548063 then 73 else (if q < 98553547 then 127 else 167))) else (if q < 100138243 then (if q < 100126783 then 487 else 8807) else (if q < 100277887 then 37 else (if q < 100290601 then 1777 else 379)))))

private def factor32 (q : ℕ) : ℕ :=
  (if q < 102940183 then (if q < 102756487 then (if q < 100401151 then (if q < 100333567 then 887 else 23) else (if q < 100642687 then 131 else (if q < 102729343 then 23 else 1013))) else (if q < 102881137 then (if q < 102815743 then 107 else 47) else (if q < 102881341 then 1493 else (if q < 102938623 then 41 else 971)))) else (if q < 116854783 then (if q < 116252431 then (if q < 107990143 then 97 else 31) else (if q < 116679967 then 19 else (if q < 116693383 then 1321 else 19))) else (if q < 118406653 then (if q < 116891647 then 2347 else 1279) else (if q < 118590193 then 197 else (if q < 118719487 then 29 else 10253)))))

private def factor33 (q : ℕ) : ℕ :=
  (if q < 127910533 then (if q < 127837321 then (if q < 119013247 then (if q < 119011261 then 167 else 113) else (if q < 127663153 then 23 else (if q < 127782271 then 349 else 97))) else (if q < 127860703 then (if q < 127845127 then 47 else 97) else (if q < 127881031 then 23 else (if q < 127902847 then 47 else 29)))) else (if q < 128042623 then (if q < 127927831 then (if q < 127926247 then 17 else 43) else (if q < 127937533 then 41 else (if q < 128036407 then 2609 else 197))) else (if q < 128098303 then (if q < 128043007 then 17 else 97) else (if q < 128244223 then 557 else (if q < 128253343 then 3821 else 67)))))

private def factor34 (q : ℕ) : ℕ :=
  (if q < 147367183 then (if q < 140895847 then (if q < 134216671 then (if q < 134200831 then 1381 else 41) else (if q < 134216701 then 229 else (if q < 134217463 then 31 else 19))) else (if q < 147063373 then (if q < 140910487 then 17 else 1453) else (if q < 147243583 then 101 else (if q < 147364927 then 31 else 2027)))) else (if q < 150881791 then (if q < 147818947 then (if q < 147367903 then 29 else 271) else (if q < 147825151 then 71 else (if q < 150881767 then 29 else 151))) else (if q < 150967801 then (if q < 150883723 then 1721 else 29) else (if q < 150997453 then 613 else (if q < 151194103 then 1367 else 107)))))

private def factor35 (q : ℕ) : ℕ :=
  (if q < 158610523 then (if q < 158200351 then (if q < 151537663 then (if q < 151344013 then 191 else 17) else (if q < 151591423 then 839 else (if q < 151662583 then 109 else 179))) else (if q < 158273221 then (if q < 158266501 then 17 else 31) else (if q < 158380561 then 557 else (if q < 158392567 then 19 else 53)))) else (if q < 159382297 then (if q < 159101983 then (if q < 158961223 then 2957 else 41) else (if q < 159120193 then 71 else (if q < 159364063 then 19 else 43))) else (if q < 161148991 then (if q < 159383551 then 9967 else 17) else (if q < 161281663 then 53 else (if q < 161476801 then 67 else 19)))))

private def factor36 (q : ℕ) : ℕ :=
  (if q < 188062603 then (if q < 187610623 then (if q < 166148383 then (if q < 161992703 then 457 else 23) else (if q < 174651613 then 2393 else (if q < 187214161 then 31 else 12437))) else (if q < 187680211 then (if q < 187658377 then 17 else 6067) else (if q < 187833721 then 1303 else (if q < 187887607 then 149 else 29)))) else (if q < 191387743 then (if q < 191153503 then (if q < 188063167 then 53 else 71) else (if q < 191155333 then 457 else (if q < 191325151 then 19 else 29))) else (if q < 191823871 then (if q < 191692063 then 223 else 5309) else (if q < 191858167 then 41 else (if q < 196801333 then 673 else 17)))))

private def factor37 (q : ℕ) : ℕ :=
  (if q < 200671231 then (if q < 200536201 then (if q < 200241343 then (if q < 197131723 then 5351 else 83) else (if q < 200252803 then 461 else (if q < 200532061 then 1487 else 19))) else (if q < 200572927 then (if q < 200556541 then 677 else 331) else (if q < 200634487 then 11813 else (if q < 200667127 then 2027 else 12823)))) else (if q < 201293821 then (if q < 201285631 then (if q < 200765533 then 67 else 19) else (if q < 201289721 then 47 else (if q < 201289727 then 23 else 31))) else (if q < 205196941 then (if q < 201326591 then 17 else 1223) else (if q < 205443871 then 19 else (if q < 205458481 then 6043 else 17)))))

private def factor38 (q : ℕ) : ℕ :=
  (if q < 234094591 then (if q < 222551533 then (if q < 215744383 then (if q < 205775047 then 199 else 269) else (if q < 215980081 then 101 else (if q < 222297967 then 29 else 17))) else (if q < 232506367 then (if q < 226587463 then 47 else 31) else (if q < 233775103 then 41 else (if q < 233783287 then 53 else 1049)))) else (if q < 237892903 then (if q < 237435391 then (if q < 237371383 then 599 else 6473) else (if q < 237438847 then 1637 else (if q < 237709183 then 17 else 79))) else (if q < 238160287 then (if q < 237906103 then 587 else 761) else (if q < 238218751 then 61 else (if q < 243785767 then 19 else 31)))))

private def factor39 (q : ℕ) : ℕ :=
  (if q < 256071181 then (if q < 255805687 then (if q < 255296113 then (if q < 255281503 then 31 else 17) else (if q < 255674647 then 23 else (if q < 255775231 then 23 else 89))) else (if q < 255821311 then (if q < 255819847 then 71 else 4861) else (if q < 255852031 then 491 else (if q < 255875071 then 9013 else 19)))) else (if q < 294536191 then (if q < 256085887 then (if q < 256085503 then 47 else 61) else (if q < 268401151 then 23 else (if q < 281812991 then 17 else 13183))) else (if q < 295638271 then (if q < 294735871 then 239 else 89) else (if q < 295682047 then 19 else (if q < 301749211 then 19 else 113)))))

private def factor40 (q : ℕ) : ℕ :=
  (if q < 302688031 then (if q < 301994911 then (if q < 301768387 then (if q < 301763551 then 1531 else 43) else (if q < 301935481 then 79 else (if q < 301935847 then 131 else 941))) else (if q < 302388223 then (if q < 302338921 then 19 else 47) else (if q < 302684191 then 223 else (if q < 302686081 then 241 else 599)))) else (if q < 316784893 then (if q < 308716543 then (if q < 303202303 then 19 else 101) else (if q < 316601983 then 1697 else (if q < 316602367 then 127 else 29))) else (if q < 318224383 then (if q < 316785151 then 29 else 191) else (if q < 318726367 then 37 else (if q < 318726943 then 6151 else 149)))))

private def factor41 (q : ℕ) : ℕ :=
  (if q < 349303231 then (if q < 322849783 then (if q < 322767391 then (if q < 318764671 then 733 else 17) else (if q < 322825303 then 37 else (if q < 322849663 then 29 else 29))) else (if q < 322953613 then (if q < 322953607 then 191 else 17) else (if q < 323957041 then 557 else (if q < 348819391 then 47 else 89)))) else (if q < 375681853 then (if q < 374989123 then (if q < 349419271 then 23 else 67) else (if q < 374989183 then 4373 else (if q < 375029023 then 311 else 3907))) else (if q < 375780343 then (if q < 375771391 then 6073 else 331) else (if q < 376125121 then 2713 else (if q < 376125583 then 19 else 167)))))

private def factor42 (q : ℕ) : ℕ :=
  (if q < 383716351 then (if q < 382309933 then (if q < 376244383 then (if q < 376126327 then 19 else 97) else (if q < 381596503 then 1559 else (if q < 382309063 then 37 else 3767))) else (if q < 382333543 then (if q < 382329901 then 23 else 79) else (if q < 383383303 then 37 else (if q < 383716327 then 17 else 907)))) else (if q < 394216447 then (if q < 393740287 then (if q < 393690721 then 79 else 409) else (if q < 394215883 then 19 else (if q < 394216441 then 23 else 1543))) else (if q < 394264063 then (if q < 394263823 then 311 else 37) else (if q < 401039641 then 367 else (if q < 401047741 then 3463 else 1607)))))

private def factor43 (q : ℕ) : ℕ :=
  (if q < 401604583 then (if q < 401145343 then (if q < 401111551 then (if q < 401096701 then 1009 else 23) else (if q < 401113087 then 2269 else (if q < 401137927 then 47 else 43))) else (if q < 401293471 then (if q < 401162413 then 97 else 17) else (if q < 401339401 then 19 else (if q < 401531071 then 7019 else 29)))) else (if q < 410892511 then (if q < 402513931 then (if q < 401604607 then 17 else 127) else (if q < 402522121 then 157 else (if q < 410892337 then 53 else 3433))) else (if q < 411712423 then (if q < 410918653 then 37 else 8779) else (if q < 411761863 then 397 else (if q < 431958103 then 19 else 19)))))

private def factor44 (q : ℕ) : ℕ :=
  (if q < 474742783 then (if q < 465012727 then (if q < 432012487 then (if q < 432011263 then 71 else 47) else (if q < 432013303 then 53 else (if q < 465009163 then 31 else 1291))) else (if q < 466719871 then (if q < 466695841 then 1871 else 19) else (if q < 467392063 then 5689 else (if q < 467395063 then 73 else 37)))) else (if q < 475518943 then (if q < 474850447 then (if q < 474810001 then 53 else 12637) else (if q < 474871807 then 47 else (if q < 474877951 then 19 else 11287))) else (if q < 475810303 then (if q < 475807873 then 41 else 13487) else (if q < 476116231 then 571 else (if q < 476320561 then 19 else 3389)))))

private def factor45 (q : ℕ) : ℕ :=
  (if q < 512171767 then (if q < 511524127 then (if q < 509531317 then (if q < 509496583 then 9127 else 61) else (if q < 511349287 then 163 else (if q < 511439041 then 37 else 29))) else (if q < 511701061 then (if q < 511640671 then 29 else 353) else (if q < 511705087 then 53 else (if q < 512145631 then 29 else 149)))) else (if q < 588327391 then (if q < 536803327 then (if q < 512299393 then 17 else 193) else (if q < 536870911 then 5197 else (if q < 563623933 then 233 else 17))) else (if q < 591275791 then (if q < 589459711 then 109 else 16487) else (if q < 591300607 then 53 else (if q < 591362047 then 13417 else 7433)))))

private def factor46 (q : ℕ) : ℕ :=
  (if q < 633570271 then (if q < 606299521 then (if q < 604773151 then (if q < 603859681 then 23 else 311) else (if q < 605372167 then 17021 else (if q < 605801311 then 19 else 23201))) else (if q < 633204223 then (if q < 606630943 then 227 else 20753) else (if q < 633208831 then 1723 else (if q < 633569791 then 1571 else 53)))) else (if q < 634518727 then (if q < 634471423 then (if q < 633749503 then 1009 else 19) else (if q < 634516543 then 401 else (if q < 634517503 then 5783 else 17))) else (if q < 637532383 then (if q < 637417471 then 17 else 743) else (if q < 637534207 then 419 else (if q < 644595967 then 509 else 61)))))

private def factor47 (q : ℕ) : ℕ :=
  (if q < 751334887 then (if q < 749978623 then (if q < 645699583 then (if q < 645538903 then 127 else 67) else (if q < 647880703 then 47 else (if q < 697408267 then 7193 else 14669))) else (if q < 750025777 then (if q < 750009991 then 2273 else 71) else (if q < 750633511 then 3637 else (if q < 750720847 then 937 else 1613)))) else (if q < 752252671 then (if q < 751550431 then (if q < 751451671 then 18797 else 59) else (if q < 751560703 then 43 else (if q < 751562743 then 59 else 23))) else (if q < 764149933 then (if q < 764039167 then 61 else 241) else (if q < 764597341 then 2089 else (if q < 764618143 then 37 else 41)))))

private def factor48 (q : ℕ) : ℕ :=
  (if q < 788432143 then (if q < 787349503 then (if q < 764667103 then (if q < 764619871 then 641 else 283) else (if q < 765278257 then 19 else (if q < 767432671 then 19 else 89))) else (if q < 787479073 then (if q < 787384447 then 53 else 571) else (if q < 787480423 then 19 else (if q < 788384767 then 103 else 2521)))) else (if q < 802128247 then (if q < 788529151 then (if q < 788522947 then 103 else 37) else (if q < 801112063 then 1171 else (if q < 802046521 then 17 else 37))) else (if q < 802225663 then (if q < 802144807 then 6599 else 89) else (if q < 802226167 then 71 else (if q < 802416661 then 191 else 53)))))

private def factor49 (q : ℕ) : ℕ :=
  (if q < 864026623 then (if q < 821837311 then (if q < 805175263 then (if q < 803201023 then 31 else 17) else (if q < 821775391 then 5059 else (if q < 821785087 then 1129 else 53))) else (if q < 863855623 then (if q < 862971463 then 23 else 3257) else (if q < 863920327 then 181 else (if q < 864024151 then 149 else 271)))) else (if q < 932670847 then (if q < 890206111 then (if q < 889191871 then 6091 else 1373) else (if q < 930018703 then 751 else (if q < 930025471 then 41 else 19))) else (if q < 934838143 then (if q < 933391687 then 17 else 433) else (if q < 935099383 then 17 else (if q < 935133151 then 19 else 131)))))

private def factor50 (q : ℕ) : ℕ :=
  (if q < 1021313023 then (if q < 952721401 then (if q < 951309823 then (if q < 949700887 then 19963 else 61) else (if q < 951574783 then 29 else (if q < 951615751 then 73 else 79))) else (if q < 974323621 then (if q < 952877047 then 1999 else 17) else (if q < 975143053 then 25703 else (if q < 976277671 then 1187 else 37)))) else (if q < 1023283783 then (if q < 1022885887 then (if q < 1022885881 then 19 else 19) else (if q < 1023100927 then 7417 else (if q < 1023222751 then 23 else 19))) else (if q < 1023402361 then (if q < 1023285247 then 2423 else 2797) else (if q < 1023408103 then 9007 else (if q < 1023500287 then 97 else 71)))))

private def factor51 (q : ℕ) : ℕ :=
  (if q < 1073733631 then (if q < 1026030463 then (if q < 1024284727 then (if q < 1024266367 then 149 else 5179) else (if q < 1024291327 then 29 else (if q < 1024785823 then 17 else 17))) else (if q < 1073604607 then (if q < 1073545183 then 17393 else 1483) else (if q < 1073610751 then 43 else (if q < 1073733613 then 19 else 29)))) else (if q < 1178943487 then (if q < 1127251903 then (if q < 1127166661 then 8941 else 67) else (if q < 1177936657 then 233 else (if q < 1178144767 then 61 else 443))) else (if q < 1182601087 then (if q < 1182553087 then 59 else 211) else (if q < 1207015687 then 157 else (if q < 1207046527 then 41 else 47)))))

private def factor52 (q : ℕ) : ℕ :=
  (if q < 1266408001 then (if q < 1210736767 then (if q < 1207073551 then (if q < 1207054333 then 983 else 43) else (if q < 1207743391 then 61 else (if q < 1209355687 then 383 else 8713))) else (if q < 1213230463 then (if q < 1211600197 then 23 else 167) else (if q < 1235022583 then 71 else (if q < 1266286591 then 4201 else 101)))) else (if q < 1268884003 then (if q < 1267140607 then (if q < 1266409471 then 31 else 37) else (if q < 1267345543 then 23357 else (if q < 1267351543 then 19 else 23))) else (if q < 1272814657 then (if q < 1269039103 then 107 else 17) else (if q < 1272967621 then 71 else (if q < 1272968833 then 53 else 23)))))

private def factor53 (q : ℕ) : ℕ :=
  (if q < 1293811711 then (if q < 1291069567 then (if q < 1275068383 then (if q < 1274912767 then 29 else 1567) else (if q < 1289191711 then 113 else (if q < 1291069543 then 3767 else 211))) else (if q < 1291082887 then (if q < 1291081927 then 101 else 14221) else (if q < 1291082893 then 449 else (if q < 1291814431 then 34171 else 139)))) else (if q < 1500884863 then (if q < 1395277567 then (if q < 1329179827 then 181 else 19) else (if q < 1397677087 then 17 else (if q < 1497962623 then 23 else 59))) else (if q < 1502253373 then (if q < 1501134847 then 1877 else 53) else (if q < 1503002623 then 19 else (if q < 1503099217 then 17 else 17)))))

private def factor54 (q : ℕ) : ℕ :=
  (if q < 1530435583 then (if q < 1504391227 then (if q < 1503133507 then (if q < 1503131743 then 4801 else 19) else (if q < 1503133663 then 223 else (if q < 1503133693 then 401 else 17))) else (if q < 1528487143 then (if q < 1504505137 then 73 else 37) else (if q < 1529181061 then 103 else (if q < 1529319607 then 409 else 269)))) else (if q < 1574960887 then (if q < 1574506783 then (if q < 1533795463 then 73 else 19) else (if q < 1574672767 then 4603 else (if q < 1574768863 then 997 else 61))) else (if q < 1576769527 then (if q < 1576769023 then 7607 else 17) else (if q < 1576856767 then 29 else (if q < 1576865767 then 103 else 71)))))

private def factor55 (q : ℕ) : ℕ :=
  (if q < 1605366793 then (if q < 1604571181 then (if q < 1604386807 then (if q < 1604386687 then 2719 else 1693) else (if q < 1604386813 then 29 else (if q < 1604448253 then 103 else 17))) else (if q < 1605337021 then (if q < 1604643541 then 619 else 709) else (if q < 1605337087 then 29 else (if q < 1605361663 then 53 else 17)))) else (if q < 1643569351 then (if q < 1606124287 then (if q < 1605369343 then 241 else 461) else (if q < 1606418431 then 157 else (if q < 1610350591 then 29 else 839))) else (if q < 1644103807 then (if q < 1643570167 then 23 else 19) else (if q < 1644209143 then 4799 else (if q < 1646925823 then 29 else 59)))))

private def factor56 (q : ℕ) : ℕ :=
  (if q < 1860038911 then (if q < 1772860867 then (if q < 1727839831 then (if q < 1727605783 then 43 else 457) else (if q < 1728040063 then 9007 else (if q < 1728049951 then 19 else 131))) else (if q < 1780412287 then (if q < 1779369511 then 39293 else 3229) else (if q < 1781387863 then 37 else (if q < 1812892183 then 23909 else 31)))) else (if q < 1869955063 then (if q < 1865652223 then (if q < 1860050911 then 23 else 16693) else (if q < 1866783367 then 43 else (if q < 1867094143 then 991 else 1051))) else (if q < 1870266361 then (if q < 1870198783 then 53 else 31) else (if q < 1870266367 then 2269 else (if q < 1893499891 then 23 else 19)))))

private def factor57 (q : ℕ) : ℕ :=
  (if q < 1952617021 then (if q < 1905442807 then (if q < 1899317311 then (if q < 1897443103 then 61 else 1949) else (if q < 1902152257 then 19 else (if q < 1902915583 then 43 else 18289))) else (if q < 1942564423 then (if q < 1905754111 then 17 else 17) else (if q < 1950286111 then 9239 else (if q < 1952542777 then 107 else 1601)))) else (if q < 2045397181 then (if q < 2042376703 then (if q < 2038127743 then 37 else 29) else (if q < 2042622151 then 14923 else (if q < 2044516351 then 19 else 229))) else (if q < 2045767873 then (if q < 2045640703 then 71 else 89) else (if q < 2045771263 then 307 else (if q < 2046445567 then 659 else 17)))))

private def factor58 (q : ℕ) : ℕ :=
  (if q < 2052061183 then (if q < 2046990871 then (if q < 2046804247 then (if q < 2046568543 then 167 else 23) else (if q < 2046819967 then 23 else (if q < 2046820081 then 47 else 41))) else (if q < 2048681983 then (if q < 2048582527 then 5653 else 19) else (if q < 2048687071 then 1307 else (if q < 2052053503 then 613 else 463)))) else (if q < 2353013983 then (if q < 2147213311 then (if q < 2147090431 then 1621 else 7247) else (if q < 2147466751 then 71 else (if q < 2147479423 then 31 else 17))) else (if q < 2354347537 then (if q < 2353263631 then 5939 else 21587) else (if q < 2354359543 then 21871 else (if q < 2356289503 then 37 else 19)))))

private def factor59 (q : ℕ) : ℕ :=
  (if q < 2421628543 then (if q < 2414139583 then (if q < 2365456381 then (if q < 2365202431 then 43 else 1193) else (if q < 2413993507 then 17 else (if q < 2414108287 then 97 else 9817))) else (if q < 2419092607 then (if q < 2415959263 then 43 else 1187) else (if q < 2419105603 then 859 else (if q < 2421472321 then 2699 else 53)))) else (if q < 2425462783 then (if q < 2423205247 then (if q < 2421628903 then 239 else 17) else (if q < 2425078087 then 41 else (if q < 2425217863 then 37 else 1187))) else (if q < 2426601343 then (if q < 2426476543 then 101 else 1361) else (if q < 2428909117 then 53 else (if q < 2456679013 then 31 else 23)))))

private def factor60 (q : ℕ) : ℕ :=
  (if q < 2549669887 then (if q < 2538058843 then (if q < 2532371551 then (if q < 2531205631 then 23 else 19) else (if q < 2534269201 then 3593 else (if q < 2537768383 then 3779 else 19))) else (if q < 2545345303 then (if q < 2543379583 then 17 else 23) else (if q < 2545628101 then 31 else (if q < 2545631743 then 59 else 23)))) else (if q < 2583641287 then (if q < 2580506623 then (if q < 2578926463 then 53 else 61) else (if q < 2581864183 then 29 else (if q < 2582165503 then 181 else 59))) else (if q < 2789622301 then (if q < 2591521783 then 433 else 4993) else (if q < 2789633071 then 1151 else (if q < 2993500123 then 17 else 73)))))

private def factor61 (q : ℕ) : ℕ :=
  (if q < 3057170173 then (if q < 3005982313 then (if q < 3002269663 then (if q < 3001769983 then 31 else 509) else (if q < 3005339551 then 89 else (if q < 3005884033 then 23 else 37))) else (if q < 3009001663 then (if q < 3006266827 then 17 else 733) else (if q < 3053965183 then 223 else (if q < 3056156671 then 61 else 23)))) else (if q < 3069730687 then (if q < 3058668541 then (if q < 3058485343 then 239 else 83) else (if q < 3060138271 then 29 else (if q < 3060470263 then 19 else 137))) else (if q < 3148821343 then (if q < 3069730693 then 19 else 47) else (if q < 3149001553 then 103 else (if q < 3149537791 then 23 else 37)))))

private def factor62 (q : ℕ) : ℕ :=
  (if q < 3210151807 then (if q < 3208186087 then (if q < 3154091791 then (if q < 3149922301 then 1123 else 43) else (if q < 3154116607 then 941 else (if q < 3204054031 then 17 else 23))) else (if q < 3208896511 then (if q < 3208512991 then 233 else 29) else (if q < 3208904701 then 44699 else (if q < 3209685013 then 89 else 3463)))) else (if q < 3287140327 then (if q < 3212215813 then (if q < 3210344713 then 79 else 1087) else (if q < 3220701151 then 281 else (if q < 3287101693 then 79 else 61))) else (if q < 3289998463 then (if q < 3288418303 then 677 else 23447) else (if q < 3292203007 then 2477 else (if q < 3451471063 then 31 else 691)))))

private def factor63 (q : ℕ) : ℕ :=
  (if q < 3739348231 then (if q < 3456099697 then (if q < 3455681311 then (if q < 3455473663 then 17 else 269) else (if q < 3456079303 then 67 else (if q < 3456096607 then 887 else 71))) else (if q < 3720101887 then (if q < 3556766923 then 31 else 283) else (if q < 3733566751 then 593 else (if q < 3733758463 then 349 else 131)))) else (if q < 3798803551 then (if q < 3788856823 then (if q < 3739910143 then 4297 else 359) else (if q < 3797942143 then 19 else (if q < 3798610051 then 79 else 653))) else (if q < 3808929853 then (if q < 3806297623 then 19 else 23) else (if q < 3810187837 then 53 else (if q < 3810885607 then 2909 else 349)))))

private def factor64 (q : ℕ) : ℕ :=
  (if q < 4093609447 then (if q < 4091250193 then (if q < 3897294487 then (if q < 3811508191 then 44059 else 6563) else (if q < 3905110687 then 31 else (if q < 4084749511 then 4049 else 17))) else (if q < 4092891013 then (if q < 4091543527 then 83 else 17) else (if q < 4093509631 then 79 else (if q < 4093608373 then 149 else 31)))) else (if q < 4093640701 then (if q < 4093632511 then (if q < 4093628983 then 239 else 19) else (if q < 4093640167 then 53281 else (if q < 4093640191 then 3833 else 101))) else (if q < 4097138911 then (if q < 4097065471 then 241 else 643) else (if q < 4097165311 then 29947 else (if q < 4097356831 then 857 else 31)))))

private def factor65 (q : ℕ) : ℕ :=
  (if q < 4711746631 then (if q < 4294959103 then (if q < 4294418431 then (if q < 4104126463 then 2647 else 23) else (if q < 4294436863 then 37 else (if q < 4294443007 then 21407 else 33601))) else (if q < 4705979911 then (if q < 4294967293 then 59 else 9241) else (if q < 4706015953 then 521 else (if q < 4707964927 then 47 else 83)))) else (if q < 4831411303 then (if q < 4715677507 then (if q < 4712579071 then 5867 else 18671) else (if q < 4828216831 then 19 else (if q < 4830967711 then 6959 else 233))) else (if q < 4842947071 then (if q < 4831918591 then 23 else 23) else (if q < 4843257823 then 101 else (if q < 4853202943 then 17 else 59)))))

private def factor66 (q : ℕ) : ℕ :=
  (if q < 5069963263 then (if q < 5065631743 then (if q < 4922544481 then (if q < 4858707967 then 101 else 17) else (if q < 5064710341 then 251 else (if q < 5065146367 then 131 else 271))) else (if q < 5065637887 then (if q < 5065632007 then 19 else 239) else (if q < 5068556287 then 97 else (if q < 5068558303 then 29 else 223)))) else (if q < 5087690743 then (if q < 5075226943 then (if q < 5075225293 then 2687 else 14851) else (if q < 5075769343 then 23 else (if q < 5076149821 then 97 else 29))) else (if q < 5091622903 then (if q < 5091244063 then 19 else 3677) else (if q < 5100234673 then 3623 else (if q < 5100234751 then 101 else 23)))))

private def factor67 (q : ℕ) : ℕ :=
  (if q < 5183312671 then (if q < 5165596543 then (if q < 5164327711 then (if q < 5164310407 then 173 else 53) else (if q < 5164331551 then 17 else (if q < 5164331581 then 1427 else 1031))) else (if q < 5167284223 then (if q < 5167257727 then 27791 else 19) else (if q < 5175246847 then 347 else (if q < 5183043583 then 19 else 23)))) else (if q < 6000464383 then (if q < 5590696333 then (if q < 5582381263 then 811 else 109) else (if q < 6000067921 then 31 else (if q < 6000079933 then 5651 else 41))) else (if q < 6003347743 then (if q < 6001725853 then 457 else 59) else (if q < 6004539391 then 499 else (if q < 6011401093 then 19 else 17)))))

private def factor68 (q : ℕ) : ℕ :=
  (if q < 6120940543 then (if q < 6116913937 then (if q < 6019919833 then (if q < 6018020551 then 23 else 191) else (if q < 6105544063 then 41 else (if q < 6107414023 then 991 else 5861))) else (if q < 6117336703 then (if q < 6116932903 then 281 else 19) else (if q < 6117337087 then 23 else (if q < 6120276607 then 167 else 17)))) else (if q < 6298691071 then (if q < 6134132863 then (if q < 6125742277 then 541 else 17) else (if q < 6139461247 then 29287 else (if q < 6297991093 then 31 else 31))) else (if q < 6299795041 then (if q < 6298795903 then 167 else 607) else (if q < 6307078111 then 2381 else (if q < 6307439101 then 59 else 19)))))

private def factor69 (q : ℕ) : ℕ :=
  (if q < 6418592533 then (if q < 6417547231 then (if q < 6308185087 then (if q < 6307463167 then 149 else 23) else (if q < 6308225023 then 17 else (if q < 6417009601 then 577 else 17))) else (if q < 6417784831 then (if q < 6417743743 then 2879 else 163) else (if q < 6418284727 then 19 else (if q < 6418574167 then 29 else 19)))) else (if q < 6425673343 then (if q < 6418598623 then (if q < 6418598503 then 29 else 41) else (if q < 6419382271 then 29 else (if q < 6424497151 then 23 else 19))) else (if q < 6440353951 then (if q < 6440222911 then 5179 else 79) else (if q < 6441402367 then 257 else (if q < 6573899041 then 29 else 41)))))

private def factor70 (q : ℕ) : ℕ :=
  (if q < 6911368063 then (if q < 6587992063 then (if q < 6574280191 then (if q < 6574249537 then 127 else 17) else (if q < 6584392813 then 43 else (if q < 6584827903 then 757 else 157))) else (if q < 6588202801 then (if q < 6588189823 then 31 else 83) else (if q < 6903804631 then 31 else (if q < 6903824383 then 6581 else 113)))) else (if q < 7117478047 then (if q < 6912158401 then (if q < 6911688703 then 53 else 25097) else (if q < 6912199807 then 17 else (if q < 6912212863 then 37 else 19))) else (if q < 7440155383 then (if q < 7260772537 then 57917 else 19) else (if q < 7440155647 then 17 else (if q < 7440203647 then 59 else 79)))))

private def factor71 (q : ℕ) : ℕ :=
  (if q < 7810468087 then (if q < 7597269181 then (if q < 7481065447 then (if q < 7467517951 then 23 else 29) else (if q < 7481065453 then 113 else (if q < 7596960031 then 19 else 29))) else (if q < 7606691461 then (if q < 7597269247 then 13229 else 17) else (if q < 7608609031 then 139 else (if q < 7623016447 then 31 else 53)))) else (if q < 8181064543 then (if q < 8152563703 then (if q < 8152525063 then 23 else 29179) else (if q < 8169979903 then 1949 else (if q < 8178065407 then 89 else 17))) else (if q < 8181588607 then (if q < 8181532753 then 367 else 19) else (if q < 8183024671 then 113 else (if q < 8183087071 then 19 else 17)))))

private def factor72 (q : ℕ) : ℕ :=
  (if q < 8208244663 then (if q < 8187280351 then (if q < 8187257983 then (if q < 8185782271 then 17 else 23) else (if q < 8187279871 then 79 else (if q < 8187280327 then 71 else 31))) else (if q < 8193709087 then (if q < 8187281407 then 14303 else 103) else (if q < 8194277887 then 109 else (if q < 8194748413 then 491 else 31)))) else (if q < 8589868927 then (if q < 8588869633 then (if q < 8588296201 then 19 else 61) else (if q < 8589866743 then 1447 else (if q < 8589867007 then 17 else 43))) else (if q < 9460809727 then (if q < 9459077401 then 761 else 19) else (if q < 9655943617 then 181 else (if q < 9656997367 then 29 else 79)))))

private def factor73 (q : ℕ) : ℕ :=
  (if q < 10152280063 then (if q < 10124822527 then (if q < 9685954687 then (if q < 9685889287 then 73 else 359) else (if q < 9715636471 then 71 else (if q < 9844507081 then 23 else 23))) else (if q < 10131267583 then (if q < 10129486207 then 43 else 19) else (if q < 10137124351 then 67 else (if q < 10151542783 then 23 else 131)))) else (if q < 10199287543 then (if q < 10182512407 then (if q < 10181937223 then 23 else 227) else (if q < 10182525943 then 151 else (if q < 10183245823 then 53 else 27823))) else (if q < 10200518143 then (if q < 10200469351 then 263 else 677) else (if q < 10200527263 then 17 else (if q < 10200527863 then 2791 else 10627)))))

private def factor74 (q : ℕ) : ℕ :=
  (if q < 12211871743 then (if q < 12009077281 then (if q < 10328663167 then (if q < 10316969983 then 109 else 53) else (if q < 10331193343 then 43 else (if q < 11158489207 then 101 else 43))) else (if q < 12025067311 then (if q < 12023226751 then 19 else 3517) else (if q < 12036036547 then 61 else (if q < 12041239543 then 29 else 107)))) else (if q < 12234673663 then (if q < 12233890303 then (if q < 12229870423 then 59 else 47) else (if q < 12233900383 then 461 else (if q < 12233917951 then 17 else 4597))) else (if q < 12596042257 then (if q < 12270284743 then 1493 else 23) else (if q < 12597556021 then 821 else (if q < 12599686783 then 23 else 281)))))

private def factor75 (q : ℕ) : ℕ :=
  (if q < 12835594333 then (if q < 12833235781 then (if q < 12616367167 then (if q < 12614926327 then 53 else 167) else (if q < 12616370167 then 311 else (if q < 12616466431 then 139 else 19))) else (if q < 12835520881 then (if q < 12835094527 then 107 else 22147) else (if q < 12835567543 then 1471 else (if q < 12835586047 then 41 else 37)))) else (if q < 12842958847 then (if q < 12835618813 then (if q < 12835618687 then 69427 else 74713) else (if q < 12836667391 then 131 else (if q < 12842954623 then 21227 else 17))) else (if q < 12882280447 then (if q < 12851216383 then 547 else 97973) else (if q < 12882804223 then 8039 else (if q < 13148407807 then 229 else 463)))))

private def factor76 (q : ℕ) : ℕ :=
  (if q < 13824425983 then (if q < 13807622431 then (if q < 13176379441 then (if q < 13168785457 then 6079 else 193) else (if q < 13176403543 then 151 else (if q < 13807543423 then 127 else 29))) else (if q < 13822736383 then (if q < 13822718653 then 97 else 59) else (if q < 13823351041 then 7879 else (if q < 13824386431 then 647 else 88747)))) else (if q < 14880407551 then (if q < 14521558333 then (if q < 14521558327 then 19571 else 149) else (if q < 14877682867 then 127 else (if q < 14880299263 then 773 else 109))) else (if q < 14959640263 then (if q < 14956642303 then 479 else 73) else (if q < 14962130431 then 17 else (if q < 15194538367 then 19 else 2053)))))

private def factor77 (q : ℕ) : ℕ :=
  (if q < 16340883703 then (if q < 15225068161 then (if q < 15216410623 then (if q < 15216346423 then 419 else 8803) else (if q < 15217687423 then 19 else (if q < 15220957183 then 19 else 283))) else (if q < 15243541303 then (if q < 15226470463 then 31 else 733) else (if q < 15243542527 then 307 else (if q < 16338998047 then 43 else 61)))) else (if q < 16371564031 then (if q < 16366127383 then (if q < 16363177471 then 15017 else 29) else (if q < 16369614847 then 31 else (if q < 16371040351 then 307 else 223))) else (if q < 16374437641 then (if q < 16372470271 then 127 else 42017) else (if q < 16374437791 then 4133 else (if q < 16374437887 then 17 else 10267)))))

private def factor78 (q : ℕ) : ℕ :=
  (if q < 17176722943 then (if q < 16388261887 then (if q < 16374531583 then (if q < 16374530047 then 19 else 23) else (if q < 16374562807 then 47 else (if q < 16387418143 then 10289 else 23))) else (if q < 16389496831 then (if q < 16389427303 then 79 else 17) else (if q < 16396573183 then 2381 else (if q < 17176690693 then 503 else 263)))) else (if q < 17179820023 then (if q < 17179733503 then (if q < 17177673727 then 23 else 73) else (if q < 17179737823 then 17 else (if q < 17179738111 then 59 else 61))) else (if q < 18826476541 then (if q < 18824099857 then 29 else 71) else (if q < 18846986527 then 1847 else (if q < 18862710781 then 101 else 223)))))

private def factor79 (q : ℕ) : ℕ :=
  (if q < 19688933503 then (if q < 19371909247 then (if q < 19327674367 then (if q < 19312830727 then 41161 else 191) else (if q < 19349691007 then 6263 else (if q < 19371788287 then 1847 else 20123))) else (if q < 19400624701 then (if q < 19400499847 then 163 else 571) else (if q < 19401584701 then 18911 else (if q < 19411687423 then 31 else 829)))) else (if q < 20270537401 then (if q < 19689014041 then (if q < 19688961703 then 17 else 313) else (if q < 19760361343 then 62563 else (if q < 20258841367 then 131 else 17))) else (if q < 20274225151 then (if q < 20271758461 then 17 else 2351) else (if q < 20274249727 then 17957 else (if q < 20277528703 then 83 else 2467)))))

private def factor80 (q : ℕ) : ℕ :=
  (if q < 20367500161 then (if q < 20363810743 then (if q < 20302144063 then (if q < 20277624823 then 31 else 5021) else (if q < 20303059201 then 31 else (if q < 20363809783 then 47 else 953))) else (if q < 20366452801 then (if q < 20365034527 then 47 else 709) else (if q < 20367384823 then 47 else (if q < 20367481951 then 4201 else 163)))) else (if q < 20667569023 then (if q < 20400939007 then (if q < 20367501367 then 13627 else 79) else (if q < 20401094143 then 103 else (if q < 20644046407 then 19 else 17))) else (if q < 20733250687 then (if q < 20698440673 then 31321 else 449) else (if q < 22316978227 then 25013 else (if q < 24014157823 then 71 else 17)))))

private def factor81 (q : ℕ) : ℕ :=
  (if q < 25194991903 then (if q < 24467849401 then (if q < 24430030081 then (if q < 24042716413 then 36683 else 19) else (if q < 24431721343 then 17 else (if q < 24466896991 then 17 else 193))) else (if q < 24502969111 then (if q < 24469113727 then 463 else 17) else (if q < 24536559703 then 71 else (if q < 25192072501 then 67 else 181)))) else (if q < 25232883223 then (if q < 25228304383 then (if q < 25199378431 then 8377 else 59) else (if q < 25228312573 then 3571 else (if q < 25232733583 then 101 else 709))) else (if q < 25668633853 then (if q < 25668079453 then 8089 else 31) else (if q < 25669993207 then 1213 else (if q < 25670187007 then 31 else 503)))))

private def factor82 (q : ℕ) : ℕ :=
  (if q < 25702694911 then (if q < 25677327061 then (if q < 25671139327 then (if q < 25671135103 then 17 else 73613) else (if q < 25671172063 then 4909 else (if q < 25674296671 then 5059 else 1381))) else (if q < 25682745463 then (if q < 25677333181 then 101 else 113) else (if q < 25685393407 then 73 else (if q < 25685909503 then 104891 else 107)))) else (if q < 26296813567 then (if q < 25765412887 then (if q < 25760891647 then 29959 else 1223) else (if q < 25765609213 then 277 else (if q < 26295596167 then 41 else 61))) else (if q < 26307330823 then (if q < 26296998151 then 37 else 163) else (if q < 26334488743 then 211 else (if q < 26349444343 then 37 else 35081)))))

private def factor83 (q : ℕ) : ℕ :=
  (if q < 28468446361 then (if q < 27615243217 then (if q < 26352811543 then (if q < 26352809983 then 271 else 41) else (if q < 27610241023 then 149 else (if q < 27611821183 then 101 else 193))) else (if q < 27645437311 then (if q < 27641692543 then 146647 else 41) else (if q < 27645476863 then 107 else (if q < 27646675717 then 53 else 23)))) else (if q < 29868341791 then (if q < 29043116671 then (if q < 29002737811 then 128437 else 673) else (if q < 29760814591 then 151 else (if q < 29850435583 then 421 else 19))) else (if q < 29873506303 then (if q < 29868533887 then 19 else 47) else (if q < 29914824703 then 29 else (if q < 29919280543 then 443 else 17)))))

private def factor84 (q : ℕ) : ℕ :=
  (if q < 30487082623 then (if q < 30389076727 then (if q < 30355492003 then (if q < 30295030561 then 8849 else 241) else (if q < 30388855843 then 131 else (if q < 30388880413 then 757 else 17321))) else (if q < 30434436127 then (if q < 30390428413 then 156631 else 59) else (if q < 30450095743 then 587 else (if q < 30451883023 then 31 else 1877)))) else (if q < 32732098687 then (if q < 32610043903 then (if q < 30488278087 then 397 else 349) else (if q < 32726354911 then 71 else (if q < 32730251263 then 137 else 16661))) else (if q < 32732348287 then (if q < 32732285983 then 263 else 31) else (if q < 32744940511 then 19 else (if q < 32748875287 then 3449 else 97)))))

private def factor85 (q : ℕ) : ℕ :=
  (if q < 32778911743 then (if q < 32751853951 then (if q < 32749121407 then (if q < 32749059583 then 103 else 67931) else (if q < 32749121533 then 2953 else (if q < 32749125631 then 2389 else 353))) else (if q < 32777111293 then (if q < 32752008703 then 89 else 43) else (if q < 32777111551 then 29 else (if q < 32777320447 then 53 else 23)))) else (if q < 34353184807 then (if q < 32793072001 then (if q < 32778993151 then 17 else 1811) else (if q < 32832978943 then 113 else (if q < 32833011583 then 31 else 67))) else (if q < 34359670783 then (if q < 34355412991 then 89519 else 131) else (if q < 34359738367 then 33773 else (if q < 37652953087 then 31 else 19)))))

private def factor86 (q : ℕ) : ℕ :=
  (if q < 39303980761 then (if q < 38741332621 then (if q < 37847302111 then (if q < 37843238911 then 17 else 59) else (if q < 38627989471 then 19 else (if q < 38705689663 then 659 else 17011))) else (if q < 38803169407 then (if q < 38801249407 then 28867 else 521) else (if q < 38803485823 then 58897 else (if q < 38862546493 then 367 else 43)))) else (if q < 40548307231 then (if q < 40517649973 then (if q < 39316817941 then 107 else 23) else (if q < 40525365247 then 47 else (if q < 40543549687 then 1613 else 1741))) else (if q < 40555249663 then (if q < 40548499447 then 17 else 15511) else (if q < 40601684503 then 43 else (if q < 40696402303 then 43 else 293)))))

private def factor87 (q : ℕ) : ℕ :=
  (if q < 44631325201 then (if q < 40732721143 then (if q < 40727621503 then (if q < 40725524863 then 14561 else 19) else (if q < 40727972161 then 103 else (if q < 40730049631 then 175211 else 118973))) else (if q < 40801877407 then (if q < 40794718207 then 281 else 41) else (if q < 41464348543 then 15331 else (if q < 41466501343 then 8111 else 419)))) else (if q < 48092907007 then (if q < 48000639487 then (if q < 44634129151 then 59 else 22907) else (if q < 48003703057 then 3527 else (if q < 48028319743 then 983 else 17))) else (if q < 48100181263 then (if q < 48094144543 then 31 else 1783) else (if q < 48144015613 then 37 else (if q < 48860060167 then 75169 else 43)))))

private def factor88 (q : ℕ) : ℕ :=
  (if q < 50456625133 then (if q < 50384024863 then (if q < 48935698807 then (if q < 48914718913 then 61 else 71) else (if q < 48967524223 then 47 else (if q < 49115691007 then 19 else 103))) else (if q < 50398372351 then (if q < 50389527073 then 47 else 4271) else (if q < 50398748671 then 881 else (if q < 50398756831 then 337 else 19)))) else (if q < 51335914087 then (if q < 50465721343 then (if q < 50465468671 then 57349 else 1051) else (if q < 50465865727 then 19 else (if q < 51330977407 then 190759 else 811))) else (if q < 51339986407 then (if q < 51337267711 then 83 else 95929) else (if q < 51342475231 then 227 else (if q < 51346522663 then 263 else 29)))))

private def factor89 (q : ℕ) : ℕ :=
  (if q < 52593631231 then (if q < 51370784767 then (if q < 51348715783 then (if q < 51346669567 then 19 else 19) else (if q < 51354666367 then 43 else (if q < 51370784701 then 193789 else 29))) else (if q < 51371835373 then (if q < 51371431207 then 613 else 22721) else (if q < 51530825791 then 17 else (if q < 52593627103 then 113 else 19)))) else (if q < 55220480401 then (if q < 52597587967 then (if q < 52594241533 then 131 else 157) else (if q < 52614692863 then 479 else (if q < 52705622413 then 113 else 19))) else (if q < 55290900991 then (if q < 55286680837 then 17 else 79) else (if q < 55293404167 then 23 else (if q < 55297268863 then 27617 else 23)))))

private def factor90 (q : ℕ) : ℕ :=
  (if q < 60777760831 then (if q < 59737068031 then (if q < 55297595167 then (if q < 55297545727 then 113 else 97) else (if q < 56908279243 then 2081 else (if q < 59690934271 then 173 else 2381))) else (if q < 59848521727 then (if q < 59818694083 then 383 else 31) else (if q < 60521522161 then 61 else (if q < 60590036641 then 61 else 31)))) else (if q < 60865738561 then (if q < 60784345087 then (if q < 60780856831 then 70891 else 31) else (if q < 60865622023 then 17 else (if q < 60865625983 then 107 else 41))) else (if q < 60900761923 then (if q < 60900583423 then 179 else 571) else (if q < 60974170111 then 2143 else (if q < 60984131071 then 56489 else 19)))))

private def factor91 (q : ℕ) : ℕ :=
  (if q < 65497750567 then (if q < 65486256127 then (if q < 65464696447 then (if q < 65351486743 then 149 else 9161) else (if q < 65464696831 then 23039 else (if q < 65466466633 then 29 else 19))) else (if q < 65487909127 then (if q < 65486256223 then 29 else 17) else (if q < 65496154111 then 29 else (if q < 65497750453 then 1571 else 83063)))) else (if q < 65498243071 then (if q < 65497751287 then (if q < 65497751167 then 29 else 37) else (if q < 65497751551 then 101 else (if q < 65498242687 then 74381 else 2143))) else (if q < 65585831263 then (if q < 65549672701 then 53 else 31) else (if q < 68706369631 then 23 else (if q < 68710301761 then 139 else 151)))))

private def factor92 (q : ℕ) : ℕ :=
  (if q < 77251469311 then (if q < 75339505663 then (if q < 68719476703 then (if q < 68719345663 then 17 else 20897) else (if q < 71909258857 then 17 else (if q < 75305900167 then 47 else 103177))) else (if q < 75450843133 then (if q < 75387946111 then 23 else 13751) else (if q < 77162221687 then 19 else (if q < 77247548941 then 37 else 37)))) else (if q < 78756056167 then (if q < 77647094023 then (if q < 77252707327 then 31 else 31) else (if q < 77651247103 then 17 else (if q < 77739327487 then 379 else 49921))) else (if q < 81050112127 then (if q < 81050107903 then 157 else 29) else (if q < 81050206207 then 37 else (if q < 81082149607 then 23 else 2473)))))

private def factor93 (q : ℕ) : ℕ :=
  (if q < 82629085183 then (if q < 81470005471 then (if q < 81119412223 then (if q < 81096933373 then 61 else 173) else (if q < 81455905477 then 31 else (if q < 81469519903 then 89 else 307))) else (if q < 81589435903 then (if q < 81470005501 then 17 else 137) else (if q < 81603754783 then 19 else (if q < 82576185631 then 211 else 117773)))) else (if q < 82803949567 then (if q < 82643277823 then (if q < 82629304831 then 23 else 17) else (if q < 82666442983 then 41 else (if q < 82676520391 then 47 else 53))) else (if q < 89421835903 then (if q < 82928697343 then 47 else 47) else (if q < 96001278943 then 53 else (if q < 96007430143 then 307 else 1283)))))

private def factor94 (q : ℕ) : ℕ :=
  (if q < 100780544287 then (if q < 97877387263 then (if q < 97720120327 then (if q < 96200538493 then 19 else 1627) else (if q < 97829445631 then 131 else (if q < 97871343103 then 6761 else 367))) else (if q < 98146335943 then (if q < 98011876447 then 31 else 19) else (if q < 100767857503 then 17 else (if q < 100779057151 then 29 else 23)))) else (if q < 100918833151 then (if q < 100796720671 then (if q < 100780734463 then 17 else 137) else (if q < 100797513727 then 17 else (if q < 100913250301 then 79559 else 54181))) else (if q < 100930961311 then (if q < 100919266303 then 2477 else 1153) else (if q < 100930961407 then 11927 else (if q < 100931538943 then 109 else 79)))))

private def factor95 (q : ℕ) : ℕ :=
  (if q < 102710116351 then (if q < 102684950527 then (if q < 102684142621 then (if q < 102679972831 then 4817 else 47) else (if q < 102684167071 then 19 else (if q < 102684949501 then 829 else 81049))) else (if q < 102697576441 then (if q < 102697186687 then 29 else 28229) else (if q < 102697576447 then 251 else (if q < 102709332727 then 61 else 1993)))) else (if q < 103061651533 then (if q < 102742859353 then (if q < 102741569407 then 43 else 73) else (if q < 102742862407 then 17 else (if q < 102810773503 then 167 else 17))) else (if q < 103062437887 then (if q < 103061651551 then 23 else 109) else (if q < 105187992607 then 797 else (if q < 105188438527 then 463 else 37)))))

private def factor96 (q : ℕ) : ℕ :=
  (if q < 113946386431 then (if q < 110581749247 then (if q < 110460972871 then (if q < 105411244831 then 2137 else 37) else (if q < 110461190143 then 193 else (if q < 110581274623 then 23 else 191))) else (if q < 110586702871 then (if q < 110581889023 then 53 else 29) else (if q < 110594534431 then 114769 else (if q < 110594883583 then 43 else 97)))) else (if q < 119653138243 then (if q < 119043105823 then (if q < 116172466687 then 29 else 17) else (if q < 119474135551 then 167 else (if q < 119652368383 then 67 else 1061))) else (if q < 121430167681 then (if q < 119655211063 then 31 else 23) else (if q < 121707063391 then 8753 else (if q < 121786590097 then 17 else 61)))))

private def factor97 (q : ℕ) : ℕ :=
  (if q < 130995502591 then (if q < 130417626103 then (if q < 121878696007 then (if q < 121801524223 then 199 else 3727) else (if q < 121926010813 then 37 else (if q < 130417625983 then 31 else 31))) else (if q < 130905419773 then (if q < 130849046527 then 1721 else 151) else (if q < 130929393151 then 20051 else (if q < 130995501151 then 199 else 112997)))) else (if q < 131108446207 then (if q < 130996477951 then (if q < 130996237303 then 43 else 15641) else (if q < 131007415807 then 48121 else (if q < 131099345407 then 331 else 29))) else (if q < 131109289777 then (if q < 131109281791 then 1447 else 12107) else (if q < 131172288007 then 79 else (if q < 137413787647 then 251 else 19)))))

private def factor98 (q : ℕ) : ℕ :=
  (if q < 151372955647 then (if q < 143472040993 then (if q < 137437642753 then (if q < 137421914143 then 28627 else 7817) else (if q < 137437904893 then 89 else (if q < 137438953471 then 31 else 223))) else (if q < 150611812333 then (if q < 150592294273 then 41 else 1759) else (if q < 150901680067 then 239 else (if q < 151370511883 then 409 else 47)))) else (if q < 157511692801 then (if q < 155302197991 then (if q < 151389208573 then 263 else 29) else (if q < 155450185831 then 20369 else (if q < 157215923047 then 1033 else 21617))) else (if q < 162101460991 then (if q < 161997160447 then 342553 else 491) else (if q < 162164102641 then 137 else (if q < 162174198751 then 89 else 197)))))

private def factor99 (q : ℕ) : ℕ :=
  (if q < 162901051063 then (if q < 162193997821 then (if q < 162193989631 then (if q < 162193228927 then 23 else 19) else (if q < 162193994527 then 65141 else (if q < 162193997773 then 29 else 433))) else (if q < 162436481023 then (if q < 162436235263 then 130811 else 297023) else (if q < 162437003263 then 17 else (if q < 162806104063 then 17 else 3761)))) else (if q < 162940011007 then (if q < 162929641543 then (if q < 162920415103 then 97 else 239) else (if q < 162931467031 then 83903 else (if q < 162931933183 then 17 else 6373))) else (if q < 163207509631 then (if q < 162940321783 then 19 else 173) else (if q < 163208757247 then 17 else (if q < 165258610423 then 151 else 59)))))

private def factor100 (q : ℕ) : ℕ :=
  (if q < 192341731327 then (if q < 191739119743 then (if q < 170135017951 then (if q < 165837148423 then 109 else 23) else (if q < 178902661141 then 19 else (if q < 178902665761 then 12143 else 11969))) else (if q < 192113275063 then (if q < 192113242933 then 1987 else 37) else (if q < 192145236511 then 17623 else (if q < 192145260421 then 173 else 101)))) else (if q < 195754778623 then (if q < 192401076991 then (if q < 192400064503 then 37 else 3779) else (if q < 195389947903 then 23 else (if q < 195735175903 then 5669 else 366917))) else (if q < 201560896351 then (if q < 195921828253 then 81041 else 73) else (if q < 201561473023 then 19 else (if q < 201570130303 then 37 else 307)))))

private def factor101 (q : ℕ) : ℕ :=
  (if q < 205369509343 then (if q < 205349070847 then (if q < 201826500607 then (if q < 201594994687 then 59 else 23) else (if q < 205323909631 then 43 else (if q < 205344831487 then 139 else 66701))) else (if q < 205368334207 then (if q < 205361496061 then 29 else 16189) else (if q < 205369080703 then 23 else (if q < 205369376767 then 17 else 73351)))) else (if q < 205460033413 then (if q < 205386678271 then (if q < 205369900927 then 41 else 121421) else (if q < 205395152383 then 23 else (if q < 205418665471 then 41 else 19))) else (if q < 205485724831 then (if q < 205483138807 then 23 else 229) else (if q < 205486753663 then 19 else (if q < 205487341561 then 23 else 1861)))))

private def factor102 (q : ℕ) : ℕ :=
  (if q < 221189128183 then (if q < 221146828813 then (if q < 210420235303 then (if q < 205619462143 then 2099 else 17) else (if q < 210822456703 then 167 else (if q < 220881921607 then 307537 else 23))) else (if q < 221163498463 then (if q < 221150307901 then 17 else 53881) else (if q < 221163782143 then 23 else (if q < 221189068657 then 31 else 31)))) else (if q < 238763737087 then (if q < 221190182911 then (if q < 221189345281 then 304961 else 37) else (if q < 221190815743 then 101 else (if q < 238084788223 then 47 else 251))) else (if q < 243461542783 then (if q < 239354244223 then 17 else 59) else (if q < 243852021631 then 23099 else (if q < 243895982653 then 7043 else 17)))))

private def factor103 (q : ℕ) : ℕ :=
  (if q < 261944999941 then (if q < 261810839293 then (if q < 243936524287 then (if q < 243936002047 then 17 else 17) else (if q < 249919791103 then 17 else (if q < 249925473631 then 1747 else 43))) else (if q < 261856785601 then (if q < 261841485823 then 331 else 41) else (if q < 261858785791 then 1237 else (if q < 261858787303 then 227 else 19)))) else (if q < 261992505343 then (if q < 261991002271 then (if q < 261984616447 then 37 else 17) else (if q < 261991005151 then 9829 else (if q < 261992480767 then 89 else 54493))) else (if q < 261992972287 then (if q < 261992970487 then 4451 else 47) else (if q < 261993004927 then 17 else (if q < 262198690807 then 17 else 7901)))))

private def factor104 (q : ℕ) : ℕ :=
  (if q < 301223624671 then (if q < 274842190087 then (if q < 274825478527 then (if q < 262231949311 then 61 else 17) else (if q < 274827567103 then 23 else (if q < 274841993473 then 677 else 4507))) else (if q < 274875736063 then (if q < 274844352511 then 347 else 23) else (if q < 274877120383 then 79 else (if q < 301210394623 then 1511 else 719)))) else (if q < 310900371967 then (if q < 309005877247 then (if q < 301803360511 then 206383 else 10429) else (if q < 309010829311 then 199 else (if q < 309242789887 then 431 else 2557))) else (if q < 315042846847 then (if q < 310957309951 then 31 else 89) else (if q < 324387602431 then 29 else (if q < 324387989047 then 263 else 1931)))))

private def factor105 (q : ℕ) : ℕ :=
  (if q < 326417514343 then (if q < 325609636567 then (if q < 324436802023 then (if q < 324417388543 then 37 else 19) else (if q < 324441473023 then 1021 else (if q < 324441997183 then 23 else 449))) else (if q < 325823621911 then (if q < 325820956543 then 19 else 19) else (if q < 325840830463 then 61 else (if q < 326357745631 then 81869 else 131)))) else (if q < 357071651647 then (if q < 330517221247 then (if q < 330517220863 then 23 else 29) else (if q < 331732221823 then 229 else (if q < 357071651641 then 137 else 1783))) else (if q < 384226550143 then (if q < 384226525183 then 233 else 41) else (if q < 384683462623 then 67 else (if q < 384768671743 then 29 else 17)))))

private def factor106 (q : ℕ) : ℕ :=
  (if q < 410688614527 then (if q < 403186978783 then (if q < 392584955263 then (if q < 392044859383 then 73 else 3301) else (if q < 403073160031 then 133717 else (if q < 403116228607 then 31 else 353))) else (if q < 403653001207 then (if q < 403190054653 then 61 else 113) else (if q < 403675332607 then 8807 else (if q < 403723845631 then 773 else 494341)))) else (if q < 410738753527 then (if q < 410719891261 then (if q < 410698141663 then 29 else 163) else (if q < 410736570487 then 190031 else (if q < 410738753023 then 193 else 17))) else (if q < 410839657303 then (if q < 410739802111 then 19 else 53) else (if q < 410840465407 then 73 else (if q < 410966294527 then 157 else 193)))))

private def factor107 (q : ℕ) : ℕ :=
  (if q < 442300628983 then (if q < 420780701623 then (if q < 410974683127 then (if q < 410972585983 then 137573 else 17) else (if q < 412246606207 then 1009 else (if q < 420753754111 then 67 else 10169))) else (if q < 441843496447 then (if q < 441763856383 then 19 else 17) else (if q < 442298532223 then 20509 else (if q < 442300615807 then 17 else 95467)))) else (if q < 486225227647 then (if q < 442380365617 then (if q < 442378268677 then 29 else 13291) else (if q < 442381631281 then 1873 else (if q < 477893468671 then 303469 else 43))) else (if q < 486925908493 then (if q < 486921842503 then 23 else 109) else (if q < 487146360391 then 37 else (if q < 487812449407 then 101 else 15217)))))

private def factor108 (q : ℕ) : ℕ :=
  (if q < 523985911807 then (if q < 523717574623 then (if q < 523621679101 then (if q < 522878451583 then 679961 else 23) else (if q < 523717572607 then 29 else (if q < 523717574521 then 1879 else 23))) else (if q < 523918000261 then (if q < 523903273021 then 73 else 43) else (if q < 523982010367 then 37 else (if q < 523984953343 then 937 else 29)))) else (if q < 524397381631 then (if q < 523985944543 then (if q < 523985942527 then 223 else 22643) else (if q < 523986010111 then 151 else (if q < 524029663231 then 47 else 2939))) else (if q < 549655150591 then (if q < 549650956927 then 316499 else 17) else (if q < 549684510853 then 18719 else (if q < 549751488511 then 1451 else 19)))))

private def factor109 (q : ℕ) : ℕ :=
  (if q < 648696686881 then (if q < 620850710461 then (if q < 602447249407 then (if q < 549754732543 then 18583 else 17) else (if q < 603618281983 then 29 else (if q < 619224032743 then 439 else 43))) else (if q < 621800743903 then (if q < 621800743327 then 3623 else 653) else (if q < 647988641791 then 31 else (if q < 648404568583 then 149 else 29)))) else (if q < 651223135327 then (if q < 648775958527 then (if q < 648775462903 then 137 else 109) else (if q < 648775979281 then 43 else (if q < 648775991167 then 5153 else 149))) else (if q < 651722605063 then (if q < 651641913343 then 239 else 43) else (if q < 651723538303 then 2251 else (if q < 652715491327 then 137 else 35111)))))

private def factor110 (q : ℕ) : ℕ :=
  (if q < 784130987713 then (if q < 768580946047 then (if q < 663429576703 then (if q < 661034438653 then 83 else 2351) else (if q < 663464021503 then 311 else (if q < 715374687193 then 29 else 491))) else (if q < 782875739413 then (if q < 769604353087 then 29 else 37) else (if q < 782967399463 then 15083 else (if q < 782969620183 then 67 else 47)))) else (if q < 807453851647 then (if q < 806239548703 then (if q < 806098264063 then 168263 else 311) else (if q < 806244306247 then 179 else (if q < 807447498751 then 59 else 53))) else (if q < 821396283391 then (if q < 821379325951 then 17 else 2243) else (if q < 821446049791 then 211 else (if q < 821476327423 then 233 else 1987)))))

private def factor111 (q : ℕ) : ℕ :=
  (if q < 821949366247 then (if q < 821577493501 then (if q < 821546647423 then (if q < 821544362623 then 371071 else 127) else (if q < 821546712823 then 89 else (if q < 821546713087 then 41 else 29))) else (if q < 821932556287 then (if q < 821932555231 then 17 else 221623) else (if q < 821932589047 then 967 else (if q < 821949365983 then 103 else 367)))) else (if q < 884757381127 then (if q < 841498099711 then (if q < 824493212287 then 24517 else 23) else (if q < 841561407487 then 19 else (if q < 883688996863 then 31 else 31))) else (if q < 957416996863 then (if q < 957414257671 then 17 else 66413) else (if q < 957576347647 then 151 else (if q < 968344354591 then 2273 else 17)))))

private def factor112 (q : ℕ) : ℕ :=
  (if q < 1047779999767 then (if q < 975744008191 then (if q < 973850017663 then (if q < 972493709311 then 3137 else 499) else (if q < 973851816991 then 1559 else (if q < 974412190783 then 19 else 279551))) else (if q < 1043523208183 then (if q < 999496117693 then 82723 else 977) else (if q < 1045695875071 then 59 else (if q < 1047427142407 then 17 else 47)))) else (if q < 1047971881951 then (if q < 1047841980673 then (if q < 1047838097407 then 829 else 31531) else (if q < 1047964009087 then 17 else (if q < 1047969923071 then 17 else 29))) else (if q < 1047972019711 then (if q < 1047971881981 then 3251 else 53) else (if q < 1048867561471 then 23 else (if q < 1049189158903 then 349 else 50221)))))

private def factor113 (q : ℕ) : ℕ :=
  (if q < 1236023508991 then (if q < 1099375247623 then (if q < 1099368760351 then (if q < 1099301914111 then 211 else 19427) else (if q < 1099371118591 then 43 else (if q < 1099373215741 then 1423 else 23))) else (if q < 1204738354207 then (if q < 1204620965413 then 61 else 17) else (if q < 1207213442047 then 167 else (if q < 1236021166591 then 73 else 347)))) else (if q < 1297431943783 then (if q < 1242353504383 then (if q < 1236043311043 then 233 else 383521) else (if q < 1296636529333 then 1231 else (if q < 1296803299327 then 151 else 101))) else (if q < 1297900693303 then (if q < 1297762179157 then 137 else 41) else (if q < 1302438546271 then 2423 else (if q < 1303443347671 then 354911 else 19001)))))

private def factor114 (q : ℕ) : ℕ :=
  (if q < 1612479049351 then (if q < 1305666322423 then (if q < 1305660076543 then (if q < 1303455463423 then 47 else 31) else (if q < 1305660077053 then 19 else (if q < 1305666321823 then 41 else 107))) else (if q < 1430749374463 then (if q < 1322292445183 then 17 else 74873) else (if q < 1565881336567 then 383693 else (if q < 1565942337373 then 919 else 23)))) else (if q < 1643349323773 then (if q < 1614611996671 then (if q < 1612563087391 then 151 else 408803) else (if q < 1642959208447 then 4889 else (if q < 1643154987007 then 37 else 172243))) else (if q < 1643898732031 then (if q < 1643898191863 then 2459 else 17) else (if q < 1644972376063 then 617 else (if q < 1767373985791 then 19 else 421)))))

private def factor115 (q : ℕ) : ℕ :=
  (if q < 2095943763943 then (if q < 1911586168831 then (if q < 1769513074711 then (if q < 1769392308223 then 95723 else 31) else (if q < 1769526493183 then 59 else (if q < 1904343397441 then 805061 else 815197))) else (if q < 1951249797631 then (if q < 1944900910591 then 89 else 69439) else (if q < 2094870298111 then 307 else (if q < 2094870298621 then 191089 else 29)))) else (if q < 2198603795461 then (if q < 2095944040447 then (if q < 2095943770111 then 47 else 1427) else (if q < 2098378317823 then 1187 else (if q < 2098756608127 then 1259 else 37))) else (if q < 2198603827711 then (if q < 2198603827687 then 107 else 23) else (if q < 2198734899223 then 4591 else (if q < 2198746431487 then 31 else 61)))))

private def factor116 (q : ℕ) : ℕ :=
  (if q < 2595103917127 then (if q < 2483402841823 then (if q < 2199023255551 then (if q < 2199006478303 then 17 else 26627) else (if q < 2409788997631 then 13367 else (if q < 2412438736087 then 353 else 25919))) else (if q < 2487658479463 then (if q < 2483402841847 then 23 else 179) else (if q < 2593604501503 then 439 else (if q < 2595091662847 then 127 else 757)))) else (if q < 2611332644863 then (if q < 2606416817023 then (if q < 2604892541311 then 1283 else 2459) else (if q < 2606572200151 then 79 else (if q < 2611320154111 then 41 else 43))) else (if q < 2862442578271 then (if q < 2641144315903 then 17 else 23) else (if q < 3077382459757 then 1451 else (if q < 3077946048511 then 34687 else 251)))))

private def factor117 (q : ℕ) : ℕ :=
  (if q < 3285918416383 then (if q < 3229809052663 then (if q < 3225520439293 then (if q < 3225520437793 then 97 else 38287) else (if q < 3229223993311 then 17 else (if q < 3229789995007 then 61 else 67))) else (if q < 3285784199167 then (if q < 3229815406591 then 1433 else 31) else (if q < 3285910028287 then 59 else (if q < 3285918414847 then 1462627 else 330427)))) else (if q < 3366723764863 then (if q < 3286322438143 then (if q < 3286309974007 then 137 else 43) else (if q < 3287730225151 then 67 else (if q < 3287796383743 then 2113 else 17))) else (if q < 3538349261023 then (if q < 3534747969937 then 47 else 83) else (if q < 3820219793407 then 3511 else (if q < 3828846576283 then 19 else 19)))))

private def factor118 (q : ℕ) : ℕ :=
  (if q < 4194957514753 then (if q < 4189740597247 then (if q < 3830305390591 then (if q < 3829657030687 then 631 else 37313) else (if q < 3902346885343 then 59 else (if q < 4188973428733 then 37 else 61))) else (if q < 4191856036351 then (if q < 4191119999071 then 19 else 19) else (if q < 4191867699223 then 1901 else (if q < 4191887532031 then 223 else 1153)))) else (if q < 4398011908063 then (if q < 4397241073663 then (if q < 4197525225463 then 12377 else 3769) else (if q < 4397492862967 then 401 else (if q < 4398011777023 then 41 else 17))) else (if q < 4398012891133 then (if q < 4398012882943 then 31 else 2297) else (if q < 4398012956671 then 4421 else (if q < 4818953416831 then 311 else 41)))))

private def factor119 (q : ℕ) : ℕ :=
  (if q < 6261084520447 then (if q < 5190988832383 then (if q < 5186296783903 then (if q < 5182959932221 then 43 else 17) else (if q < 5190183325687 then 46747 else (if q < 5190207928831 then 17 else 23))) else (if q < 5209754185087 then (if q < 5191048716631 then 199 else 19) else (if q < 5213453287423 then 283 else (if q < 5221708991143 then 1627 else 227)))) else (if q < 6573434516863 then (if q < 6572323463533 then (if q < 6459571601473 then 151 else 179) else (if q < 6572373701623 then 109 else (if q < 6572619948031 then 37507 else 23))) else (if q < 6575594928127 then (if q < 6575410283521 then 17 else 2879) else (if q < 6595945698301 then 137 else (if q < 6731984273407 then 43 else 23)))))

private def factor120 (q : ℕ) : ℕ :=
  (if q < 8395026432511 then (if q < 8379481192351 then (if q < 7794341766271 then (if q < 6734680686583 then 189593 else 25667) else (if q < 8377946857471 then 925997 else (if q < 8379481190593 then 31 else 152981))) else (if q < 8379481193983 then (if q < 8379481192447 then 51913 else 1979) else (if q < 8383759253503 then 337 else (if q < 8389915029511 then 1907377 else 4201)))) else (if q < 8796075720703 then (if q < 8794415310847 then (if q < 8794415181847 then 108917 else 752299) else (if q < 8794985725951 then 661 else (if q < 8796023816191 then 23 else 20333))) else (if q < 9657707536381 then (if q < 8796093022207 then 47 else 431) else (if q < 10367818268671 then 163 else (if q < 10374463821823 then 17 else 29)))))

private def factor121 (q : ℕ) : ℕ :=
  (if q < 12899832394783 then (if q < 10445280616447 then (if q < 10419570165247 then (if q < 10374493503487 then 337 else 197) else (if q < 10443417982303 then 223 else (if q < 10443447861247 then 5741 else 23))) else (if q < 10445360463871 then (if q < 10445330574463 then 2221 else 660277) else (if q < 12286700872273 then 17 else (if q < 12897572225023 then 23 else 17)))) else (if q < 13144747409407 then (if q < 12919207886887 then (if q < 12899897366527 then 13697 else 37) else (if q < 12919244849023 then 17 else (if q < 12919244849143 then 41 else 173))) else (if q < 13146894886933 then (if q < 13145239896031 then 59 else 127) else (if q < 14138991879751 then 33359 else (if q < 14139032331847 then 229 else 19)))))

private def factor122 (q : ℕ) : ℕ :=
  (if q < 20839181320183 then (if q < 17592186036223 then (if q < 16757854828543 then (if q < 15519157551103 then 37 else 129361) else (if q < 16767518769151 then 19 else (if q < 16767550128127 then 43 else 1571))) else (if q < 19776375651607 then (if q < 19775178122653 then 17 else 479) else (if q < 19867222734781 then 1999 else (if q < 20748986997313 then 331 else 19)))) else (if q < 25799868535057 then (if q < 20853813133303 then (if q < 20853753486457 then 2131 else 59) else (if q < 24576327409663 then 2341 else (if q < 24619059676417 then 157 else 324329))) else (if q < 26938722744721 then (if q < 26302379720191 then 83 else 69941) else (if q < 28277983772671 then 13033 else (if q < 28278064676863 then 43 else 29669)))))

private def factor123 (q : ℕ) : ℕ :=
  (if q < 41773791444991 then (if q < 35184095264767 then (if q < 33579945106783 then (if q < 33517924777951 then 65579 else 103) else (if q < 33580105730047 then 67 else (if q < 35177929637887 then 83 else 559201))) else (if q < 41463679457791 then (if q < 39734445469567 then 31013 else 3697) else (if q < 41471154424423 then 71 else (if q < 41471273074687 then 863 else 127)))) else (if q < 56556129327391 then (if q < 42258309054463 then (if q < 41781122465791 then 283 else 17) else (if q < 51599342650423 then 41 else (if q < 52767565586431 then 22067 else 41))) else (if q < 62236354821301 then (if q < 56617928228863 then 9721 else 53) else (if q < 67023574859743 then 127 else (if q < 70368190529023 then 157 else 29)))))

private def factor124 (q : ℕ) : ℕ :=
  (if q < 133856883605503 then (if q < 98476238705671 then (if q < 83057017094143 then (if q < 70368542851063 then 17 else 19) else (if q < 83066114729887 then 131 else (if q < 83562881613823 then 5119 else 7853))) else (if q < 105157175416543 then (if q < 100363484002303 then 17 else 929) else (if q < 105157678366903 then 167 else (if q < 105209518850047 then 41 else 79)))) else (if q < 140737488355327 then (if q < 134071699111807 then (if q < 134047149719551 then 11311 else 2437) else (if q < 134238640472191 then 23 else (if q < 140736412516351 then 2298853 else 31))) else (if q < 166132229459743 then (if q < 165991896055807 then 2351 else 29) else (if q < 210315958452583 then 83 else (if q < 210323838336511 then 17 else 17)))))

private def factor125 (q : ℕ) : ℕ :=
  (if q < 562949953421311 then (if q < 420838075400191 then (if q < 281474976579583 then 31 else (if q < 393221238554623 then 19 else 79)) else (if q < 490107744518143 then (if q < 430846993498111 then 37 else 5427251) else (if q < 562948342546423 then 103 else 316321))) else (if q < 9007199254740991 then (if q < 1125896685617023 then 127 else (if q < 9007173480742783 then 2339 else 19)) else (if q < 27585252092248063 then (if q < 26920236906635263 then 6361 else 43) else (if q < 36028797018963967 then 23 else 23))))

private def witness (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else (if q < 3451905607 then (if q < 93937663 then (if q < 5062271 then (if q < 589201 then (if q < 74023 then (if q < 12247 then factor0 q else (if q < 36041 then factor1 q else factor2 q)) else (if q < 231863 then (if q < 137603 then factor3 q else factor4 q) else (if q < 373991 then factor5 q else factor6 q))) else (if q < 2192923 then (if q < 1155067 then (if q < 747367 then factor7 q else factor8 q) else (if q < 1567231 then factor9 q else factor10 q)) else (if q < 3145343 then (if q < 2531327 then factor11 q else factor12 q) else (if q < 4402207 then factor13 q else factor14 q)))) else (if q < 25075711 then (if q < 12320767 then (if q < 8015263 then (if q < 6291443 then factor15 q else factor16 q) else (if q < 10384273 then factor17 q else factor18 q)) else (if q < 18858271 then (if q < 14856823 then factor19 q else factor20 q) else (if q < 23439313 then factor21 q else factor22 q))) else (if q < 50331583 then (if q < 37862581 then (if q < 29738143 then factor23 q else factor24 q) else (if q < 47030623 then factor25 q else factor26 q)) else (if q < 67100287 then (if q < 59439103 then factor27 q else factor28 q) else (if q < 79196191 then factor29 q else factor30 q))))) else (if q < 644810623 then (if q < 244069417 then (if q < 151344007 then (if q < 118932223 then (if q < 100302847 then factor31 q else factor32 q) else (if q < 134193151 then factor33 q else factor34 q)) else (if q < 196868641 then (if q < 161978623 then factor35 q else factor36 q) else (if q < 205458943 then factor37 q else factor38 q))) else (if q < 401096671 then (if q < 318728191 then (if q < 301761631 then factor39 q else factor40 q) else (if q < 376126147 then factor41 q else factor42 q)) else (if q < 476438527 then (if q < 431980543 then factor43 q else factor44 q) else (if q < 591364063 then factor45 q else factor46 q)))) else (if q < 1604190967 then (if q < 1024213633 then (if q < 802537951 then (if q < 764618773 then factor47 q else factor48 q) else (if q < 948661723 then factor49 q else factor50 q)) else (if q < 1274911543 then (if q < 1207054207 then factor51 q else factor52 q) else (if q < 1503130687 then factor53 q else factor54 q))) else (if q < 2357874943 then (if q < 1894506463 then (if q < 1725738823 then factor55 q else factor56 q) else (if q < 2046558781 then factor57 q else factor58 q)) else (if q < 3000539383 then (if q < 2461101361 then factor59 q else factor60 q) else (if q < 3149921791 then factor61 q else factor62 q)))))) else (if q < 96180058783 then (if q < 16374529783 then (if q < 6574203133 then (if q < 4857818311 then (if q < 3811500031 then factor63 q else (if q < 4097368063 then factor64 q else factor65 q)) else (if q < 6017564911 then (if q < 5161011601 then factor66 q else factor67 q) else (if q < 6307454143 then factor68 q else factor69 q))) else (if q < 10200547327 then (if q < 8185782013 then (if q < 7467085447 then factor70 q else factor71 q) else (if q < 9661754911 then factor72 q else factor73 q)) else (if q < 13148554813 then (if q < 12614914303 then factor74 q else factor75 q) else (if q < 15196086271 then factor76 q else factor77 q)))) else (if q < 37836309607 then (if q < 25670189023 then (if q < 20277592063 then (if q < 19290555421 then factor78 q else factor79 q) else (if q < 24018157567 then factor80 q else factor81 q)) else (if q < 29924194303 then (if q < 26350813183 then factor82 q else factor83 q) else (if q < 32748875647 then factor84 q else factor85 q))) else (if q < 55297281223 then (if q < 48860060173 then (if q < 40701445957 then factor86 q else factor87 q) else (if q < 51346665463 then factor88 q else factor89 q)) else (if q < 68710694911 then (if q < 62481368407 then factor90 q else factor91 q) else (if q < 81096900607 then factor92 q else factor93 q))))) else (if q < 652835028991 then (if q < 205487341567 then (if q < 137421651967 then (if q < 105410946337 then (if q < 102672153631 then factor94 q else factor95 q) else (if q < 121792556503 then factor96 q else factor97 q)) else (if q < 165258610687 then (if q < 162192760381 then factor98 q else factor99 q) else (if q < 201570385921 then factor100 q else factor101 q))) else (if q < 391470334141 then (if q < 262216890367 then (if q < 243896680333 then factor102 q else factor103 q) else (if q < 324387995551 then factor104 q else factor105 q)) else (if q < 522878449663 then (if q < 410971410181 then factor106 q else factor107 q) else (if q < 549751611391 then factor108 q else factor109 q)))) else (if q < 3828966754303 then (if q < 1303447076863 then (if q < 969947346943 then (if q < 821540432941 then factor110 q else factor111 q) else (if q < 1099301913847 then factor112 q else factor113 q)) else (if q < 2199005886463 then (if q < 1767374622721 then factor114 q else factor115 q) else (if q < 3078417412351 then factor116 q else factor117 q))) else (if q < 14156117254273 then (if q < 6732491225983 then (if q < 4944094035967 then factor118 q else factor119 q) else (if q < 10374473097343 then factor120 q else factor121 q)) else (if q < 70368206258143 then (if q < 33392742662143 then factor122 q else factor123 q) else (if q < 226223870076031 then factor124 q else factor125 q)))))))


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
    (done : smartWalk witness pick (fun t => front.contains t) 28 s=true) : impossible s := by
  intro a P C ha Q fit
  exact smart_sound witness pick (fun t => front.contains t)
    (fun t ht => @fromFront front proved t (List.contains_iff_mem.mp ht)) 28 s done C ha Q fit

private def state0 : State := ⟨131071,[47,61,103,1811,131071],0,1188096553011965926613495882711040,594324471924652560187642469788865⟩
private def state1 : State := ⟨1811,[47,61,103,1811],0,9064457344146468556316344320,4534370470391257869304746815⟩
private def state2 : State := ⟨249727,[28387,131071,210943,249727],1,1914002798695589897439306848782462978012678717440,957442161912486977179685989436797022809022374255⟩
private def state3 : State := ⟨28387,[103,1951,28387],1,277203191527124537076895564431360,138667701564542484291687441817105⟩
private def state4 : State := ⟨524287,[47,103,2927,131071,154591,524287],0,751879898215086728991514559168909550325302558720,376112890752021106528292408731573689013432540235⟩
private def state5 : State := ⟨4831,[47,103,2927,4831],0,70775282943095626487718016450560,35404487318708397639906723171605⟩
private def state6 : State := ⟨46831,[47,151,8191,13183,46831],0,74085724400113184112921988188065161543680,37060039847672720492369204039746464874565⟩
private def state7 : State := ⟨28387,[103,2927,8191,28387],0,3406272817485306311600892695732551680,1704031803725727954800005660558316735⟩
private def state8 : State := ⟨2927,[47,103,151,2927],0,14647202595839326673782702080,7328604288699730416043618955⟩
private def pick8 (s : State) : Option Offer :=
  if s.den=103723953852668342500807668909346563122165 then some ⟨131071,9506497,524286,71589433399271774548158929084345,[(47,883797505398218972537678547597854),(151,233902779657644889100586514858436),(2927,151052491630464844633418129542079),(8191,2596485192636209709384415760037910),(13183,137299101163144019195987820955507),(131071,162260592151167408613834878265715)]⟩ else none
private def state9 : State := ⟨16381,[103,3623,11467,16381],0,27900780648022143998322912070745330810880,13957062804634313103449626749472682357315⟩
private def state10 : State := ⟨8191,[47,61,103,3623,8191],0,148512069126495740826686985338880,74302565620506723241680055962845⟩
private def pick10 (s : State) : Option Offer :=
  if s.den=16045692766503370510401711819856838886935 then some ⟨131071,864373,524286,787350754641661559218935823844031,[(47,1615480372859582834730943063270809),(61,2093602248386054036347772560065776),(3623,2935113355940298127945612691868446),(13183,787350754641661559218935823844031),(16381,787350754641661559218935823844031)]⟩ else 
  if s.den=2103124996598363276168862769940455729749457385 then some ⟨183487,7753117,524286,87779500018105869797495538228501,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(3623,2935113355940298127945612691868446),(13183,125941498584425181895225875670709),(16381,110494705175543544399019428798097),(131071,162260592151167408613834878265715)]⟩ else none
private def state11 : State := ⟨524287,[8191,79087,131071,154591,183487,524287],0,150926001829397589506669964756685175304525377304921778295930880,75497650118498033851025540105216751981043627859831974343290085⟩
private def state12 : State := ⟨1236727,[47,79087,131071,262111,499711,524287,1236727],0,133240813863462521225881974691099638838691828078530178002105515152580280320,66650917704101587154811820954798072013997608759720074545429244536442341485⟩
private def state13 : State := ⟨499711,[47,79087,131071,154591,262111,499711],0,205491170376428799143805465645280630139522500914995725735034880,102792919725780369432729391823949076191473151999455618193725765⟩
private def pick13 (s : State) : Option Offer :=
  if s.den=102792919725780369432729391823949076191473151999455618193725765 then some ⟨770047,18563641,18563641,36661166515872448024972537168950,[(47,36661166515872448024972537168950),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(262111,36661166515872448024972537168950),(499711,36661166515872448024972537168950)]⟩ else none
private def state14 : State := ⟨1048573,[47,61,79087,131071,154591,524221,1048573],0,118510718894039843464574903400949632195457871326691742819558299815756431360,59282494124895489747238348289199796954659783154145007611022827676412901165⟩
private def pick14 (s : State) : Option Offer :=
  if s.den=248646845915719530677639134317290321572817843349718935217692326461176015382225715 then some ⟨4194271,162998265,162998265,4175288208386002924182961179762,[(47,13242864009547068217335499655093),(61,85119641923893259356547862563745),(79087,4175288208386002924182961179762),(154591,10173928877003905616182129701645),(524221,4175288208386002924182961179762),(1048573,4175288208386002924182961179762),(4194271,20282570392060316055143472046468)]⟩ else none
private def state15 : State := ⟨2473453,[47,61,79087,131071,524221,524287,2473453],0,345729612293844392592413003808697189667144928179011326839087773220968714658119680,172943920924217413231123580225567164712852720150923578161649303436454629192821755⟩
private def state16 : State := ⟨4194271,[47,61,524221,524287,1236727,2530783,4194271],0,1483694246139681349551788195123564418547339134660794166469620472191156672762573131612160,742186472978022293502368729758971930156215712055214432854469298922284300223421713219655⟩
private def state17 : State := ⟨524287,[47,61,79087,131071,154591,524221,524287],0,113020844398239746040408119408787202615607359448824539631497919856640,56536353811222957054242621438087569444053759875702509611655867237105⟩
private def pick17 (s : State) : Option Offer :=
  if s.den=293263576125658459655517177790024640657146706001745085554340020034228260670085785 then some ⟨4194271,122696577,122696577,5546729586774673648204132172845,[(47,7244223340929165525336331133210),(61,85119641923893259356547862563745),(79087,5546729586774673648204132172845),(524221,5546729586774673648204132172845),(524287,40564901414425672137713545389419),(1236727,5546729586774673648204132172845),(4194271,20282570392060316055143472046468)]⟩ else none
private def state18 : State := ⟨770047,[61,79087,131071,154591,262111,524287,770047],0,166020264672554223132421362580162159924122253413340987394950441205760,83048274760589149253365217933915311648494176370281027312768404162235⟩
private def state19 : State := ⟨262111,[47,61,79087,131071,154591,262111],0,411219203013793543368591239844711814284072627663525642240,205704736789425026530793582338489799487049818794174269115⟩
private def pick19 (s : State) : Option Offer :=
  if s.den=107848319337117278884750174903499801503666888346141245031496005 then some ⟨1048573,60992773,60992773,11158120878384672343504520033276,[(47,11708396443275486916758814678369),(61,85119641923893259356547862563745),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(262111,11158120878384672343504520033276),(524287,40564901414425672137713545389419)]⟩ else none
private def state20 : State := ⟨1048447,[79087,131071,154591,499711,524287,770047,1048447],0,331849274000205663799794175750631973040011917990749805972421899503250964480,166001020706720199952007996977672910410906369632854822285889655076952971045⟩
private def state21 : State := ⟨154591,[47,61,8191,79087,131071,154591],0,1568868281550610210019347606537326846096602321387520,784800091523915541624707022362624229761627016012965⟩
private def pick21 (s : State) : Option Offer :=
  if s.den=784800091523915541624707022362624229761627016012965 then some ⟨524287,3454275,3454275,197021005519791251978128323559513,[(47,883797505398218972537678547597854),(61,197021005519791251978128323559513),(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(131071,197021005519791251978128323559513),(154591,550295484886609424340354464015099)]⟩ else 
  if s.den=392173238535507359220823970851849316478412397798854753115 then some ⟨770047,4406047,4406047,154461523865241774980327993519710,[(47,154461523865241774980327993519710),(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,154461523865241774980327993519710)]⟩ else 
  if s.den=411460485584799107571792770633433169549034143344389380955 then some ⟨770047,29361577,29361577,23178752757111000098078833261018,[(47,23178752757111000098078833261018),(61,85119641923893259356547862563745),(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=205611330712065546843808137206003522588517400804768161946404005 then some ⟨1048447,40333045,40333045,16873626423243693277478782344937,[(47,16873626423243693277478782344937),(8191,16873626423243693277478782344937),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,16873626423243693277478782344937),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=301991825814551835445917836282554010606252031687814706071946405 then some ⟨770047,10730809,10730809,63421568107481637864092932309534,[(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,63421568107481637864092932309534),(770047,63421568107481637864092932309534)]⟩ else 
  if s.den=316843912543117798388336307647963311911725094979917009636254885 then some ⟨1048447,11885229,11885229,57261390070134696346763635337909,[(61,85119641923893259356547862563745),(8191,57261390070134696346763635337909),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(524287,649039583206376793321535588270083),(770047,57261390070134696346763635337909)]⟩ else 
  if s.den=158330388380833938150433924631071394558720058937509308802342564838235 then some ⟨1048573,17747997,17747997,38346002303351579726250191211073,[(8191,38346002303351579726250191211073),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,38346002303351579726250191211073),(524287,40564901414425672137713545389419),(770047,38346002303351579726250191211073)]⟩ else 
  if s.den=215572582851072986391750110029222775247363303321556765088221439830235 then some ⟨1048573,49072789,49072789,13868474723168412680329809965836,[(47,13868474723168412680329809965836),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,13868474723168412680329809965836),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=332194049574094226366856036744584190483912440656409049002102525413595 then some ⟨1048573,14106157,14106157,48245935008512731492124269910192,[(61,85119641923893259356547862563745),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(524287,48245935008512731492124269910192),(770047,48245935008512731492124269910192),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=166020970335656185028214951652176425406620768360280948458798750240122588655 then some ⟨1048573,69607297,69607297,9777203873350762735791180267545,[(8191,9777203873350762735791180267545),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,10639974203868356764326386018562),(770047,9777203873350762735791180267545),(1048573,9777203873350762735791180267545)]⟩ else 
  if s.den=903317932542316924028678375098269259183701087014845024444090664753873867051228992751285 then some ⟨2096893,25130841,25130841,27080857892574185118864474725042,[(61,85119641923893259356547862563745),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(770047,27080857892574185118864474725042),(1048573,27080857892574185118864474725042),(1236727,275147742443304712170177232007550),(2096893,27080857892574185118864474725042)]⟩ else none
private def state22 : State := ⟨131071,[47,61,4831,8191,79087,131071],0,10148444172729573393314968475324252523394498560,5076622128868534013135997712432316433438085115⟩
private def pick22 (s : State) : Option Offer :=
  if s.den=179218707149417359202103586425029316873165470477622365601362255 then some ⟨524287,33980677,33980677,20027992198091783954944429590486,[(4831,20027992198091783954944429590486),(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(131071,162260592151167408613834878265715),(366973,20027992198091783954944429590486),(524287,649039583206376793321535588270083)]⟩ else none
private def state23 : State := ⟨262111,[79087,154591,183487,262111],0,575666726094016644940308146794330454859587999761390632960,287967170764556842040235613084072585381055382968670828155⟩
private def state24 : State := ⟨154591,[47,61,8191,79087,154591],0,11969515087513810806422024586008658188603228160,5987595208123196905682469977055368691484973915⟩
private def pick24 (s : State) : Option Offer :=
  if s.den=1568701930343596576235842689885661378859682163138819128155 then some ⟨524287,2464429,2464429,276155139321066635284177070982178,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(79087,276155139321066635284177070982178),(154591,550295484886609424340354464015099),(499711,276155139321066635284177070982178),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=211378559383353899614807207765498906125226199896286128286807855 then some ⟨524287,24665893,24665893,27591327581039815867471297911799,[(8191,649117583396643152748686355676436),(79087,268914799394762933720387301183404),(154591,550295484886609424340354464015099),(366973,27591327581039815867471297911799),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=215546062053085999897251372168123974139646057489812214605444111000305 then some ⟨524287,26438773,26438773,25741161809660263996621523051147,[(47,883797505398218972537678547597854),(79087,268914799394762933720387301183404),(154591,550295484886609424340354464015099),(499711,25741161809660263996621523051147),(524221,25741161809660263996621523051147),(524287,649039583206376793321535588270083)]⟩ else none
private def state25 : State := ⟨154591,[47,61,4943,8191,131071,154591],0,19836995265408282040503585961679734550078423040,9923250237383078655464324381537094968346593195⟩
private def pick25 (s : State) : Option Offer :=
  if s.den=2600993042970716129462409527969069499248293888934645 then some ⟨499711,3537317,524286,192395743395877985186724631935317,[(47,883797505398218972537678547597854),(61,192395743395877985186724631935317),(4943,192395743395877985186724631935317),(131071,192395743395877985186724631935317),(154591,550295484886609424340354464015099),(262111,1298242596318104854692207880018955)]⟩ else none
private def state26 : State := ⟨4943,[47,61,4831,4943],0,119505805625227041446474683514880,59789675714511653411021159083445⟩
private def pick26 (s : State) : Option Offer :=
  if s.den=38731848607766279445003072475469908930565 then some ⟨183487,7191253,524286,94637851545742713672672789410071,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(4831,144338754661004147340633616525022),(8191,2596485192636209709384415760037910),(79087,268914799394762933720387301183404)]⟩ else 
  if s.den=64190348968459215966416702017174964702645 then some ⟨154591,6766189,524286,100583169320555031336953374323942,[(47,1615480372859582834730943063270809),(61,2093602248386054036347772560065776),(4831,144338754661004147340633616525022),(4943,100583169320555031336953374323942),(8191,2596485192636209709384415760037910),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=75708968706907543663085841883689717545045 then some ⟨154591,1895921,524286,358962601206419954695764863020947,[(47,1615480372859582834730943063270809),(61,2093602248386054036347772560065776),(4943,358962601206419954695764863020947),(8191,2596485192636209709384415760037910),(154591,550295484886609424340354464015099)]⟩ else none
private def state27 : State := ⟨3079627,[61,103,6143,131071,154591,3079627],0,1243694792222563419464544253794706405645749916215898275840,622131766011264693221174343896067880233734481873253824965⟩
private def state28 : State := ⟨7995391,[47,103,6143,16381,154591,4194271,7995391],0,13542907391361871309510748560823877314182540282839766779266334720,6774550008797685868354542100630072949163989149090063730152868495⟩
private def pick28 (s : State) : Option Offer :=
  if s.den=463655491491349594555246298586747892110989121955574525708785138537805184956976990914419523695904140980859685 then some ⟨32749121311,960820889189,960820889189,708315921832550018279626789,[(154591,708315921832550018279626789),(4194271,4951799117043592163441359179),(197096191,6744057249747966192485348706),(1023410041,5195290030597657482181491162),(2591657983,708315921832550018279626789)]⟩ else none
private def state29 : State := ⟨23982271,[47,103,16381,154591,4194271,23982271],0,40622109426335925514806898637275917158702805155021819982926315520,20320343834846661866536477420331248367543252258024318233316790095⟩
private def state30 : State := ⟨29063107,[61,103,16381,4194271,25161727,29063107],0,1238667282303390476083187928383163599929109787408111104545936434360483840,619616869039478704744093186665717976484160971525192889917394137914266605⟩
private def state31 : State := ⟨29063107,[61,103,6143,16381,4194271,29063107],0,49228227977958845914048030738714113749624421160904016788749025280,24625371264837215058572616524522262580949271547425694981802884115⟩
private def state32 : State := ⟨4194271,[47,61,103,6143,16381,154591,4194271],0,1693839075227564991123730839066286845495823129477549916160,847306905790809463646561137614167080654840913857754264945⟩
private def state33 : State := ⟨154591,[47,61,103,6143,16381,131071,154591],0,403845786641296747355376770764100860768167426785280,202015297960196054009519446314786784319573273605295⟩
private def pick33 (s : State) : Option Offer :=
  if s.den=202015297960196054009519446314786784319573273605295 then some ⟨12867583,191565745,191565745,3552643160925649452237659790709,[(47,13738592772474343246738198028769),(61,21279906488690295119593243647405),(103,12602662744748058438030096460060),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(154591,9678200114076630586779431327968)]⟩ else 
  if s.den=1615191295173269888463225695390229422267657275624313195345 then some ⟨25161727,287106441,287106441,2370426561910106805742993466537,[(47,12668317221177454826866243198754),(103,12602662744748058438030096460060),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(154591,10748475665373519006651386157983),(7995391,2659988498224531496395127078736)]⟩ else 
  if s.den=1866433680940406516913784840383003450190224164541746480945 then some ⟨12867583,119575151,119575151,5691523097820523989359204027797,[(61,21279906488690295119593243647405),(103,12602662744748058438030096460060),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(154591,5691523097820523989359204027797),(9239071,5691523097820523989359204027797)]⟩ else 
  if s.den=25828170274222115840309868648557868231238630877565030582172114445 then some ⟨29063107,382486257,382486257,1779318135976521966714085664165,[(47,4290268117714042625957850507308),(103,12602662744748058438030096460060),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(154591,1779318135976521966714085664165),(15990781,1779318135976521966714085664165)]⟩ else 
  if s.den=750646876293936694433320625688982720096389071728176383267940454531280615 then some ⟨29063107,1248097141,1248097141,545281862673441479285264395028,[(103,12602662744748058438030096460060),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(15990781,545281862673441479285264395028),(29063107,731774754099572908625503107895)]⟩ else none
private def state34 : State := ⟨499711,[47,4831,6143,16381,131071,210943,499711],0,275369284446110271987922716427383124542354567563071979520,137747612317356809992801531101338655436109135491330222385⟩
private def pick34 (s : State) : Option Offer :=
  if s.den=137747612317356809992801531101338655436109135491330222385 then some ⟨63963007,350363117,350363117,1942455415025540279477389210645,[(47,3622118841766883247848544790047),(4831,2866565753950817219655893258081),(6143,6761903905861361535359100591003),(16381,1942455415025540279477389210645),(131071,10141282475904666512092000695347),(210943,1942455415025540279477389210645),(499711,3622118841766883247848544790047)]⟩ else 
  if s.den=8006799122397561495516287542501291577024642350068135882511939535 then some ⟨58126591,2244387805,2147483646,303229563235787108960320346628,[(6143,6761903905861361535359100591003),(16381,303229563235787108960320346628),(131071,10141282475904666512092000695347),(210943,303229563235787108960320346628),(499711,10639974203868356764326386018562),(58126591,303229563235787108960320346628)]⟩ else 
  if s.den=8810751490888379859067234283445642127030436686195903453723311695 then some ⟨63963007,2479438261,2147483646,274483436247125383424398650459,[(47,1726478664660836231605362881098),(4831,2866565753950817219655893258081),(6143,6761903905861361535359100591003),(16381,1726478664660836231605362881098),(131071,10141282475904666512092000695347),(210943,274483436247125383424398650459),(63963007,5319987101934178382163193009281)]⟩ else none
private def state35 : State := ⟨16777183,[47,4831,6143,16381,131071,210943,7995391,16777183],0,38754707544270009468926192810989961401111399089799138267847902825021440,19386214246469436385133492538041335525545006569012960978829185608642385⟩
private def pick35 (s : State) : Option Offer :=
  if s.den=2538062836736596461194771541070883876383339420675750946394548439144021316695812662028435 then some ⟨511705021,39898925629,2147483646,17057219539445883231572997574,[(47,209750527919053071624583274124),(4831,17057219539445883231572997574),(6143,77042276236380127359169617309),(16381,93583869092752124747544986643),(131071,221793394911997996348678673901),(210943,17057219539445883231572997574),(16777183,102925865076913083116220035263),(511705021,664997124556132874098781769684)]⟩ else none
private def state36 : State := ⟨7995391,[47,4831,6143,16381,131071,210943,524287,7995391],0,2309964982458916196480064402404477497600991864296126111977308160,1155510686535959963310496913459269981470966047697814405364070095⟩
private def pick36 (s : State) : Option Offer :=
  if s.den=1155510686535959963310496913459269981470966047697814405364070095 then some ⟨67108351,559575877,559575877,1216215283422371202264584423577,[(47,1726478664660836231605362881098),(4831,2866565753950817219655893258081),(6143,6761903905861361535359100591003),(16381,1726478664660836231605362881098),(131071,1216215283422371202264584423577),(210943,1216215283422371202264584423577),(524287,1216215283422371202264584423577),(7995391,2659988498224531496395127078736)]⟩ else 
  if s.den=1951151444293166972313876606925156320216663667291012008276291940764297872196815 then some ⟨197096191,4751006249,2147483646,143246440474609640305431897752,[(47,143246440474609640305431897752),(4831,143246440474609640305431897752),(16381,143246440474609640305431897752),(210943,143246440474609640305431897752),(524287,143246440474609640305431897752),(7995391,2659988498224531496395127078736),(25161727,143246440474609640305431897752),(67108351,1267660295320767004035539524237)]⟩ else none
private def state37 : State := ⟨9430111,[47,6143,16381,131071,210943,524287,9430111],0,2724472858949957066698044708988288767312107347757467101309173760,1362859431855216079560576006736669901977170735867912438551432495⟩
private def state38 : State := ⟨16777183,[47,61,4831,6143,16381,131071,210943,16777183],0,4847130390138470942878872331836883219873572063733602838716088320,2424673695941753991159843532110103874287699822186677421883330735⟩
private def pick38 (s : State) : Option Offer :=
  if s.den=2424673695941753991159843532110103874287699822186677421883330735 then some ⟨33548287,584154837,584154837,1165041681991374021485247437682,[(47,9221279529412644668621029111324),(61,5267167152445686382051633155097),(4831,6424203696151185222864073854746),(6143,6761903905861361535359100591003),(16381,1726478664660836231605362881098),(131071,10141282475904666512092000695347),(210943,1165041681991374021485247437682),(16777183,1165041681991374021485247437682)]⟩ else 
  if s.den=77544864259898833365795943631695938432491649139151310475349008084561745 then some ⟨33548287,756988053,756988053,899042899217164959572683262498,[(47,5284116606861204234813543477763),(4831,6424203696151185222864073854746),(6143,6761903905861361535359100591003),(16381,1726478664660836231605362881098),(131071,10141282475904666512092000695347),(210943,899042899217164959572683262498),(16777183,899042899217164959572683262498),(31981567,899042899217164959572683262498)]⟩ else none
private def state39 : State := ⟨524287,[47,61,4831,6143,16381,131071,210943,524287],0,288912036140181268970935309038565901159191677443223060480,144522098611057290795471655289812590962839221708833802545⟩
private def pick39 (s : State) : Option Offer :=
  if s.den=144522098611057290795471655289812590962839221708833802545 then some ⟨31981567,407011297,407011297,1672102811047716267508784196876,[(47,9050230238835909508988710773654),(61,5438216443022421541683951492767),(4831,6424203696151185222864073854746),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(210943,1672102811047716267508784196876),(524287,1672102811047716267508784196876)]⟩ else 
  if s.den=4622043179710135686413860040252045795321637079308922747957688015 then some ⟨31981567,484007377,484007377,1406104051678280364158063679397,[(47,5284116606861204234813543477763),(4831,6424203696151185222864073854746),(6143,6761903905861361535359100591003),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(210943,1406104051678280364158063679397),(524287,1406104051678280364158063679397),(31981567,1406104051678280364158063679397)]⟩ else none
private def state40 : State := ⟨210943,[47,61,4831,6143,16381,131071,210943],0,551055977135050332967634790494090845411666254888960,275654552966328157660730964700274069284264575907535⟩
private def pick40 (s : State) : Option Offer :=
  if s.den=890305161079151967288973939605205166066635879771681648446853295 then some ⟨4194271,381044161,381044161,1786052125968351807198402955881,[(61,85119641923893259356547862563745),(4831,26877995338644131881164217998713),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(210943,1786052125968351807198402955881),(770047,1786052125968351807198402955881),(4194271,20282570392060316055143472046468)]⟩ else none
private def state41 : State := ⟨524287,[61,4831,6143,16381,131071,309823,524287],0,424339553080891238801061235150393667327562776244733870080,212267153486835794532766741047845182679111116213839829745⟩
private def pick41 (s : State) : Option Offer :=
  if s.den=933550797814846825177721347363645893843772567406652572765141593942835 then some ⟨7995391,139152117,139152117,4890796838124115114445216919435,[(61,44279220531296960833706906557360),(4831,27890110880730780828558879829390),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(309823,4890796838124115114445216919435),(1048573,4890796838124115114445216919435),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=7464103646891645972404526661219168106825454591490043320413258213936197473485 then some ⟨7995391,183510845,183510845,3708580459328585876909613788022,[(4831,3708580459328585876909613788022),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(309823,3708580459328585876909613788022),(1048573,3708580459328585876909613788022),(4194271,20282570392060316055143472046468),(7995391,42559820961946629678273931281873)]⟩ else none
private def state42 : State := ⟨63963007,[103,4831,131071,770047,1048573,1572607,33548287,63963007],0,1864896961165853338054960322553891222214765371675270120634003883715872851313838021735874560,932874842419178721054132806392793640138172777824621066564362614926563866714652735905265645⟩
private def state43 : State := ⟨1572607,[103,4831,16381,131071,499711,770047,1048573,1572607],0,869071682865179138165269072977229720053614311192691029113111794294603120640,434734552593332206475032710630881595982303368019962492202168518654671063405⟩
private def state44 : State := ⟨131071,[47,61,103,4831,6143,16381,131071],0,2612333022674502867906339078115949471953059840,1306772696730055785974082878788459770100285745⟩
private def pick44 (s : State) : Option Offer :=
  if s.den=685123936850510757860993990271365207486568512388815 then some ⟨1048573,8101845,8101845,84001203903786967897651610819948,[(47,189417700776452152876352996706577),(61,223820969271965901547415310305401),(103,162924199504695576374985178728428),(4831,143779535650951001611185490653124),(6143,432762391750938840960004740452178),(16381,110494705175543544399019428798097),(131071,162260592151167408613834878265715),(524287,84001203903786967897651610819948)]⟩ else 
  if s.den=718402461835150616902576051360816229709813604741076910995 then some ⟨1181203,20082965,20082965,33887662197383550034905165390845,[(47,111966275568611138206750257822240),(61,168856242769943841603341101210207),(103,33887662197383550034905165390845),(4831,119821266552064453077926131839837),(6143,432762391750938840960004740452178),(16381,109023134782475950591288599773954),(131071,162260592151167408613834878265715),(1048573,33887662197383550034905165390845)]⟩ else none
private def state45 : State := ⟨2473453,[47,61,6143,16381,210943,524287,2473453],0,1042367245575976630332677079929707925696890340558271058933265580687360,521422007942818782940738629580010226769457070301287310406185756064795⟩
private def state46 : State := ⟨524287,[47,61,6143,16381,154591,210943,524287],0,340755382469046804296530390128249967895521238703176417280,170455827348398636169425415712914513885880767852464132945⟩
private def pick46 (s : State) : Option Offer :=
  if s.den=178735378250192403124082916430337910568859654389361873274537485 then some ⟨9239071,89188217,89188217,7630657465008824281426650953944,[(47,11708396443275486916758814678369),(61,21279906488690295119593243647405),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(154591,11708396443275486916758814678369),(210943,7630657465008824281426650953944),(1048573,7630657465008824281426650953944)]⟩ else 
  if s.den=210807323989103000113904986098385628014543664383874409744671015 then some ⟨7995391,131211661,131211661,5186770205141118722113800654224,[(47,26929106036047553070867181939092),(61,21279906488690295119593243647405),(6143,46732499930989922229866464939171),(16381,20286125313283573620623992977273),(210943,5186770205141118722113800654224),(524287,40564901414425672137713545389419),(1236727,5186770205141118722113800654224)]⟩ else 
  if s.den=1685486980956558225183714900706157564756830283321850000802854931291865 then some ⟨9239071,509843113,509843113,1334851283637672530307865931424,[(47,1726478664660836231605362881098),(6143,27047617235871534684335614133289),(16381,20286125313283573620623992977273),(210943,1334851283637672530307865931424),(524287,40564901414425672137713545389419),(1236727,1334851283637672530307865931424),(7995391,42559820961946629678273931281873)]⟩ else none
private def state47 : State := ⟨210943,[47,61,6143,16381,154591,210943],0,649939312875836952775059490448474822798769452482560,325119309363761901724485664746435661929211992386735⟩
private def state48 : State := ⟨309823,[61,6143,16381,154591,309823],0,954598365786385524388368626596197395985692633333760,477519708096541737237003939968308671469990694724335⟩
private def state49 : State := ⟨154591,[47,61,103,6143,16381,154591],0,3081098836069463709681524435150915990968074240,1541266168414035553322393560091757782572600145⟩
private def pick49 (s : State) : Option Offer :=
  if s.den=808065815639289458144737752439827412551640812221615 then some ⟨1048573,5903669,5903669,115278267437059382381828861825339,[(47,192054289851037876932917828580135),(61,192054289851037876932917828580135),(103,192054289851037876932917828580135),(6143,432762391750938840960004740452178),(16381,115278267437059382381828861825339),(154591,550295484886609424340354464015099),(524287,115278267437059382381828861825339)]⟩ else 
  if s.den=403799376798924974418965047009458596153592981916075453265 then some ⟨1048573,52724593,52724593,12907918205113066058693885315787,[(47,115232119252971509257480411824651),(103,12907918205113066058693885315787),(6143,432762391750938840960004740452178),(16381,105757291098115579540558445771544),(154591,550295484886609424340354464015099),(499711,12907918205113066058693885315787),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=847315996502336664995202099289087149461511661393655505395 then some ⟨1181203,6998129,6998129,97249526815221172248575185576536,[(47,110494705175543544399019428798097),(61,97249526815221172248575185576536),(103,97249526815221172248575185576536),(6143,432762391750938840960004740452178),(16381,110494705175543544399019428798097),(154591,550295484886609424340354464015099),(1048573,97249526815221172248575185576536)]⟩ else none
private def state50 : State := ⟨16381,[47,61,103,4831,6143,16381],0,19930519276996634429217064499785991454720,9969960530781452693380556177861310054095⟩
private def pick50 (s : State) : Option Offer :=
  if s.den=1102624521145465364538850358125081756932038526514895 then some ⟨524287,9200165,9200165,73973100900024828568482110360362,[(47,883797505398218972537678547597854),(61,149912025172938362734666492626714),(4831,138765484149069931946600740423331),(6143,432762391750938840960004740452178),(16381,110494705175543544399019428798097),(210943,73973100900024828568482110360362),(524287,649039583206376793321535588270083)]⟩ else none
private def state51 : State := ⟨262111,[47,4831,24571,50263,131071,262111],0,51623337229994366480157752899579300966298953507688939520,25823560826929268651895212746133375665086478101688155935⟩
private def state52 : State := ⟨131071,[47,4831,8191,24571,50263,131071],0,196951445298171646014519567587822384958715943976960,98521469251306769467497406618315811488592535611585⟩
private def pick52 (s : State) : Option Offer :=
  if s.den=51653525549359872243805812823696941857919714718191064895 then some ⟨786271,13360781,13360781,50937496381527167231223175865508,[(47,50937496381527167231223175865508),(4831,50937496381527167231223175865508),(8191,649117583396643152748686355676436),(24571,50937496381527167231223175865508),(50263,50937496381527167231223175865508),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state53 : State := ⟨154591,[47,8191,24571,50263,154591],0,232293074276237114720738288822453599056532403650560,116200627545595629839933254392902011992225653826785⟩
private def pick53 (s : State) : Option Offer :=
  if s.den=60922478413997695981889086145891417161368011367883627295 then some ⟨786271,9771497,9771497,69647949934577775230013294264281,[(47,69647949934577775230013294264281),(8191,649117583396643152748686355676436),(24571,69647949934577775230013294264281),(50263,69647949934577775230013294264281),(154591,550295484886609424340354464015099),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=89479944639603277971351082745491015628577388052354308895 then some ⟨770047,7822993,7822993,86995442005620729422453684269376,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(50263,86995442005620729422453684269376),(154591,550295484886609424340354464015099),(770047,86995442005620729422453684269376)]⟩ else none
private def state54 : State := ⟨366973,[24571,131071,154591,210943,262111,366973],0,2255205827840834392631669498415706364647826468163726202047794234712391680,1128123010884413826292796477494962570317964137282636105740125474877895435⟩
private def state55 : State := ⟨262111,[24571,131071,154591,183487,210943,262111],0,6145410377413207455110360675185997821774366762124091085602234040320,3074130824023603443012964107699919531731119557249814307156454221095⟩
private def pick55 (s : State) : Option Offer :=
  if s.den=1611726827334862978326937913133667711532713479311833393656135914215234265 then some ⟨786271,14969861,14969861,45462328196759938313839334571212,[(24571,45462328196759938313839334571212),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(183487,45462328196759938313839334571212),(210943,45462328196759938313839334571212),(262111,45462328196759938313839334571212),(524287,649039583206376793321535588270083)]⟩ else none
private def state56 : State := ⟨183487,[103,8191,24571,131071,154591,183487],0,111146760239389724406353446419357047951089500188772925440,55599640057475458421268554553807134917600964175105107015⟩
private def pick56 (s : State) : Option Offer :=
  if s.den=55599640057475458421268554553807134917600964175105107015 then some ⟨366973,4190489,524286,162406996854514336376196003584197,[(103,162406996854514336376196003584197),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162406996854514336376196003584197),(154591,550295484886609424340354464015099),(183487,162406996854514336376196003584197)]⟩ else 
  if s.den=4303989572678803355421163085467464434220479633753013439879003456085 then some ⟨524287,8197593,8197593,83020068676485515556426040529646,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,83020068676485515556426040529646),(366973,83020068676485515556426040529646)]⟩ else 
  if s.den=6149023991113928748991602462825549906462199142011717912091197676615 then some ⟨786271,4174007,4174007,163048297197842966465257297092108,[(8191,649117583396643152748686355676436),(24571,163048297197842966465257297092108),(131071,163048297197842966465257297092108),(154591,550295484886609424340354464015099),(183487,163048297197842966465257297092108),(210943,163048297197842966465257297092108),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10697324780111460322474295570796283952651439515610691785713880455765 then some ⟨524287,6766665,6766665,100576093813108366813895650939353,[(103,100576093813108366813895650939353),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(366973,100576093813108366813895650939353),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4005352389756044075231345528227267183112929051157557318592289031092874955 then some ⟨524287,9420805,9420805,72240613603813785226076669123662,[(103,72240613603813785226076669123662),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(183487,72240613603813785226076669123662),(524221,72240613603813785226076669123662),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4834799242517139871398376260048307950503939781588695454457858088389752665 then some ⟨786271,9791933,9791933,69502592985662476134870327938676,[(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(183487,69502592985662476134870327938676),(210943,69502592985662476134870327938676),(524287,649039583206376793321535588270083),(786271,69502592985662476134870327938676)]⟩ else 
  if s.den=1469856182525944762419872562530144919988500912690442281875768082607245600861215 then some ⟨786271,14641033,14641033,46483382275135704354108703591034,[(103,46483382275135704354108703591034),(24571,46483382275135704354108703591034),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(366973,46483382275135704354108703591034),(524221,46483382275135704354108703591034),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2365847685607569960137609958271597535858755327031822968279164720918483597028565 then some ⟨1048573,7278537,7278537,93502957234658136233524568860959,[(24571,93502957234658136233524568860959),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,93502957234658136233524568860959),(366973,93502957234658136233524568860959),(524287,93502957234658136233524568860959),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1860197425610349640127358719500167266117199409740638477091827124281297016319246831115 then some ⟨1048573,58787833,58787833,11576625623228482106607828440684,[(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,11576625623228482106607828440684),(366973,14488565124746217203377011507352),(524287,40564901414425672137713545389419),(786271,11576625623228482106607828440684),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=2480764005240586455811374086774723842968022649531739705317388588907657100787033487745 then some ⟨1048573,18034369,18034369,37737097086228906979043692344520,[(24571,37737097086228906979043692344520),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,37737097086228906979043692344520),(366973,37737097086228906979043692344520),(1048447,324558791698321576374343177838218),(1048573,37737097086228906979043692344520)]⟩ else none
private def state57 : State := ⟨262111,[47,61,24571,131071,154591,210943,262111],0,33492165032117672300697378984925432844514991509657803701616640,16753943462063271201845166729522633929003796221257169756748185⟩
private def pick57 (s : State) : Option Offer :=
  if s.den=8783874755894766268601796929121233174735613309454257760256235669095 then some ⟨524287,23392765,23392765,29092958179243750233319969437711,[(47,883797505398218972537678547597854),(61,85119641923893259356547862563745),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,29092958179243750233319969437711),(262111,29092958179243750233319969437711),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4389398838142929546849272545248100550980308062480696599635403782439131545 then some ⟨770047,9687053,9687053,70255085198963702059516884532741,[(47,70255085198963702059516884532741),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,70255085198963702059516884532741),(262111,70255085198963702059516884532741),(499711,70255085198963702059516884532741),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4604691608409910268092702587980861976093077944695420457339284118688649995 then some ⟨770047,9578533,9578533,71051040262833246690985896782267,[(47,71051040262833246690985896782267),(61,85119641923893259356547862563745),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,71051040262833246690985896782267),(524221,71051040262833246690985896782267),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3380043407115448468762641775650664084980733282589072974459443776455905928832615 then some ⟨770047,34483561,34483561,19735918046337410655667180511420,[(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,19735918046337410655667180511420),(262111,19735918046337410655667180511420),(499711,19735918046337410655667180511420),(524287,649039583206376793321535588270083),(770047,19735918046337410655667180511420)]⟩ else 
  if s.den=1771889734921467511743220834273366777292684982132126423744104075937491461918562267915 then some ⟨786271,15834505,15834505,42979855312299116829149330204105,[(24571,42979855312299116829149330204105),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,42979855312299116829149330204105),(499711,42979855312299116829149330204105),(524221,42979855312299116829149330204105),(524287,649039583206376793321535588270083),(770047,42979855312299116829149330204105)]⟩ else none
private def state58 : State := ⟨262111,[47,61,103,24571,131071,154591,262111],0,158772778709599098816261088179447781612726560175486402560,79424031430591539903410716304985867883759101848637640295⟩
private def pick58 (s : State) : Option Offer :=
  if s.den=79424031430591539903410716304985867883759101848637640295 then some ⟨524221,4258481,524286,159813965083295411421760297830033,[(47,883797505398218972537678547597854),(61,192054289851037876932917828580135),(103,192054289851037876932917828580135),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(262111,159813965083295411421760297830033)]⟩ else 
  if s.den=20808459338034111332678839995866658533254519289479606337424819891815 then some ⟨524287,3077161,3077161,221166436803884140909997629263967,[(47,883797505398218972537678547597854),(103,221166436803884140909997629263967),(24571,865561109850149346823291254738877),(131071,221166436803884140909997629263967),(154591,550295484886609424340354464015099),(262111,221166436803884140909997629263967),(499711,221166436803884140909997629263967),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=21829079933488716231838470999183959534533395015219374225924937630965 then some ⟨524287,3055171,3055171,222758311676131033885418922496822,[(47,883797505398218972537678547597854),(61,222758311676131033885418922496822),(103,222758311676131033885418922496822),(24571,865561109850149346823291254738877),(131071,222758311676131033885418922496822),(154591,550295484886609424340354464015099),(524221,222758311676131033885418922496822),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=10908231362643579876928234181473215602961217356450288713811176508507151115 then some ⟨524287,7212773,7212773,94355490439235634745020980816052,[(47,883797505398218972537678547597854),(103,94355490439235634745020980816052),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(499711,94355490439235634745020980816052),(524221,94355490439235634745020980816052),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3379620965468321848209536298806576077756253245027497800179120139395211079902645 then some ⟨524287,9155853,9155853,74331111895513932664356801585122,[(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(309823,74331111895513932664356801585122),(499711,74331111895513932664356801585122),(524221,74331111895513932664356801585122),(524287,649039583206376793321535588270083)]⟩ else none
private def state59 : State := ⟨131071,[47,61,103,4831,8191,24571,131071],0,3918340070391764404236025139022409377660272640,1960119158253720817848067298376853977848368295⟩
private def pick59 (s : State) : Option Offer :=
  if s.den=1960119158253720817848067298376853977848368295 then some ⟨262111,1323967,524286,514034514335989436992575505932955,[(47,1283197195904033616218996923133669),(61,1361919380924690174154508044392821),(103,913434204841804080673893881468770),(4831,514034514335989436992575505932955),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,514034514335989436992575505932955)]⟩ else 
  if s.den=303016780793600954951950571723376233289557103092345 then some ⟨499711,1737239,524286,391750780313979208921023080223007,[(47,883797505398218972537678547597854),(61,391750780313979208921023080223007),(103,391750780313979208921023080223007),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,391750780313979208921023080223007),(154591,550295484886609424340354464015099)]⟩ else 
  if s.den=359656383990500471704488324377273805833463553344665 then some ⟨262111,1471861,524286,462383835050916443146974622510915,[(103,462383835050916443146974622510915),(4831,462383835050916443146974622510915),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,462383835050916443146974622510915),(183487,1854541310622818435539357811668292)]⟩ else 
  if s.den=413473415599514630479324860121508708649268353252185 then some ⟨262111,1603525,524286,424417912936734336494129629948730,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(4831,424417912936734336494129629948730),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,424417912936734336494129629948730),(210943,424417912936734336494129629948730)]⟩ else 
  if s.den=513768792689041017286974767644855572987813662170745 then some ⟨309823,3080089,524286,220956191149631366797111776595916,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(103,220956191149631366797111776595916),(4831,220956191149631366797111776595916),(24571,865561109850149346823291254738877),(131071,220956191149631366797111776595916),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=93881568075815828666078181983051594726470450351379604935 then some ⟨499711,1829099,524286,372076488939022396779370178904224,[(61,372076488939022396779370178904224),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,372076488939022396779370178904224),(154591,550295484886609424340354464015099),(309823,372076488939022396779370178904224)]⟩ else 
  if s.den=108375930436204379309566318411308769132768377339283462535 then some ⟨499711,11590801,524286,58715936356933134036789106711740,[(47,883797505398218972537678547597854),(61,157540607444484210000512994451025),(4831,131136901877524084680754238599020),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,58715936356933134036789106711740),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=151420818547151126799994172146460060913357869543378812295 then some ⟨499711,3845861,524286,176960304556476931154492898953846,[(47,883797505398218972537678547597854),(103,176960304556476931154492898953846),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,176960304556476931154492898953846),(154591,550295484886609424340354464015099),(499711,176960304556476931154492898953846)]⟩ else 
  if s.den=159177388657296755098902383436032088189803392254726728135 then some ⟨309823,3176433,524286,214254395997610189456774065394591,[(61,1361919380924690174154508044392821),(4831,214254395997610189456774065394591),(24571,865561109850149346823291254738877),(131071,214254395997610189456774065394591),(262111,1298242596318104854692207880018955),(309823,214254395997610189456774065394591)]⟩ else 
  if s.den=27841139346267268828205801666768857399334240892115410598799435 then some ⟨366973,4483125,524286,151805879568800095229722395619917,[(4831,151805879568800095229722395619917),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,151805879568800095229722395619917),(366973,151805879568800095229722395619917)]⟩ else 
  if s.den=31941161726791700140571170655090724629246449075088956801944185 then some ⟨524287,2574943,2574943,264302834603281286974798748890184,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,264302834603281286974798748890184),(154591,550295484886609424340354464015099),(210943,264302834603281286974798748890184),(499711,264302834603281286974798748890184)]⟩ else 
  if s.den=33512041676597953800495961364159585727938214380374184068033145 then some ⟨524287,5683957,5683957,119734321326124903289512783939699,[(47,883797505398218972537678547597854),(61,119734321326124903289512783939699),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,119734321326124903289512783939699),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=46913652264734003558554594396932695452359275215538253761673785 then some ⟨499711,4130677,524286,164758642189131933319102223403945,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,164758642189131933319102223403945),(154591,550295484886609424340354464015099),(309823,164758642189131933319102223403945),(499711,164758642189131933319102223403945)]⟩ else 
  if s.den=54156644574206126589162694539633516332104818608590678346827385 then some ⟨524221,4328393,524286,157232657441659508950954595588603,[(47,883797505398218972537678547597854),(4831,157232657441659508950954595588603),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(210943,157232657441659508950954595588603),(262111,157232657441659508950954595588603),(499711,157232657441659508950954595588603)]⟩ else 
  if s.den=16746335858254440091599637349245550743693733046231163894820910921095 then some ⟨524287,19878121,19878121,34236874493412980378112660389961,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(131071,162260592151167408613834878265715),(154591,550295484886609424340354464015099),(210943,34236874493412980378112660389961),(499711,34236874493412980378112660389961),(524287,649039583206376793321535588270083)]⟩ else none
private def state60 : State := ⟨183487,[103,8191,24571,154591,183487],0,847982484736554904223277636866432555779186250219520,424194826143658463132718561343143295752691016129465⟩
private def pick60 (s : State) : Option Offer :=
  if s.den=32837085035429678231043961558754144198338912755323553187806635 then some ⟨366973,3627765,524286,187598902862196676721548726244268,[(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(210943,187598902862196676721548726244268),(366973,187598902862196676721548726244268)]⟩ else 
  if s.den=40802307712137915886363443243561566347168717431773568450288395 then some ⟨366973,10267741,524286,66281836856020903422354460914386,[(103,66281836856020903422354460914386),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(262111,1298242596318104854692207880018955),(366973,66281836856020903422354460914386)]⟩ else none
private def state61 : State := ⟨24571,[47,61,103,4831,8191,24571],0,29894562304624667390716744529895091077120,14954636481401078940788330739651440653145⟩
private def pick61 (s : State) : Option Offer :=
  if s.den=3154575883296187795006712851214293845696365735 then some ⟨210943,1063839,524286,639725309790181528339108845289125,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(4831,639725309790181528339108845289125),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(210943,639725309790181528339108845289125)]⟩ else 
  if s.den=394088131999907471857282029004867147255454789527745 then some ⟨524287,2458087,2458087,276867634807831019376754856465022,[(47,883797505398218972537678547597854),(4831,276867634807831019376754856465022),(8191,649117583396643152748686355676436),(24571,865561109850149346823291254738877),(50263,276867634807831019376754856465022),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=578823665098367609942396720930757134865289059617945 then some ⟨210943,6820969,524286,99775374120872991348699754369730,[(4831,99775374120872991348699754369730),(8191,2596485192636209709384415760037910),(24571,865561109850149346823291254738877),(183487,1854541310622818435539357811668292),(210943,99775374120872991348699754369730)]⟩ else 
  if s.den=605961894168744725403870545772793889447391885685145 then some ⟨309823,1304169,524286,521837839913291089518880769948938,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(103,521837839913291089518880769948938),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=127823419841637518610868664536950461421701186542081541735 then some ⟨499711,3232945,524286,210509221110126193587193476803205,[(47,883797505398218972537678547597854),(61,210509221110126193587193476803205),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(210943,210509221110126193587193476803205),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=187740931937042997058803384102964321210259296198628679335 then some ⟨309823,1313991,524286,517937134913311374984112687882594,[(61,1361919380924690174154508044392821),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(262111,1298242596318104854692207880018955),(309823,517937134913311374984112687882594)]⟩ else 
  if s.den=63874768952484526062555791224424052027499721628130109301938585 then some ⟨524221,1798249,524286,378459675963605110819886019602145,[(47,883797505398218972537678547597854),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(210943,378459675963605110819886019602145),(262111,378459675963605110819886019602145),(499711,378459675963605110819886019602145)]⟩ else 
  if s.den=33484495255040390737039059431458800977907931571619994028371546967285 then some ⟨524221,4028317,524286,168945178306939827954639422583560,[(47,883797505398218972537678547597854),(24571,865561109850149346823291254738877),(154591,550295484886609424340354464015099),(210943,168945178306939827954639422583560),(499711,168945178306939827954639422583560),(524221,168945178306939827954639422583560)]⟩ else none
private def state62 : State := ⟨13183,[47,61,6143,9661,13183],0,18918032899292261162284456216506704855040,9463514174687636189783486146704303451535⟩
private def pick62 (s : State) : Option Offer :=
  if s.den=650321540169067246096092256819727046123238241463695 then some ⟨524287,24817981,24817981,27422244131860562183795257755397,[(47,883797505398218972537678547597854),(61,317556333899866942035923753221870),(6143,432762391750938840960004740452178),(9661,259858936107834244863171148413522),(13183,132594821737314931462702038113640),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state63 : State := ⟨24571,[47,61,103,9661,24571],0,35258942991611759805798972857403121336320,17638474306777661292510812266606344542795⟩
private def state64 : State := ⟨6143,[47,61,103,4831,6143],0,148512069126495740826686985338880,74304668807251686608113085221445⟩
private def pick64 (s : State) : Option Offer :=
  if s.den=608629542200198565007054281048855995 then some ⟨50263,847509,131070,803017707000016432777409106998907,[(47,1742934419946483407625393850772228),(61,1966148201299153463453321772564356),(103,3226312132443405897956543575312344),(4831,4402385237349614638247941101387777),(6143,803017707000016432777409106998907),(8191,2596485192636209709384415760037910)]⟩ else 
  if s.den=2491411885207030843767571112108075641291863995 then some ⟨154591,2007285,524286,339047386814466768259987602589337,[(47,1370690759664794950585290874805478),(103,3226312132443405897956543575312344),(4831,339047386814466768259987602589337),(6143,432762391750938840960004740452178),(8191,2596485192636209709384415760037910),(31231,339047386814466768259987602589337),(131071,339047386814466768259987602589337)]⟩ else 
  if s.den=385149854746040105168872585791899521462950546851045 then some ⟨210943,1224453,524286,555811234765137516039202170163769,[(47,1262308835689459576695683591018262),(103,934322565056378120197207213584177),(6143,555811234765137516039202170163769),(8191,2596485192636209709384415760037910),(31231,555811234765137516039202170163769),(131071,555811234765137516039202170163769),(154591,555811234765137516039202170163769)]⟩ else 
  if s.den=81244665809693937904637489864700660755959177204399985435 then some ⟨210943,2919657,524286,233097495302316993717669306656069,[(47,883797505398218972537678547597854),(6143,432762391750938840960004740452178),(8191,2596485192636209709384415760037910),(31231,233097495302316993717669306656069),(131071,233097495302316993717669306656069),(154591,550295484886609424340354464015099),(210943,233097495302316993717669306656069)]⟩ else none
private def state65 : State := ⟨524287,[61,8191,9661,13183,18047,524287],0,238678727033392449511339146290930566106543586017280,119394124472893962979622476259644542400090413962255⟩
private def pick65 (s : State) : Option Offer :=
  if s.den=125178411621232256804096246366995541545747594247484367985 then some ⟨2096893,96153453,96153453,7077902172081921248597793101238,[(61,91914759657690895903790977995190),(9661,7077902172081921248597793101238),(13183,13873019905879557795840908532683),(18047,36826844894990268298319460314478),(524287,40564901414425672137713545389419),(1048447,7077902172081921248597793101238)]⟩ else none
private def state66 : State := ⟨131071,[47,8191,9661,13183,31231,131071],1,103258172688205244114834666125863578244674884730880,51653689879474670785111574964848685292491349905295⟩
private def pick66 (s : State) : Option Offer :=
  if s.den=51653689879474670785111574964848685292491349905295 then some ⟨316391,3732989,524286,1249513572638177838253290286916632,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(9661,183449529584151502479028420479575),(13183,182310940064885518528650691138800),(31231,566439502159369796100444576769193),(131071,182310940064885518528650691138800)]⟩ else 
  if s.den=13539000307998985434156380025611453750700200215026777745 then some ⟨524221,4653445,524286,865385010543693560681496401286239,[(47,883797505398218972537678547597854),(9661,183449529584151502479028420479575),(13183,146249656725689661514587411017760),(31231,146249656725689661514587411017760),(131071,162260592151167408613834878265715),(262111,146249656725689661514587411017760)]⟩ else 
  if s.den=3910087727395516460320079074170046787377052090899691955831695 then some ⟨524287,6887121,6887121,98817014227262295366489018395864,[(8191,649117583396643152748686355676436),(9661,98817014227262295366489018395864),(13183,98817014227262295366489018395864),(31231,98817014227262295366489018395864),(131071,162260592151167408613834878265715),(144383,1178405855699057931062887148483259),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3721089380877288825951260289260783973606741607598429972636049072115 then some ⟨524287,3431263,3431263,865385010543693560681496401286239,[(47,883797505398218972537678547597854),(9661,198342340369093516564235739103513),(13183,198342340369093516564235739103513),(31231,198342340369093516564235739103513),(131071,198342340369093516564235739103513),(524221,198342340369093516564235739103513),(524287,649039583206376793321535588270083)]⟩ else none
private def state67 : State := ⟨31231,[47,8191,9661,13183,31231],1,787797338014261200827290848738583208043479040,394089385748751980110867964422707427977900145⟩
private def pick67 (s : State) : Option Offer :=
  if s.den=394089385748751980110867964422707427977900145 then some ⟨144383,2377705,524286,1531179397333678188094276807721552,[(47,883797505398218972537678547597854),(8191,2596485192636209709384415760037910),(9661,286227574001769322488176293889922),(13183,619851715665711574308925616070403),(31231,618397819127811698080207378144754)]⟩ else 
  if s.den=56899807782562057144347449307243766573733156635535 then some ⟨144383,8403817,524286,80982812196157642048458363010944,[(8191,2596485192636209709384415760037910),(9661,80982812196157642048458363010944),(13183,80982812196157642048458363010944),(31231,80982812196157642048458363010944),(144383,1178405855699057931062887148483259)]⟩ else 
  if s.den=3139568926568152890308187855548144131285601670211120340563115 then some ⟨524287,8224317,8224317,82750304230962513595566563747913,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(13183,137299101163144019195987820955507),(31231,82750304230962513595566563747913),(115931,91725481818500951526211209049720),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state68 : State := ⟨131071,[61,103,9661,16381,18047,131071],0,74143562391175574709776204007471642406655738511360,37089129216026268486063968475676121872591505279405⟩
private def pick68 (s : State) : Option Offer :=
  if s.den=1184416206943861967387718385543369118352926499522603741336386452355 then some ⟨4194271,121191853,121191853,5615598053788953345954279739114,[(61,85119641923893259356547862563745),(9661,5615598053788953345954279739114),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(210943,5615598053788953345954279739114),(288751,5615598053788953345954279739114),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=4967762548714638877817252980651372335403247382079170716778706941905458205 then some ⟨7995391,202429693,202429693,3361980763572451433430515625312,[(61,21279906488690295119593243647405),(9661,3361980763572451433430515625312),(16381,20286125313283573620623992977273),(210943,3361980763572451433430515625312),(288751,3361980763572451433430515625312),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else none
private def state69 : State := ⟨16381,[47,61,103,9661,16381],1,31342558146865475562352746939604858306560,15679600958469740268720422144606562987565⟩
private def pick69 (s : State) : Option Offer :=
  if s.den=15679600958469740268720422144606562987565 then some ⟨79103,867901,131070,3530109057555282199808502342852029,[(47,2739751333047310977691202277761300),(61,1885806051277070988418003610662169),(103,3226312132443405897956543575312344),(9661,2340370834119667570973428260646086),(16381,824928287907261838988942573178984)]⟩ else 
  if s.den=64184107859794779802086983956549064232443359083565 then some ⟨144383,1055875,524286,1106273558422746845684638039043956,[(47,1250529991309136156215686842914227),(103,3226312132443405897956543575312344),(9661,644550475995621571612879568948537),(16381,755128431025658424946120048436224),(31231,742270292609719395975938775930218),(131071,644550475995621571612879568948537)]⟩ else none
private def state70 : State := ⟨9661,[47,61,103,8191,9661],1,1913231482533602463823266203125678080,957182159725886103944839884293178865⟩
private def pick70 (s : State) : Option Offer :=
  if s.den=1240411381591426402520633670484328859231521105 then some ⟨183487,2459565,524286,276701259711321687748341359087293,[(47,883797505398218972537678547597854),(61,1361919380924690174154508044392821),(8191,2596485192636209709384415760037910),(9661,288707635003850593449547450817696),(9887,276701259711321687748341359087293),(131071,276701259711321687748341359087293)]⟩ else 
  if s.den=1653923661729521013900021612015263209391032945 then some ⟨131071,701683,524286,2104234062013647422116600027279968,[(47,2609405684228106584108200951121333),(61,1972703150489873917473337828422147),(8191,2596485192636209709384415760037910),(9661,969903409148970299874372351708017),(13183,1075515556499694881201601211895978),(131071,969903409148970299874372351708017)]⟩ else 
  if s.den=56899935734480711441202443518161100192679706406835 then some ⟨131071,2518033,524286,270276336267982558976291897232299,[(8191,2596485192636209709384415760037910),(9661,270276336267982558976291897232299),(13183,270276336267982558976291897232299),(34403,1236387827038214333334694438443620),(131071,270276336267982558976291897232299)]⟩ else none
private def state71 : State := ⟨131071,[4831,11467,13183,16381,131071],1,64285379494066947616300819675559832918100876984320,32157597951196320310212187653553605154850091489115⟩
private def state72 : State := ⟨16381,[4831,11467,13183,16381],1,490458522751365261965185696987608588547522560,245344873779831696639319053440910690807654565⟩
private def state73 : State := ⟨16381,[47,61,4831,13183,16381],1,42767572615221944712694950905790773329920,21395733302505598381383016782149707055695⟩
private def state74 : State := ⟨8191,[47,61,103,4831,8191],1,198016092168660987768915980451840,99076923685528009931149972496965⟩
private def state75 : State := ⟨8191,[47,61,103,151,6143,8191],0,251782050969423242726038862561280,125984173504491526600508027540645⟩
private def pick75 (s : State) : Option Offer :=
  if s.den=125984173504491526600508027540645 then some ⟨16381,226589,131070,3003520620338484776078049750268268,[(47,11987682904281634026047157311060672),(61,21792018374699869578186013924544875),(103,6881567395082711316248916393079283),(151,11987682904281634026047157311060672),(6143,27699012366376757302675995720941654),(8191,3003520620338484776078049750268268)]⟩ else none
private def state76 : State := ⟨151,[47,61,103,151],1,5002459902950589710991360,2503793744004007658368165⟩
private def pick76 (s : State) : Option Offer :=
  if s.den=20508574557136826729693639515 then some ⟨13183,71885,71885,17596250705802290346098829945554001,[(47,20116524083174597990748627378148561),(61,21792018374699869578186013924544875),(103,9467409526909326381397359878466112),(151,11987682904281634026047157311060672),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=640268936899501460478238795448965 then some ⟨131071,676707,524286,2310512395283068418120003843391227,[(47,2403127350958685588104797135010073),(103,3226312132443405897956543575312344),(151,1216752546123060942186147336729368),(1951,2725245804769535118196540267587422),(131071,1005700744697301678461652110682373)]⟩ else none
private def state77 : State := ⟨262111,[191,607,11467,13183,131071,262111],0,163480700170342436322248442088840899606296269946880,81778005024930812909191201459399985177424342877505⟩
private def state78 : State := ⟨13183,[191,607,8191,11467,13183],0,4758495451732585792015488137805346897920,2380371004866052327589869374830995235105⟩
private def state79 : State := ⟨19423,[103,191,8191,11467,19423],0,7010695968936115475129614804970498949120,3507088373474424209874689590179960589505⟩
private def state80 : State := ⟨131071,[47,191,607,13183,16381,31231,131071],0,27826502156654031714425266738526110571284471480320,13919631960049448581802310647828751560433396425015⟩
private def state81 : State := ⟨1048447,[47,191,13183,31231,131071,155383,524287,1048447],0,2818081028721007271888348568807596753579653088058336101621657763840,1409687098766280729193313918150149884444256480669126289836619744315⟩
private def state82 : State := ⟨524287,[47,191,8191,13183,31231,131071,155383,524287],0,2687859606505050581324346623588005083303752869058204223406080,1344547791892466409072956399465256598039058226757410045368645⟩
private def state83 : State := ⟨131071,[47,191,8191,13183,19423,31231,131071],0,32993650219194720548223439209445194221501011722240,16504548657593580355554989299357660799603068113245⟩
private def pick83 (s : State) : Option Offer :=
  if s.den=2564526284062863296387200902302091408024723532640347835 then some ⟨770047,8007519,8007519,84990711085652987763968991502055,[(47,137299101163144019195987820955507),(191,84990711085652987763968991502055),(8191,649117583396643152748686355676436),(13183,137299101163144019195987820955507),(31231,84990711085652987763968991502055),(131071,162260592151167408613834878265715),(155383,84990711085652987763968991502055)]⟩ else 
  if s.den=8653120302043765463872858674792329907641493771888881315 then some ⟨524287,8865169,8865169,76768388041093963005865902259003,[(47,883797505398218972537678547597854),(191,76768388041093963005865902259003),(8191,649117583396643152748686355676436),(13183,137299101163144019195987820955507),(19423,76768388041093963005865902259003),(31231,76768388041093963005865902259003),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state84 : State := ⟨19423,[47,61,191,8191,13183,19423],0,8059732791633567005939033971811218882560,4031912970045638297617339571583013905245⟩
private def pick84 (s : State) : Option Offer :=
  if s.den=528466864896851857307002314986957215574367395 then some ⟨131071,1676389,524286,405970651108947223422934184645412,[(47,1615480372859582834730943063270809),(61,2093602248386054036347772560065776),(191,405970651108947223422934184645412),(8191,2596485192636209709384415760037910),(13183,405970651108947223422934184645412),(19423,4379945771336943319861690638964208),(131071,405970651108947223422934184645412)]⟩ else none
private def state85 : State := ⟨31231,[47,103,191,16381,19423,31231],0,312780858180388612666752952469859986476892160,156467159240047105770428894175434065559202665⟩
private def state86 : State := ⟨8191,[47,61,103,191,607,8191],0,31472756371177905340754857820160,15746374890270015103049612479805⟩
private def state87 : State := ⟨1951,[19,103,191,751,1951],0,9275533770165198870471235338240,4640365361749056031684109282765⟩
private def pick87 (s : State) : Option Offer :=
  if s.den=9492447843243352834472241124914753553205 then some ⟨131071,1022865,524286,665351472424881999996821882519723,[(19,745242872237636963735418736135242),(103,3226312132443405897956543575312344),(191,665351472424881999996821882519723),(751,745242872237636963735418736135242),(15607,1362704754379816922215579639790671),(131071,665351472424881999996821882519723)]⟩ else none
private def state88 : State := ⟨15607,[19,47,191,823,8191,15607],0,1299527523282513281106133448608375111680,650082433684255183964487656348921858765⟩
private def pick88 (s : State) : Option Offer :=
  if s.den=13183475646699172902591228655658307485543831938745 then some ⟨262111,1676527,524286,405937234438739684434995210255210,[(19,405937234438739684434995210255210),(191,405937234438739684434995210255210),(8191,649117583396643152748686355676436),(15607,1362704754379816922215579639790671),(131071,405937234438739684434995210255210),(154723,549826006390363510639797003724030)]⟩ else 
  if s.den=22333680094310263559206385179729288039550547321965 then some ⟨499423,1656317,524286,410890387433007647042655007986718,[(19,410890387433007647042655007986718),(47,883797505398218972537678547597854),(191,410890387433007647042655007986718),(823,410890387433007647042655007986718),(15607,410890387433007647042655007986718),(131071,410890387433007647042655007986718),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=11153953513740714757529530505615940220576452995177726195 then some ⟨499423,1824381,524286,373038709481120953861473680587299,[(19,373038709481120953861473680587299),(47,883797505398218972537678547597854),(191,373038709481120953861473680587299),(823,403775690471964392167288567360666),(131071,373038709481120953861473680587299),(262111,1298242596318104854692207880018955),(499423,373038709481120953861473680587299)]⟩ else none
private def state89 : State := ⟨191,[19,47,61,103,191],0,6318896719516534371778560,3167050364932221607604765⟩
private def pick89 (s : State) : Option Offer :=
  if s.den=19481923463909030218105863216365 then some ⟨8191,129765,129765,5244593949384479073145680382719042,[(19,13508724987187426903448090950607015),(61,21792018374699869578186013924544875),(103,51628336659222950002029222793471130),(191,5244593949384479073145680382719042),(751,10340613877470441295554895272533455),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=89432634354737786426115381076220639762992145 then some ⟨154723,1259743,524286,540240933144202370584118518510154,[(19,1042818877370750073006639965211794),(47,1099519167515443147081523945423896),(191,540240933144202370584118518510154),(823,540240933144202370584118518510154),(1951,2725245804769535118196540267587422),(16381,546659416460937391101624170942765),(131071,540240933144202370584118518510154)]⟩ else none
private def state90 : State := ⟨524287,[227,751,823,16381,31231,131071,524287],0,1339233895795445238351859237591784649574779043404840960,669924962785184591961648641051690148265924863017659805⟩
private def state91 : State := ⟨16381,[61,227,751,823,16381],0,623988797469608257914940819300134420480,312150883395549709392804352805881020515⟩
private def state92 : State := ⟨823,[61,227,751,823],0,4649646410915290519854561361920,2326415228725020587898961682465⟩
private def state93 : State := ⟨262111,[61,6007,29023,131071,210943,262111],0,53041977255671810177753198225658234435692255003368866447360,26533132271545983733080480080913705779359947886611082419605⟩
private def state94 : State := ⟨255852511,[6007,210943,1048447,1048573,3714943,4194271,255852511],0,3717808432459675579723206617570491946995487907695759771555236729592299780353710513755016696860508160,1859754203016945142692109977095011595772670873984246532762188794212415178486345947667870588353380255⟩
private def pick94 (s : State) : Option Offer :=
  if s.den=34171614318948837523127557437119569729282494235779631567759475717637693699716691976742163720718823741260559770614286212405961040480576783719072565 then some ⟨8588877823,506913874417,506913874417,1342564818579077592141961889,[(6007,1688438915744522649959577351),(210943,1342564818579077592141961889),(1048447,4952369417443509103303116746),(4194271,4951799117043592163441359179),(1023410041,20781160123342464327228363578),(2147477503,1342564818579077592141961889),(2147483647,1342564818579077592141961889),(7608203263,11181429937176216233030695505)]⟩ else 
  if s.den=293495820400128919274020527671834989447136528443813010687440082789325397366363517101962801769917070849958711878395009936708226253585631199933409815656225995 then some ⟨60865626103,1932923190857,1932923190857,352090935149955438996640836,[(6007,524501499185647105877663161),(210943,524501499185647105877663161),(4194271,4951799117043592163441359179),(1023410041,5195290030597657482181491162),(2147477503,352090935149955438996640836),(2147483647,352090935149955438996640836),(7608203263,352090935149955438996640836),(8588877823,352090935149955438996640836)]⟩ else none
private def state95 : State := ⟨1048573,[61,6007,29023,131071,210943,1048447,1048573],0,116640319031505191300659689976016629955657089622532435772543472007905280,58346863640283253754251735359513496390412837946724528256961727855242335⟩
private def state96 : State := ⟨210943,[61,6007,8191,29023,131071,210943],0,202363788211420347705382425168089345148990717721313280,101228610289327741808167074563500600048681466579468555⟩
private def pick96 (s : State) : Option Offer :=
  if s.den=111236614136169939259391850103931182127860909545290894203856812312264085 then some ⟨4194271,233290053,233290053,2917247114011658812245840652553,[(6007,13829990529885096348712592313540),(8191,2917247114011658812245840652553),(29023,2917247114011658812245840652553),(210943,2917247114011658812245840652553),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1818041353128666798558271092455721509216182691360640466481073829644517655477814795455 then some ⟨4194271,118049633,118049633,5765072847298702969510707541663,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(210943,5765072847298702969510707541663),(524287,40564901414425672137713545389419),(2096893,5765072847298702969510707541663),(3714943,5765072847298702969510707541663),(4194271,20282570392060316055143472046468)]⟩ else none
private def state97 : State := ⟨524287,[103,6007,29023,131071,262111,499711,524287],0,65878275823561995451763339661024006577282853610236179858996592640,32954247770581392842150018164220710958873927498393015597594700395⟩
private def pick97 (s : State) : Option Offer :=
  if s.den=128369611841354436253193938961093063046715159622425297176570900442555429203905 then some ⟨4194271,144216285,144216285,4719056061122895565689750050513,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(131071,10141282475904666512092000695347),(262111,4719056061122895565689750050513),(499711,10639974203868356764326386018562),(1048573,4719056061122895565689750050513),(3714943,4719056061122895565689750050513)]⟩ else 
  if s.den=144932759460225772696410145609308881088622097099392742664981187374906533586785 then some ⟨5978737,128393635,128393635,5300611154453855340467221874851,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(29023,5300611154453855340467221874851),(262111,5300611154453855340467221874851),(499711,10639974203868356764326386018562),(1048573,5300611154453855340467221874851),(4194271,20282570392060316055143472046468)]⟩ else none
private def state98 : State := ⟨4194271,[61,103,6007,524221,1048573,3714943,4194271],0,1129134393372668692166130307547499030164183262669260398320907772182772280890102906880,564825402728724824941058256057215050524922878568583066102893613980712112580433227805⟩
private def state99 : State := ⟨1048573,[61,103,6007,29023,131071,524221,1048573],0,72466414455179709299641639485606831420441528126070424550537445936988160,36249796964695258646863712152748697710435456845574497088774923503538685⟩
private def pick99 (s : State) : Option Offer :=
  if s.den=152041472164909347180039708834621433094645834019144591479033087178110703873635 then some ⟨7995391,192538197,192538197,3534699838504652284277644995625,[(61,34519250773525134031073565510652),(103,24091542294098899577453820780464),(6007,23521372761579061103218145683441),(29023,3557213642278748333060330557557),(524221,3534699838504652284277644995625),(1048573,3534699838504652284277644995625),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1215631018174066710259164867658952694572033449504162494410137833926081718754926416285 then some ⟨15990781,144648159,144648159,4704966440961595141537537403871,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(29023,4704966440961595141537537403871),(524221,4704966440961595141537537403871),(1048573,4704966440961595141537537403871),(4194271,20282570392060316055143472046468),(7995391,4704966440961595141537537403871)]⟩ else none
private def state100 : State := ⟨1237441,[61,29023,131071,524221,524287,1237441],0,85518985628335711008633772769826725330376306724542891867113010789089280,42779076903362441675718980776740867105579642194148191162685602352094145⟩
private def pick100 (s : State) : Option Offer :=
  if s.den=179427041662542891609659525221441693415786631445292127896108504062920261643295 then some ⟨4194271,123193177,123193177,5524370345947624412078837895897,[(61,85119641923893259356547862563745),(29023,5524370345947624412078837895897),(524221,5524370345947624412078837895897),(524287,40564901414425672137713545389419),(1237441,5524370345947624412078837895897),(4194271,20282570392060316055143472046468)]⟩ else none
private def state101 : State := ⟨262111,[61,103,6007,29023,131071,262111],0,251450514144378651100544211855555192068474358139453440,125783421452932705674426172382651738997548853892336235⟩
private def pick101 (s : State) : Option Offer :=
  if s.den=128427805680115641203193119998196315677113779737098951564139817299326335 then some ⟨3714943,27759253,27759253,24516680396330438968467530983761,[(61,85119641923893259356547862563745),(103,26444934792017526172623155417372),(6007,28056184569708553965068043380241),(131071,162260592151167408613834878265715),(524221,24516680396330438968467530983761),(524287,40564901414425672137713545389419),(3714943,24516680396330438968467530983761)]⟩ else none
private def state102 : State := ⟨29023,[61,103,6007,8191,29023],0,7319066572660249258468684393807281609768960,3661268200760451367683404597376879120263435⟩
private def pick102 (s : State) : Option Offer :=
  if s.den=251598035501347633101731230814362359015103890949449995 then some ⟨524287,9878197,9878197,68895642984430957079186537266218,[(61,85119641923893259356547862563745),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(29023,183196597374030853490242704963776),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=125726305918413927084899215081475828785796580450240606451445 then some ⟨1048447,13616661,13616661,49980295010786926907172706646919,[(103,278565684252749694761534353101491),(6007,271412281419829926817491066202506),(8191,50416818446627922891810629096378),(29023,183196597374030853490242704963776),(131071,162260592151167408613834878265715),(499711,49980295010786926907172706646919),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=131817368261243326610381327354528088262982067383313413112198155915 then some ⟨1048573,16613389,16613389,40964834678937387605066564977413,[(103,282964283559714215416427943323879),(6007,267013682112865406162597475980117),(29023,183196597374030853490242704963776),(131071,162260592151167408613834878265715),(499711,40964834678937387605066564977413),(524287,40964834678937387605066564977413),(1048447,324558791698321576374343177838218)]⟩ else none
private def state103 : State := ⟨262111,[103,907,6007,31231,131071,262111],0,270579605077082208902018909339605146040607468075089920,135352721475951532609241077410419200655771224749734795⟩
private def state104 : State := ⟨131071,[103,907,6007,8191,31231,131071],0,1032305293451204862432925273698286022923816796160,516394662856391119064980399183625260503264741845⟩
private def pick104 (s : State) : Option Offer :=
  if s.den=125726593033010481701362307433691815130465656019301980044245 then some ⟨524287,9509633,9509633,71565825289143853072642152947810,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(31231,71565825289143853072642152947810),(131071,162260592151167408613834878265715),(464383,71565825289143853072642152947810),(524287,649039583206376793321535588270083)]⟩ else none
private def state105 : State := ⟨8191,[61,103,907,6007,8191],0,252172911130796901132465697140548567040,126150577154685985862364490141504293845⟩
private def state106 : State := ⟨907,[61,103,751,907],0,5123639491639664796150414704640,2563862226553576759689378184685⟩
private def state107 : State := ⟨227,[47,61,103,227],0,7503689854425884566487040,3763981323767614161917705⟩
private def state108 : State := ⟨19423,[281,823,8191,15607,19423],0,22541126192729907409179543742451786805160181760,11275774571127941261929885285763884249354683515⟩
private def state109 : State := ⟨19423,[281,823,1951,16381,19423],0,23658939600800957404996110045415503039603671040,11834975539799244301382293257262650598364776745⟩
private def state110 : State := ⟨13183,[61,1123,1213,8191,13183],0,831600710774254058183100169263365373296640,416014385779254735395928532812180517456835⟩
private def pick110 (s : State) : Option Offer :=
  if s.den=128338407455433244654068789170799794461745860455187210158631235 then some ⟨524287,4019985,4019985,169295341609950516463805017895226,[(1213,169295341609950516463805017895226),(8191,649117583396643152748686355676436),(13183,169295341609950516463805017895226),(31231,169295341609950516463805017895226),(131071,169295341609950516463805017895226),(143743,591825269310866919311364586095244),(524287,649039583206376793321535588270083)]⟩ else none
private def state111 : State := ⟨607,[61,103,281,607],0,5642774770528265193998254080,2828242301546566716985978805⟩
private def state112 : State := ⟨262111,[47,487,607,1531,13183,131071,262111],0,21315100651996988293249754321711000697603905153925120,10662431592416384899050894027260008134707141927587415⟩
private def pick112 (s : State) : Option Offer :=
  if s.den=44721127617555863106927092342609861579166258879763994699465 then some ⟨7303423,137397257,137397257,4953262886768379422063347413578,[(47,13818084827187238194247252818573),(487,49073822962072099780730794252247),(607,22871389900643371961259120935908),(1531,23126983480318326214980981650018),(13183,21846797295066019220801291898472),(262111,4953262886768379422063347413578),(4194271,20282570392060316055143472046468)]⟩ else none
private def state113 : State := ⟨3135487,[487,607,13183,131071,524287,770047,1048447,3135487],0,107929517847719768401876642382093007061509019829093519704070943418613760,53989439508967530029181277040910926745236176674658606242346574126157065⟩
private def state114 : State := ⟨4194271,[487,607,1531,13183,524287,770047,1048447,4194271],0,144374896246514510166990257528405785929938038230926648443952917056061440,72220468603032559581023357467487032678071535291773503466189847958767145⟩
private def pick114 (s : State) : Option Offer :=
  if s.den=857996543215003375490301221069719739655488395702377536334885125144473693685561275595549227700334003545 then some ⟨2147483647,15718105233,15718105233,43298140822536184563967361935,[(607,66828893545575250587552569282),(1531,211965090699263481226495689638),(770047,43298140822536184563967361935),(1048447,79237910696394224121581550991),(4194271,66828893545575250587552569282),(16777183,43298140822536184563967361935),(25680481,207040981295275537259364749080),(2147483647,43298140822536184563967361935)]⟩ else none
private def state115 : State := ⟨12840241,[1531,770047,1048573,4194271,9943873,12840241],0,18436254562667591615954632648508575669996064063335720680654886228177734119454419189760,9222342255992578225149862088709864481994850856706179531860065337485426903940280807115⟩
private def state116 : State := ⟨4194271,[487,607,1531,8191,13183,770047,1048573,4194271],0,144392246879952754913778882975207705652258241228898027813939733824798720,72229147896353044166803286203074910144569543310726071847268471790818555⟩
private def state117 : State := ⟨770047,[487,607,1531,8191,13183,131071,524287,770047],0,32831308981885156460369002269822215737571511684361869066240,16423183032595232007812742341624598603568403664072007016585⟩
private def pick117 (s : State) : Option Offer :=
  if s.den=51494676897322926222480752046513487801706883299450145064411051895 then some ⟨3135487,227981533,227981533,2985174829234422802687045774289,[(487,32113075522522537291772897486736),(607,39832137340192934450217017701420),(8191,34220308439301960389612276528879),(13183,26501246621631563231168156314195),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(770047,2985174829234422802687045774289),(3135487,6782885196618253800797699213661)]⟩ else none
private def state118 : State := ⟨33554167,[47,487,607,1531,13183,1048573,2096893,33554167],0,13832348570832927716563469826048099415071474127844404992644043719995573749487490826240,6919336810269548552571106827491390402166654614995400223514130671984716856568575571705⟩
private def state119 : State := ⟨2096893,[47,487,607,1531,13183,131071,1048573,2096893],0,98286271111921348638512823650422184416193232535655988079174979357245440,49165620182161659442147467546998966750748684506074073383775102548650065⟩
private def state120 : State := ⟨1048573,[47,487,607,1531,13183,131071,1048447,1048573],0,46872312626161049933145320483735555739199612634523246324885749760,23446890319230241811168937827060783144752109194925097934789759205⟩
private def pick120 (s : State) : Option Offer :=
  if s.den=98342612106128145551573352028844057981322573785107685440048578130514555 then some ⟨7303423,152561137,152561137,4460931186176705846959892642014,[(47,13571918976891401406695525432791),(487,49443071737515854962058385330920),(607,22502141125199616779931529857235),(1531,23373149330614163002532709035800),(13183,21600631444770182433249564512690),(1048447,4460931186176705846959892642014),(1048573,4460931186176705846959892642014),(4194271,20282570392060316055143472046468)]⟩ else none
private def state121 : State := ⟨2096893,[47,487,607,1531,13183,131071,524287,2096893],0,93733271196807615522140376979042189121791339987121546098963906560,46888123365909344835454915916201320032795699017687918136147986405⟩
private def pick121 (s : State) : Option Offer :=
  if s.den=196661496078055953672348325634761626775274049314616922088819551086885755 then some ⟨4605247,39953647,39953647,17033857606087297285445536795766,[(47,40208993097849813960609384042554),(487,40706300939129868843856267353292),(607,52975370867682634654128914643122),(1531,18472534153752782204614117234295),(13183,26501246621631563231168156314195),(524287,40564901414425672137713545389419),(2096893,17033857606087297285445536795766),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=616629564353295428012250434499561828852723703063340269189506547778766155287685 then some ⟨7303423,58631183,58631183,11607555894648704716170390334160,[(47,11607555894648704716170390334160),(487,43419451794849165128493840584095),(607,28525761067866306613496074604060),(13183,26501246621631563231168156314195),(524287,40564901414425672137713545389419),(2096893,11607555894648704716170390334160),(3135487,11607555894648704716170390334160),(4194271,20282570392060316055143472046468)]⟩ else none
private def state122 : State := ⟨131071,[47,487,607,1531,8191,13183,131071],0,81320583002674384588457431638807077499709685760,40679069525568880737744291644608612895708848265⟩
private def pick122 (s : State) : Option Offer :=
  if s.den=40679069525568880737744291644608612895708848265 then some ⟨770047,15728741,15728741,43268862640810025858188472609699,[(47,153440580019314988419098088474455),(487,43268862640810025858188472609699),(607,46592181982766224307369149342838),(1531,217052391189715701784906459433574),(8191,649117583396643152748686355676436),(13183,121157622306973049972877553436558),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=21327507324351931775349741433476915829252504930312055 then some ⟨1048573,29959581,29959581,22716096524910576250273634162759,[(47,164823074455968787359594033291610),(487,32113075522522537291772897486736),(607,55150202390407403407340841112169),(1531,217052391189715701784906459433574),(8191,34220308439301960389612276528879),(13183,109775127870319251032381608619404),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=22363448337617678157473804424125190061826786852292102447515 then some ⟨3135487,23302011,23302011,29206266096169851045334637206357,[(47,80264778248783566836386140337022),(487,33465585259791681198856137932817),(607,51228862736143194056268719367329),(1531,67515543115564163323251198225032),(8191,34220308439301960389612276528879),(13183,29206266096169851045334637206357),(131071,162260592151167408613834878265715),(1048573,29206266096169851045334637206357)]⟩ else 
  if s.den=70111875650405144139489248112012548253854864280568077328197595895 then some ⟨3135487,28621591,28621591,23778018973224686458790820358783,[(47,41175695165801418794361414714044),(487,37334220255561174257183625571784),(607,52008668799731029820376883971633),(13183,26501246621631563231168156314195),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,23778018973224686458790820358783),(3135487,23778018973224686458790820358783)]⟩ else 
  if s.den=70120301537771840832943066612387019811387086427132807426851464805 then some ⟨3135487,28619243,28619243,23779969786128757036891199912714,[(47,38566098205734135600706240448485),(487,32113075522522537291772897486736),(607,54618265759798313014032058237191),(8191,34220308439301960389612276528879),(13183,26501246621631563231168156314195),(131071,162260592151167408613834878265715),(1048573,23779969786128757036891199912714),(3135487,23779969786128757036891199912714)]⟩ else none
private def state123 : State := ⟨262111,[47,487,607,13183,195967,262111],0,31868573338093153395473997916542521550812088662753280,15941625011414132031588273148446735083536056657258455⟩
private def state124 : State := ⟨13183,[47,487,607,1531,8191,13183],0,620426811238665653903636410818535442350080,310359038426264244094760028111547275108215⟩
private def state125 : State := ⟨16777183,[47,103,607,48991,1048447,1994623,16777183],0,660913149292090428164263624617620939967349577232927361643645000472330240,330607693295103817051968073825741169929757657882245458691275480853977065⟩
private def state126 : State := ⟨1048447,[47,103,607,15583,48991,524287,1048447],0,19749871969959765101958383935384552372357441703830502768640,9879457360734257642299381252176076358693934748648065075785⟩
private def state127 : State := ⟨1048573,[47,103,607,8191,15583,48991,1048573],0,19752245462844691135870267744954372195180239818429111992320,9880644651677388307428786669939467532135410985194432852315⟩
private def state128 : State := ⟨524287,[47,103,607,8191,15583,48991,524287],0,18837245118460586602252456903331927165064401576263680,9422943993100516900042998122152170170446321796569655⟩
private def state129 : State := ⟨48991,[47,103,607,8191,15583,48991],0,35929193722649739460472978407539228754166415360,17972873622844962587367220858331734661447493065⟩
private def state130 : State := ⟨262111,[47,607,15583,131071,195967,210943,262111],0,1041529248207798172416877335216439753908642045693205394006999040,521004097442212745717525455533657045828446278317575667444674615⟩
private def state131 : State := ⟨309823,[607,15583,131071,195967,262111,309823],0,1529746083305203565737288586099145888553318004611895422447779840,765225925874945741344538046817406725559543152828898072060753015⟩
private def state132 : State := ⟨524221,[47,15583,131071,195967,500167,524221],0,1294599512309652120075067203695516858471922513045983576018289803919360,647597956499548699597007302100232962231806290326527665103982083509635⟩
private def state133 : State := ⟨524287,[47,15583,131071,195967,262111,500167,524287],0,1294762503500049388865627222991624049914973638114868580684284758589440,647679489793958824743030453561045511472503056032521035888244565969345⟩
private def state134 : State := ⟨770047,[103,607,15583,131071,195967,524221,524287,770047],0,1044978249864096656325056777439170505513418224299018496777599432459267604480,522729196325959630859913854482524334174483885108773376897583957984971667045⟩
private def pick134 (s : State) : Option Offer :=
  if s.den=330530329844958472833004050325169037208576483493678992030497296043352015703196344029689429599559916059756794658139655 then some ⟨1073733343,54779808097,2147483646,12423642168238041955306947137,[(195967,12423642168238041955306947137),(524221,12423642168238041955306947137),(770047,12423642168238041955306947137),(1048573,316913557049165736464488099147),(1994623,166601407438360860762899075745),(2000671,166097773751123410798068858362),(1073733343,12423642168238041955306947137)]⟩ else none
private def state135 : State := ⟨262111,[47,103,607,15583,131071,195967,262111],0,4937467992489941275489595983846138093089360425957625692160,2469880950978286768072538342270931227053973245462402959305⟩
private def pick135 (s : State) : Option Offer :=
  if s.den=1294926474145553034772446909854199720238446470943746860325140535 then some ⟨770047,14721713,14721713,46228637512623492043809658214607,[(47,116334876622950150848398114691311),(103,169902433016638542780421970576862),(607,170265977486781275043981461705093),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,46228637512623492043809658214607),(262111,46228637512623492043809658214607),(524287,649039583206376793321535588270083)]⟩ else none
private def state136 : State := ⟨195967,[47,103,607,8191,15583,131071,195967],0,18837245118460586602252456903331927165064401576263680,9423034328884658667787839282864630736802245023911255⟩
private def pick136 (s : State) : Option Offer :=
  if s.den=1987723130437916553359170181845313801513275972078911863465 then some ⟨524287,33665533,33665533,20215474795598124851513541011323,[(47,883797505398218972537678547597854),(607,53594598804618142076418517101616),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,20215474795598124851513541011323),(210943,20215474795598124851513541011323)]⟩ else 
  if s.den=4713090811175253071891440210592553761734168486874620679585 then some ⟨524287,6988953,6988953,97377208552107436825909290685392,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,97377208552107436825909290685392),(500167,680338861339912076117478212097121)]⟩ else 
  if s.den=4940374399187951038958482894095248655105838636851360150185 then some ⟨524287,25947937,25947937,26228086411720397152449892832079,[(47,883797505398218972537678547597854),(103,168068625126177938452089651640633),(607,172099785377241879372313780641322),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,26228086411720397152449892832079),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1042137396887903956011019257129134037053990919573336464160474455 then some ⟨1048447,17743397,17743397,38355943557024448414627098456037,[(47,120271223600749672662989394570596),(607,46592181982766224307369149342838),(8191,38355943557024448414627098456037),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,38355943557024448414627098456037),(210943,38355943557024448414627098456037),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1530641617479608554743234045697272224070856243985198955810767255 then some ⟨524287,35870437,35870437,18972858731603323564938704673811,[(607,34220308439301960389612276528879),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,18972858731603323564938704673811),(309823,18972858731603323564938704673811),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=2471012242118639907302747513690938234078321993478034252237580895 then some ⟨1000333,9931065,9931065,68528877199160102861752411736661,[(47,116153104387878784716618369127195),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,68528877199160102861752411736661),(500167,68528877199160102861752411736661),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1092625827354932238967885107079269193747145617653905895839656960921385 then some ⟨1048573,22503945,22503945,30242019070073132818567998404882,[(47,124328185844225330461018944596173),(607,46592181982766224307369149342838),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,30242019070073132818567998404882),(210943,30242019070073132818567998404882),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1902795564006732304698758814675165914337309616111779841832792455452065 then some ⟨1000333,36294193,36294193,18751339473008173151191134484339,[(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,18751339473008173151191134484339),(500167,18751339473008173151191134484339),(524287,649039583206376793321535588270083),(770047,18751339473008173151191134484339)]⟩ else 
  if s.den=2471835089195265414391879328612997316510270074701862437643576009438035 then some ⟨1000333,34558237,34558237,19693271211777294279414462458358,[(47,116153104387878784716618369127195),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(195967,19693271211777294279414462458358),(524287,649039583206376793321535588270083),(1000333,85042293906937082551624598772701)]⟩ else 
  if s.den=1145697941667043362611272190385430536295025721740209066918276618484219433605 then some ⟨1994623,30754345,30754345,22129059612288179992997711863594,[(47,128384665573117806873804087866817),(607,46592181982766224307369149342838),(15583,103921543202639762559432650387573),(131071,162260592151167408613834878265715),(195967,22129059612288179992997711863594),(210943,22129059612288179992997711863594),(1048447,324558791698321576374343177838218),(1048573,22129059612288179992997711863594)]⟩ else none
private def state137 : State := ⟨262111,[47,103,607,1531,15583,131071,262111],0,25195276741559546841778229016197226552750247111557120,12603555450551811111424568127648692009644344432799415⟩
private def pick137 (s : State) : Option Offer :=
  if s.den=6607880276503457392175452549940549787660404409639106892105 then some ⟨524287,3796149,3796149,179277666351314694688419557520935,[(47,883797505398218972537678547597854),(103,179277666351314694688419557520935),(607,179277666351314694688419557520935),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,179277666351314694688419557520935),(262111,179277666351314694688419557520935),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3463989606428918937583607911182384950237124860025422254086175205 then some ⟨524287,9270609,9270609,73411006099154535255100200522268,[(47,883797505398218972537678547597854),(103,170084205251709908912201716140977),(607,170084205251709908912201716140977),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(524221,73411006099154535255100200522268),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1732573289478733098254380418112359933405252029864335372559519993759235 then some ⟨770047,32578657,32578657,20889895302985538259810685715607,[(47,142653237077472948126622360909905),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(500167,680338861339912076117478212097121),(524221,20889895302985538259810685715607),(524287,649039583206376793321535588270083)]⟩ else none
private def state138 : State := ⟨131071,[47,103,607,1531,8191,15583,131071],0,96124087190054430326647498077910307627084021760,48084801670100877534420791678520519969189940265⟩
private def pick138 (s : State) : Option Offer :=
  if s.den=5317922899712216628366098665230033817193664849558019789865 then some ⟨524287,8323305,8323305,81766165464545265003114653958198,[(47,883797505398218972537678547597854),(607,81766165464545265003114653958198),(1531,217052391189715701784906459433574),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(210943,81766165464545265003114653958198),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=12609328316087095823800678245270572260014808582455384081185 then some ⟨524287,2914317,2914317,233524607598238944811682879681084,[(47,883797505398218972537678547597854),(1531,233524607598238944811682879681084),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,233524607598238944811682879681084),(500167,680338861339912076117478212097121),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1393886089166468812677666487242109393858448687382502125141305015 then some ⟨770047,13801601,13801601,49310564320898490466921135806168,[(47,128442902568516472023067135864625),(607,49310564320898490466921135806168),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(210943,49310564320898490466921135806168),(262111,49310564320898490466921135806168),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=730704359548935447450699003608545828557869829348342646543700056268315 then some ⟨1048573,10285823,10285823,66165316459546010749625889426985,[(47,120015526499192711881714759054216),(607,66165316459546010749625889426985),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(210943,66165316459546010749625889426985),(524221,66165316459546010749625889426985),(524287,66165316459546010749625889426985)]⟩ else 
  if s.den=1073357801304371809795999045501324612412516836372833613958686502885705 then some ⟨770047,53359249,53359249,12754391161724875980296297177338,[(607,12754391161724875980296297177338),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(210943,12754391161724875980296297177338),(262111,12754391161724875980296297177338),(524287,649039583206376793321535588270083),(770047,12754391161724875980296297177338)]⟩ else 
  if s.den=766196862405305888939721806310823725088411240569279693914267199101435864495 then some ⟨1048573,81766849,81766849,8323235420773973165172956767156,[(47,157235141317454442329560128469659),(607,41517532616276819787648569109269),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715),(210943,8323235420773973165172956767156),(524221,8323235420773973165172956767156),(1048573,8323235420773973165172956767156)]⟩ else none
private def state139 : State := ⟨195967,[47,103,607,8191,15583,195967],0,143716774890598957841891913630156915016665661440,71892595073545320229401158783137618060457652905⟩
private def pick139 (s : State) : Option Offer :=
  if s.den=71892595073545320229401158783137618060457652905 then some ⟨309823,1703405,524286,399531957368844712165779256761332,[(47,883797505398218972537678547597854),(103,680338861339912076117478212097121),(607,680338861339912076117478212097121),(8191,649117583396643152748686355676436),(15583,399531957368844712165779256761332),(195967,399531957368844712165779256761332)]⟩ else 
  if s.den=2590406648452204446945671944184639157934455558715690045504890132958595 then some ⟨524287,6989477,6989477,97369908197977749540738057348717,[(47,883797505398218972537678547597854),(15583,341199853326533512077350603203784),(195967,97369908197977749540738057348717),(500167,680338861339912076117478212097121),(524221,97369908197977749540738057348717),(524287,649039583206376793321535588270083)]⟩ else none
private def state140 : State := ⟨401287,[47,607,16381,48991,401287],0,15156245327784536819917809556011921870356921073008640,7581618910648353814152208914759279064808645134453085⟩
private def state141 : State := ⟨48991,[47,103,487,607,16381,48991],0,37768997148642712515494631177637810924714721280,18893258218303493046503397605103776261898952955⟩
private def state142 : State := ⟨16381,[47,103,487,607,1531,16381],0,770921724947801937367215691901490262179840,385647531552805475424126831563017212588005⟩
private def pick142 (s : State) : Option Offer :=
  if s.den=50547207608157766469315727939796229071122403355 then some ⟨309823,3714149,524286,183235711287263092279482921892347,[(47,883797505398218972537678547597854),(103,1089341634724597517479962070539257),(487,606617690649018623942238591491157),(607,665959655362841985817206400940447),(1531,217052391189715701784906459433574),(16381,183235711287263092279482921892347),(131071,183235711287263092279482921892347)]⟩ else none
private def state143 : State := ⟨25083391,[47,487,131071,155383,524287,6749383,25083391],0,80955012706013448646136993271995392875770653232715668754459374302899858309120,40496014716355262613586726953077118104399197396576507039418414314177473399095⟩
private def state144 : State := ⟨524287,[47,103,487,8191,48991,131071,155383,524287],0,478182130171476342391656887959092628856817803728236160525271040,239200434591004842515305791100719113984017795017943682508677615⟩
private def pick144 (s : State) : Option Offer :=
  if s.den=239200434591004842515305791100719113984017795017943682508677615 then some ⟨25083391,209162743,209162743,3253756974500362748287103955524,[(47,4360439354673870678201340582727),(103,12602662744748058438030096460060),(487,7160549599269518578224592516436),(8191,3452746586833755217954630278045),(48991,7101902460855782213044046344753),(131071,10141282475904666512092000695347),(155383,3253756974500362748287103955524),(524287,3253756974500362748287103955524)]⟩ else 
  if s.den=4013109464812818396765465558256536006907725622272529445141983434858545 then some ⟨47717233,607746193,607746193,1119817354153096154280227987975,[(47,4401996474042938541277563943363),(103,12602662744748058438030096460060),(487,3391775799714307707486493052267),(8191,3449004034895828085821026481835),(48991,1119817354153096154280227987975),(131071,10141282475904666512092000695347),(155383,3218274632774971660538836065063),(16777183,1119817354153096154280227987975)]⟩ else 
  if s.den=5999958028216099547704838642743657917234686103392933404345021509992465 then some ⟨25083391,264250297,264250297,2575454943923400498303883514135,[(47,4206352421619854761616960904830),(103,12602662744748058438030096460060),(487,3004230246806067280298890771412),(8191,3452746586833755217954630278045),(131071,10141282475904666512092000695347),(155383,2657717021657325619098366379472),(524287,3109540598405539043846919360388),(25083391,2575454943923400498303883514135)]⟩ else 
  if s.den=100662393831700665658061307894781970966845182704180164631509421012079913926095 then some ⟨54001663,2615322517,2147483646,260222106229002779211245254944,[(47,4724344692014473556928432468250),(103,3856191543413611694987268546367),(487,3749940486349346613765235857696),(8191,3162472285587796960798032237491),(131071,10141282475904666512092000695347),(155383,3361540507428987223050333187235),(16777183,260222106229002779211245254944),(25083391,847877704635350559506500653506)]⟩ else 
  if s.den=5435936668472778063742299982273255454627357729564565941715290934819458440905989095985 then some ⟨54001663,1092165997,1092165997,623133054600927048387818664953,[(47,3452746586833755217954630278045),(487,2248417680264242501428374951579),(8191,3452746586833755217954630278045),(131071,10141282475904666512092000695347),(155383,2248417680264242501428374951579),(16777183,623133054600927048387818664953),(25083391,847877704635350559506500653506),(54001663,623133054600927048387818664953)]⟩ else none
private def state145 : State := ⟨1605151,[47,48991,131071,155383,1048447,1605151],0,1534922613859952348628972018564838496185213194159246364906668876103680,767812627242196495024685217523449964288273779754267796132215904958065⟩
private def state146 : State := ⟨1048447,[47,487,19423,48991,131071,210943,524287,1048447],0,680614375556494134598769135699909151495345485333483278552724636958720,340463109837501125669932864705956370706681317115179697097344044018505⟩
private def state147 : State := ⟨401287,[47,19423,48991,131071,262111,401287],0,617390872716927236969770061012088799436079806382593431799070720,308837274355017695312409783127928133336637863348804125755167455⟩
private def state148 : State := ⟨524287,[47,103,487,19423,48991,131071,524221,524287],0,422852782234830652006736330323305919124498683314634774216695443619840,211523256531261292028294438088798538302530451811076723456760779522555⟩
private def state149 : State := ⟨262111,[47,103,487,19423,48991,131071,262111],0,1538523137290243508327610247533165206624867442790697533440,769616943372244043072438885705064288991763658799821887465⟩
private def pick149 (s : State) : Option Offer :=
  if s.den=1366520342640398524217495021559631058003188214365168901405015832735667098068188955 then some ⟨16004551,747570613,747570613,910368494971694301909041487247,[(103,12602662744748058438030096460060),(487,21042207307428966481185940213417),(19423,14932247383440941909064044714353),(48991,27132087562401929202023698346338),(262111,910368494971694301909041487247),(770047,910368494971694301909041487247),(1048573,910368494971694301909041487247),(4194271,20282570392060316055143472046468)]⟩ else none
private def state150 : State := ⟨524287,[47,8191,19423,48991,131071,401287,524287],0,1234932494029317037054414928534008410445700347670908410034913280,617751136197142288657314603228372930715101065813927949150548735⟩
private def state151 : State := ⟨131071,[47,103,487,8191,19423,48991,131071],0,5869716523052143771851766601808254511906617944965120,2936225276208339379394374466180603976909643848597815⟩
private def pick151 (s : State) : Option Offer :=
  if s.den=1539424741387441628204538405750430317242026444449802632905 then some ⟨770047,12072001,12072001,56375470300398163231327533427436,[(47,56375470300398163231327533427436),(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(8191,649117583396643152748686355676436),(19423,56375470300398163231327533427436),(48991,56375470300398163231327533427436),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1242859902158584211463546041671103499019013800887409301141628255331145 then some ⟨1048573,9143891,9143891,74428351545515681117234360609017,[(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(19423,74428351545515681117234360609017),(48991,74428351545515681117234360609017),(131071,162260592151167408613834878265715),(524287,74428351545515681117234360609017),(770047,74428351545515681117234360609017),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=1303229336186133122366964863553194009276864358237913433125980564577344706085 then some ⟨1048573,23386117,23386117,29101228469945520537964862437982,[(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(19423,29101228469945520537964862437982),(48991,29101228469945520537964862437982),(131071,162260592151167408613834878265715),(770047,29101228469945520537964862437982),(1048447,324558791698321576374343177838218),(1048573,29101228469945520537964862437982)]⟩ else 
  if s.den=17596096820719619182050030717171344477796336328804191951033585082859771090420915465 then some ⟨16777183,276170513,276170513,2464291811783240330682042129761,[(487,19812565787568242645818691214082),(8191,2464291811783240330682042129761),(19423,16161888903301665744431293713688),(48991,27132087562401929202023698346338),(210943,2464291811783240330682042129761),(770047,2464291811783240330682042129761),(4194271,20282570392060316055143472046468),(16777183,2464291811783240330682042129761)]⟩ else none
private def state152 : State := ⟨262111,[47,103,487,48991,155383,262111],0,1823897393529565409072703481313273181657397481770246471680,912371077599235499421876474410891840425473312901349072945⟩
private def state153 : State := ⟨155383,[47,103,487,8191,48991,155383],0,6958465821975206816447562421076765587448867208560640,3480857642751488870829062780314034284808624258048495⟩
private def pick153 (s : State) : Option Offer :=
  if s.den=1824968410945249845620356837902504093079459186379471298065 then some ⟨770047,4603211,4603211,147845652489507199849572225749273,[(47,147845652489507199849572225749273),(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(8191,649117583396643152748686355676436),(48991,147845652489507199849572225749273),(155383,147845652489507199849572225749273),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=1405311449943156807870418921956309569363558308093952734661059055 then some ⟨770047,11039529,11039529,61647986416981822949760738421317,[(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(8191,649117583396643152748686355676436),(48991,61647986416981822949760738421317),(155383,61647986416981822949760738421317),(524287,649039583206376793321535588270083),(770047,61647986416981822949760738421317)]⟩ else none
private def state154 : State := ⟨48991,[47,103,487,8191,19423,48991],0,44782383140961790251554615797487293334248488960,22401791976931124195240552572122010032040984265⟩
private def pick154 (s : State) : Option Offer :=
  if s.den=2477518850260477904176743481961784242204490575883106993865 then some ⟨524287,7566445,7566445,89945110794022414347391570924462,[(47,883797505398218972537678547597854),(487,89945110794022414347391570924462),(8191,649117583396643152748686355676436),(19423,89945110794022414347391570924462),(48991,89945110794022414347391570924462),(210943,89945110794022414347391570924462),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=4713103098298954678436226192127724139703680187180443798785 then some ⟨524287,5440189,5440189,125099465081429510431852499033313,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(19423,125099465081429510431852499033313),(48991,125099465081429510431852499033313),(401287,847979662686808070711100331015207),(524287,649039583206376793321535588270083)]⟩ else none
private def state155 : State := ⟨195967,[47,103,487,8191,131071,155383,195967],0,3648240128871737231381659606621495276312391691041840824320,1824985906533948813320945781757886194440980512248249274865⟩
private def pick155 (s : State) : Option Offer :=
  if s.den=1824985906533948813320945781757886194440980512248249274865 then some ⟨401287,2068105,524286,329076489753603867756593216912844,[(47,883797505398218972537678547597854),(103,329076489753603867756593216912844),(487,329076489753603867756593216912844),(8191,649117583396643152748686355676436),(131071,329076489753603867756593216912844),(155383,329076489753603867756593216912844),(195967,329076489753603867756593216912844)]⟩ else 
  if s.den=383957977080340695806296593960489351173513758366264047984022567230185 then some ⟨524287,2767531,2767531,245910428407803535688217842858323,[(47,883797505398218972537678547597854),(8191,649117583396643152748686355676436),(131071,245910428407803535688217842858323),(155383,245910428407803535688217842858323),(195967,245910428407803535688217842858323),(401287,847979662686808070711100331015207),(524287,649039583206376793321535588270083)]⟩ else none
private def state156 : State := ⟨131071,[47,103,487,1531,8191,19423,131071],0,119809693889862503507751604380475475830882959360,59933973101352072409103191732779571286759687465⟩
private def pick156 (s : State) : Option Offer :=
  if s.den=59933973101352072409103191732779571286759687465 then some ⟨210943,2487429,524286,273601672185166662818013786469297,[(47,1116224621728624299359734510592543),(103,1080406779017213397533156294009896),(487,847979662686808070711100331015207),(1531,273601672185166662818013786469297),(8191,2596485192636209709384415760037910),(19423,273601672185166662818013786469297),(131071,273601672185166662818013786469297)]⟩ else 
  if s.den=9312720542407389067143681241014488125250580517374095 then some ⟨262111,1599289,524286,425542058903598365853044205808667,[(47,1116224621728624299359734510592543),(103,1080406779017213397533156294009896),(487,847979662686808070711100331015207),(1531,425542058903598365853044205808667),(8191,649117583396643152748686355676436),(131071,425542058903598365853044205808667),(155383,425542058903598365853044205808667)]⟩ else 
  if s.den=12642652087918510210193454573687721105942948752929495 then some ⟨210943,2974585,524286,228793170758904831069459845613266,[(47,883797505398218972537678547597854),(487,228793170758904831069459845613266),(1531,228793170758904831069459845613266),(8191,2596485192636209709384415760037910),(19423,228793170758904831069459845613266),(131071,228793170758904831069459845613266),(210943,228793170758904831069459845613266)]⟩ else 
  if s.den=2440966494090943155778097433763548496997554909989441414545 then some ⟨401287,3851309,524286,176709979345172492502354190448894,[(47,883797505398218972537678547597854),(103,211994123241403272880026544205694),(487,211994123241403272880026544205694),(1531,217052391189715701784906459433574),(131071,176709979345172492502354190448894),(155383,176709979345172492502354190448894),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=2477542601713126690360980712441861641968321838265334346665 then some ⟨210943,11307541,524286,60186802227104631053449128759608,[(47,883797505398218972537678547597854),(487,60186802227104631053449128759608),(8191,2596485192636209709384415760037910),(19423,60186802227104631053449128759608),(131071,162260592151167408613834878265715),(195967,60186802227104631053449128759608),(210943,60186802227104631053449128759608)]⟩ else 
  if s.den=3078514901549846877768909210160321967725683266804610965705 then some ⟨309823,10785061,524286,63102539136484895813454297093317,[(47,883797505398218972537678547597854),(103,847979662686808070711100331015207),(487,847979662686808070711100331015207),(19423,63102539136484895813454297093317),(131071,162260592151167408613834878265715),(195967,63102539136484895813454297093317),(262111,1298242596318104854692207880018955)]⟩ else none
private def state157 : State := ⟨8191,[47,103,487,607,1531,8191],0,47059072454389081758467567568153477120,23542368082095444443204128658996228105⟩
private def pick157 (s : State) : Option Offer :=
  if s.den=71050961253117692450226833098202410336768472945 then some ⟨210943,1061739,524286,640990614305283056313038529114535,[(47,1116224621728624299359734510592543),(103,1080406779017213397533156294009896),(487,847979662686808070711100331015207),(1531,640990614305283056313038529114535),(8191,2596485192636209709384415760037910),(155383,640990614305283056313038529114535)]⟩ else 
  if s.den=89608539697970272400414471349860871179379387305 then some ⟨195967,6100669,524286,111555754597057622193033127164175,[(47,1116224621728624299359734510592543),(103,3226312132443405897956543575312344),(487,847979662686808070711100331015207),(8191,2596485192636209709384415760037910),(19423,111555754597057622193033127164175),(195967,111555754597057622193033127164175)]⟩ else 
  if s.den=96158230657825232976208071408997352653480513865 then some ⟨309823,3188265,524286,213459274508824369030412846756320,[(47,883797505398218972537678547597854),(103,680338861339912076117478212097121),(607,680338861339912076117478212097121),(1531,217052391189715701784906459433574),(15583,341199853326533512077350603203784),(262111,1298242596318104854692207880018955)]⟩ else 
  if s.den=13923643723889714836393601801755431746465507337612815 then some ⟨210943,7668805,524286,88744561094183112874398190443432,[(47,1116224621728624299359734510592543),(103,1080406779017213397533156294009896),(487,847979662686808070711100331015207),(8191,2596485192636209709384415760037910),(155383,88744561094183112874398190443432),(195967,88744561094183112874398190443432)]⟩ else 
  if s.den=2937095178048468116733375544867696038894673514318060034545 then some ⟨210943,9459985,524286,71941417860797551679706597300476,[(47,883797505398218972537678547597854),(487,71941417860797551679706597300476),(8191,2596485192636209709384415760037910),(155383,71941417860797551679706597300476),(195967,71941417860797551679706597300476),(210943,71941417860797551679706597300476)]⟩ else none
private def state158 : State := ⟨524287,[47,1531,13183,15583,131071,155383,524287],0,244796026203578388417577371376102683663525043403127592750940160,122454304739698533822514565919278748679561737074520154306269935⟩
private def pick158 (s : State) : Option Offer :=
  if s.den=122454304739698533822514565919278748679561737074520154306269935 then some ⟨1994623,27089313,27089313,25122997170207931331693395652505,[(47,195005945649970929325481626099982),(1531,217052391189715701784906459433574),(13183,79592256676317109066494015811031),(15583,91769522631895817842555732312934),(131071,162260592151167408613834878265715),(155383,25122997170207931331693395652505),(524287,40564901414425672137713545389419)]⟩ else none
private def state159 : State := ⟨131071,[47,1531,13183,15583,19423,131071],0,3004887027604696519226164113664515171576460062228480,1503147038056186432252467165152485803267447097223735⟩
private def state160 : State := ⟨1531,[47,103,487,607,1531],0,5744515680467417206844185494159360,2874175080221638926041280510193655⟩
private def state161 : State := ⟨4194271,[19,751,3061,8191,15583,210943,4194271],0,322088667415610741835956268222184089659658457264529337263063040,161117980794612192760242824667476765421523548678173987155430285⟩
private def state162 : State := ⟨1994623,[19,103,751,3061,131071,262111,1994623],0,190326657640401341058413452008678704500881087649041632345456640,95206910979873302321667200224282448616467404122759829281782285⟩
private def pick162 (s : State) : Option Offer :=
  if s.den=2456714970169472598961052653832521641654151953905863952351711210492234963885 then some ⟨9960217,111269123,111269123,6116384451433817150933680090779,[(19,17079924734058540621401898676906),(103,12602662744748058438030096460060),(3061,6116384451433817150933680090779),(262111,6116384451433817150933680090779),(1994623,6116384451433817150933680090779),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277)]⟩ else 
  if s.den=24469414210036473861206058980597797208071592411876402537900703977835337055281763045 then some ⟨9960217,143407401,143407401,4745673717647786720064393432969,[(103,12602662744748058438030096460060),(3061,4745673717647786720064393432969),(1994623,4745673717647786720064393432969),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(9960217,4745673717647786720064393432969)]⟩ else none
private def state163 : State := ⟨262111,[19,103,751,3061,15583,131071,262111],0,95419817289073700636517685543079149002960501652963983360,47731782386883788225477797169832318496511573426537159795⟩
private def state164 : State := ⟨33554167,[103,3061,8191,1994623,14611423,16777183,33554167],0,5997093604094107351096148261646974724778077022921616308934052283800353326874580053949194887495680,2999918017660136580389484572822902718224941866469248322728366221646134764345227815478602484076395⟩
private def state165 : State := ⟨4194271,[103,3061,8191,456607,524287,1994623,4194271],0,729092686352780058756053206965370337991433980891617843518900952041374351360,364713105375986769600669009564029392857751507803982710050202854530443273965⟩
private def pick165 (s : State) : Option Offer :=
  if s.den=364713105375986769600669009564029392857751507803982710050202854530443273965 then some ⟨16777183,176610259,176610259,3853483584109782246153374447311,[(103,12602662744748058438030096460060),(3061,6785927433297606424996452457794),(8191,6785927433297606424996452457794),(456607,3853483584109782246153374447311),(524287,3853483584109782246153374447311),(1994623,3853483584109782246153374447311),(4194271,20282570392060316055143472046468)]⟩ else none
private def state166 : State := ⟨524287,[103,3061,8191,15583,131071,456607,524287],0,87149542237313869453682930000449638648417901928432155093893120,43594736704458818356621338827715758557308385628185386214950605⟩
private def state167 : State := ⟨6152191,[103,8191,465271,524287,1994623,4194271,6152191],0,4570629556072160788177467118635005142203964242962928064535256707478828829722542080,2286359919867467756357259449735404210110887368583349363227218337368182832104317195⟩
private def state168 : State := ⟨1994623,[103,751,8191,131071,465271,524287,1994623],0,177128951493791269955993587284411720566176066614671470492758489169920,88605014420438093194438572987265219288461366467676678042907180845995⟩
private def pick168 (s : State) : Option Offer :=
  if s.den=3679189726900061805211401184290068923503238422226697386798948514180671193610697235 then some ⟨16777183,185684043,185684043,3665176193098493266471741003957,[(131071,10141282475904666512092000695347),(465271,3665176193098493266471741003957),(524287,3665176193098493266471741003957),(1994623,3665176193098493266471741003957),(6152191,13827690848212828229658459770277),(6749383,12604203211061724994903223092207)]⟩ else none
private def state169 : State := ⟨524287,[103,751,8191,15583,131071,465271,524287],0,88803178691217627961958538192868290247272702331202006239150080,44421935584036729344060793938135286361613882156014784770308565⟩
private def state170 : State := ⟨1048447,[19,3061,15583,131071,524287,618823,1048447],0,123832784417652722835531854488032586084087034229332448984471730913280,61944738247670649342960053596021326105860591306732856413809051942715⟩
private def state171 : State := ⟨1994623,[19,3061,8191,131071,618823,1048573,1994623],0,247029527643097914329092223715343657622354334150250723928869911999660687360,123571248367718764157930423222514561155428080787311604061221947682345202255⟩
private def state172 : State := ⟨6152191,[3061,131071,524287,1001983,1994623,2096893,6152191],0,5159370001372264462004418166489641924302805920890605985483736628309124442776469986344960,2580864660873118291299941946732976788085510997665403978084617605880963070468741217185735⟩
private def state173 : State := ⟨1994623,[751,3061,131071,524287,1001983,1048447,1994623],0,399935832282439136982489302140115061153434615366418077463934457030922731520,200059487088012724851630502025034353386926906247737706774350690165791940845⟩
private def state174 : State := ⟨1048447,[751,3061,15583,131071,524287,1001983,1048447],0,200506878630979641768317889557187249904460497500490356811075399188480,100299398476811269523930337725492162372000576674257594931147735770515⟩
private def state175 : State := ⟨119109631,[103,751,1048573,1994623,2096893,4194271,119109631],0,438438381504486730238604001154158290617402276579581184914907242603760276418953681347793356062720,219319428401773861326801430537034527897741685878544200096515791531089905606756335447975762586635⟩
private def state176 : State := ⟨4194271,[19,103,751,3061,1048573,1994623,2096893,4194271],0,3680964957598783700705279663311849461657326559279279654855345725556101763616847387688960,1841324052139611290767926487296686595374824777003500246730810470994489988863758090628085⟩
private def state177 : State := ⟨39845887,[103,3061,131071,1048573,1994623,2096893,6152191,39845887],0,215138671439789317904675125168812381596936069346351572479905499764024642250210939852767394529280,107618528007357696093169599492821807923238661345851592128247744579324580194928741254040190426795⟩
private def state178 : State := ⟨6152191,[19,103,3061,131071,1048573,1994623,2096893,6152191],0,5399269089944471005506895094640942161884711148772781082954042830317262404848674469314560,2700869176468770693777493257781457040302269123682742766605942153560907809504372214227285⟩
private def pick178 (s : State) : Option Offer :=
  if s.den=2700869176468770693777493257781457040302269123682742766605942153560907809504372214227285 then some ⟨54001663,936587769,936587769,726642773232582035701076099430,[(19,3371323863410350473057368267087),(103,1326596039606368397428062888417),(3061,2342443645076385040492201275390),(131071,10141282475904666512092000695347),(1048573,726642773232582035701076099430),(1994623,2665622538590007062529655274780),(2096893,726642773232582035701076099430),(6152191,3456922606696755169826182424867)]⟩ else 
  if s.den=108996878779400062653949230292024965583358360161355348340786354674204239642799964552360086144555 then some ⟨49217527,1187391409,1187391409,573159556893742800295727265839,[(19,1455546358379654287402749696633),(131071,10141282475904666512092000695347),(1048573,573159556893742800295727265839),(1994623,2665622538590007062529655274780),(2096893,573159556893742800295727265839),(6152191,3456922606696755169826182424867),(40356223,573159556893742800295727265839)]⟩ else none
private def state179 : State := ⟨1048573,[19,103,751,3061,15583,131071,1048447,1048573],0,209829997039474529421200500930691571303852917517724010965061892833280,104963099333047989156019818719312097285977666971451919932512203041465⟩
private def pick179 (s : State) : Option Offer :=
  if s.den=439009318219926964845124811271538390193391122558246772020885267307355673694846635 then some ⟨18390487,161316261,161316261,4218822886316940651920696419214,[(19,18074920595506460617558298183376),(103,12623887790848852105272994573164),(751,5213818747764860648077095925684),(3061,4240047932417734319163594532318),(131071,10141282475904666512092000695347),(1048573,4218822886316940651920696419214),(1994623,4218822886316940651920696419214),(2096893,4218822886316940651920696419214)]⟩ else 
  if s.den=923143898440763638425871198365147998080251143701591853062363399496792120046624395 then some ⟨6152191,78295149,78295149,8692297575701362123044803387035,[(19,17079924734058540621401898676906),(103,28456119621555592774936089253733),(751,18503174245690867737990970300175),(3061,18503174245690867737990970300175),(15583,24545754452508896459950796180708),(1048573,8692297575701362123044803387035),(2096893,8692297575701362123044803387035),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=5402363049357715117824715149417871871328502989736691946816109168354352062350207068905895 then some ⟨6152191,123497991,123497991,5510735262421207539536001155384,[(19,17079924734058540621401898676906),(103,12602662744748058438030096460060),(3061,5510735262421207539536001155384),(1048447,5510735262421207539536001155384),(1048573,5510735262421207539536001155384),(1994623,5510735262421207539536001155384),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277)]⟩ else 
  if s.den=5679357583692180089450898953741278227457338364020640084083594545113569009821762183299445 then some ⟨12840391,114829117,114829117,5926761013427255797209946453421,[(19,17079924734058540621401898676906),(103,12602662744748058438030096460060),(3061,5926761013427255797209946453421),(15583,5926761013427255797209946453421),(1048573,5926761013427255797209946453421),(2096893,5926761013427255797209946453421),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277)]⟩ else none
private def state180 : State := ⟨1048447,[19,103,751,3061,15583,131071,524287,1048447],0,200109860667415489437274337272039523489856621962516723631390720,100100898395293402706363618669670206352802968387944301381508205⟩
private def state181 : State := ⟨524287,[19,103,751,3061,8191,15583,131071,524287],0,190862933276057076209096051756538734863204109276298608640,95475401613332293102430183566427493571733209583263914515⟩
private def pick181 (s : State) : Option Offer :=
  if s.den=100112928295896682575294524872799576216993006772351792634737095 then some ⟨2522263,18348687,18348687,37090650346909123629758860394945,[(19,61664979722209512573881101422690),(103,50416818446627922891810629096378),(751,110621540271330522452451763496176),(3061,37090650346909123629758860394945),(8191,74991147821928311835932870124123),(15583,37090650346909123629758860394945),(131071,162260592151167408613834878265715),(1048573,37090650346909123629758860394945)]⟩ else 
  if s.den=190437431992189698464848600035818306510531209698598618961652845 then some ⟨1994623,15195721,15195721,44786603665721220265017317366089,[(19,65512956381615560891510329908262),(103,137726693467133118706068236942673),(751,110621540271330522452451763496176),(3061,132096478686226416079274925212384),(8191,71143171162522263518303641638551),(131071,162260592151167408613834878265715),(524287,44786603665721220265017317366089),(1994623,44786603665721220265017317366089)]⟩ else 
  if s.den=199687549376346328688381691085358109112667242147288649680477208640185 then some ⟨2522263,47657465,47657465,14280338533362547230045685704507,[(19,51659616915784221069702620563670),(103,50416818446627922891810629096378),(751,110621540271330522452451763496176),(3061,18503174245690867737990970300175),(8191,84996510628353603340111350983142),(131071,162260592151167408613834878265715),(1048573,14280338533362547230045685704507),(1994623,14280338533362547230045685704507)]⟩ else 
  if s.den=41385473090998544713911509595518540435735642991306221717388440942128400098022023705107759343265 then some ⟨8015863,1394357077,1394357077,488084971251504557699999549588,[(3061,6785927433297606424996452457794),(8191,6785927433297606424996452457794),(1048573,488084971251504557699999549588),(1994623,2665622538590007062529655274780),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(8015863,488084971251504557699999549588)]⟩ else none
private def state182 : State := ⟨131071,[19,103,751,3061,8191,15583,131071],0,364042154838670875948135474694325895048530787041280,182105224072563868839834257890101210924042002916845⟩
private def pick182 (s : State) : Option Offer :=
  if s.den=182105224072563868839834257890101210924042002916845 then some ⟨1001983,14282857,14282857,47649061657753552172842535275929,[(19,66944185377631726845422938863182),(103,136295464471116952752155627987753),(751,110621540271330522452451763496176),(3061,133527707682242582033187534167304),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=236329171716082718734633757268862347934935149032078256319573485 then some ⟨39845887,1566665113,1566665113,434403452400026046234393434702,[(19,4790469488958649687261534273949),(3061,6399335539272940281661433348626),(8191,7172519327322272568331471566962),(15583,434403452400026046234393434702),(131071,10141282475904666512092000695347),(210943,434403452400026046234393434702),(6152191,13827690848212828229658459770277)]⟩ else none
private def state183 : State := ⟨262111,[19,751,3061,15583,210943,262111],0,153566268449602986961895650170893005426639557347738910720,76818559193386995900290399618496377998257744530170885235⟩
private def state184 : State := ⟨262111,[19,103,751,3061,15583,262111],0,727995432198133092014447674126275245689090741370880,364167377885907548011976693317608918040692246389645⟩
private def state185 : State := ⟨15583,[19,103,751,3061,8191,15583],0,2777421225270621306977351949267012749088522240,1389363200651279602962014922371090561024498195⟩
private def pick185 (s : State) : Option Offer :=
  if s.den=728425064379857429198145917605171956967851085161965 then some ⟨524287,6689565,6689565,101735274841021340988053664904002,[(19,323021105747083992287784284538123),(103,672675251542597273029843658048753),(751,427099374831185376789893220833279),(3061,134911586076679767392671581077529),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=153656168355480265687344494297387788118669411457320382995 then some ⟨524287,11955229,11955229,56926114409174171981711869748672,[(19,68328063772068912204906985773406),(751,110621540271330522452451763496176),(3061,56926114409174171981711869748672),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(210943,56926114409174171981711869748672),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=332603983371293561173877812999944751755219580442549352755 then some ⟨524287,3732653,3732653,182327351040098537669252731197767,[(103,182327351040098537669252731197767),(3061,182327351040098537669252731197767),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(456607,182327351040098537669252731197767),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=338915058129080645940450549230075961590389042244392617515 then some ⟨524287,22289881,22289881,30532452543908912161834745320693,[(103,519784952274540025129547872241117),(751,579989674099242624690189006640915),(8191,649117583396643152748686355676436),(15583,341199853326533512077350603203784),(465271,30532452543908912161834745320693),(524287,649039583206376793321535588270083)]⟩ else none
private def state186 : State := ⟨1048573,[19,487,751,3061,16381,131071,210943,1048573],0,44378828942640403553149181921686307688494559557136700471050051256320,22199573073382081166677832371285371509871146352537465500725666027595⟩
private def pick186 (s : State) : Option Offer :=
  if s.den=93111025554067334957042998657743466448078762883203667963194139975226908245 then some ⟨18390487,122348685,122348685,5562501418318283739026285528640,[(19,17403081329505789074005503628663),(487,7133410128293125343579114108901),(751,5885658013765532191629890480397),(3061,7133410128293125343579114108901),(16381,20286125313283573620623992977273),(210943,5562501418318283739026285528640),(1048573,5562501418318283739026285528640),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=572836813414503071516705322955181434590672132301179657210151319208331207862714795 then some ⟨33554167,486645269,486645269,1398482174172491394191996583170,[(19,17079924734058540621401898676906),(487,6595567195596216798894312179144),(3061,7671253060990033888263916038658),(16381,2106849419319447047407612126816),(210943,1398482174172491394191996583170),(1048573,1398482174172491394191996583170),(4194271,1398482174172491394191996583170),(6152191,13827690848212828229658459770277)]⟩ else 
  if s.den=19217693820595199005623955468928114904719596217341945578647775770229708152435012541806165 then some ⟨39845887,297214329,297214329,2289811316068401691786364764613,[(19,2856883754243367756774784771238),(487,6849873909205642311084904105589),(3061,7416946347380608376073324112214),(210943,2289811316068401691786364764613),(1048573,2289811316068401691786364764613),(4194271,2289811316068401691786364764613),(6152191,13827690848212828229658459770277),(33548287,2289811316068401691786364764613)]⟩ else 
  if s.den=19221062101058076283684473696227091371554989369479876515032171459986653139937245304800765 then some ⟨39845887,297202793,297202793,2289900195661609838662415312038,[(19,2856883754243367756774784771238),(487,6849918349002246384522929379301),(3061,7416901907584004302635298838501),(16381,2289900195661609838662415312038),(210943,2289900195661609838662415312038),(1048573,2289900195661609838662415312038),(6152191,13827690848212828229658459770277),(33554167,2289900195661609838662415312038)]⟩ else none
private def state187 : State := ⟨524287,[19,751,3061,16381,131071,401287,524287],0,80512951752905450828278346636797152029122000242731338023567360,40275034786496512132057670183782367377863327433051181974361135⟩
private def state188 : State := ⟨401287,[19,751,3061,16381,131071,401287],0,153566268449602986961895650170893005426639557347738910720,76818679056502473134099587027300633770937153568658353105⟩
private def pick188 (s : State) : Option Offer :=
  if s.den=1552298741040031664646767055282488061115581013956142127621266501378678110640000387443365 then some ⟨16777183,1277993785,1277993785,532525855626032584287371330890,[(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(465271,532525855626032584287371330890),(802573,532525855626032584287371330890),(6152191,13827690848212828229658459770277),(16777183,532525855626032584287371330890)]⟩ else none
private def state189 : State := ⟨131071,[19,103,487,751,3061,16381,131071],0,382683430477868730093836970382600539828351601213440,191430769141543267372478019540380410456698456637415⟩
private def pick189 (s : State) : Option Offer :=
  if s.den=81555972285158160737175404755877114397175365854171209346850332496813889865 then some ⟨1244953,24859905,24859905,27375998976740937945126870551740,[(103,265761916791372687603798899468588),(487,158226329691433858156254188942799),(751,110621540271330522452451763496176),(3061,134911586076679767392671581077529),(131071,162260592151167408613834878265715),(1048573,27375998976740937945126870551740),(1244953,27375998976740937945126870551740)]⟩ else none
private def state190 : State := ⟨28537,[103,487,3061,8191,28537],0,5086116974253913684453264240771432869192007680,2544327642750790350364308531072566985815061605⟩
private def pick190 (s : State) : Option Offer :=
  if s.den=145212411554715857666342180793904615581423010982165 then some ⟨210943,1153323,524286,590090316279027581108457227388630,[(103,847979662686808070711100331015207),(487,847979662686808070711100331015207),(3061,590090316279027581108457227388630),(8191,2596485192636209709384415760037910),(57073,590090316279027581108457227388630)]⟩ else 
  if s.den=19033135994888162180185135978837871868872695472443348715 then some ⟨262111,3844205,524286,177036535211279556352158434543303,[(103,847979662686808070711100331015207),(487,847979662686808070711100331015207),(3061,177036535211279556352158434543303),(8191,649117583396643152748686355676436),(57073,177036535211279556352158434543303),(131071,177036535211279556352158434543303)]⟩ else none
private def state191 : State := ⟨8191,[19,103,487,751,3061,8191],0,178222614557919745057581618921137881743360,89158903975568221970224919615676734969165⟩
private def pick191 (s : State) : Option Offer :=
  if s.den=1460512006023783044094254408224400595529891865 then some ⟨465271,4051589,524286,167974770847160688541396774170218,[(19,621471823621253003491314962661230),(103,646709396544328229468874116177219),(487,211994123241403272880026544205694),(751,453065229829454420350862762704813),(3061,167974770847160688541396774170218),(16381,471847009300621778711933379224300)]⟩ else 
  if s.den=307276474479453976333877594462408674518873949485783903185 then some ⟨524287,2807755,2807755,242387506688395863216964875804170,[(19,546659416460937391101624170942765),(751,242387506688395863216964875804170),(3061,242387506688395863216964875804170),(16381,546659416460937391101624170942765),(401287,847979662686808070711100331015207),(524287,649039583206376793321535588270083)]⟩ else none
private def state192 : State := ⟨3061,[19,103,487,751,3061],0,21755690253652312629099318715959214080,10884984003854013181568174779108379315⟩
private def state193 : State := ⟨48991,[19,6007,13183,15583,16381,48991],0,57664133802825921604191816639170323537703153784075960975360,28845698562963475074182098839859317948830137768311675621245⟩
private def state194 : State := ⟨1531,[19,103,487,751,1531],0,7105058867946542334780966269091840,3556022216221500549352556281969415⟩
private def state195 : State := ⟨131071,[19,47,487,823,6121,8191,131071],0,156702322491153870010643754734876948491341272186880,78388726985947634396028618058959717568418543200595⟩
private def pick195 (s : State) : Option Offer :=
  if s.den=78388726985947634396028618058959717568418543200595 then some ⟨262111,1621951,524286,419596358855401258685835277923647,[(19,419596358855401258685835277923647),(47,883797505398218972537678547597854),(487,419596358855401258685835277923647),(823,419596358855401258685835277923647),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(131071,419596358855401258685835277923647)]⟩ else 
  if s.den=12128539005446775836656735871936424381338422259625660185 then some ⟨262111,4068017,524286,167296433088130390538375138270941,[(19,167296433088130390538375138270941),(487,167296433088130390538375138270941),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(131071,167296433088130390538375138270941),(154723,549826006390363510639797003724030)]⟩ else 
  if s.den=20546547619013720399177457108051990531575752776851156045 then some ⟨524221,1958609,524286,347473504840362178937577237143063,[(19,347473504840362178937577237143063),(47,883797505398218972537678547597854),(487,347473504840362178937577237143063),(823,403775690471964392167288567360666),(6121,868636751444029538404960924462641),(131071,347473504840362178937577237143063),(262111,347473504840362178937577237143063)]⟩ else 
  if s.den=10770931739386991521377205742640122528453172696433689873065945 then some ⟨524221,4370829,524286,155706099195799452901669046046766,[(19,155706099195799452901669046046766),(47,883797505398218972537678547597854),(487,155706099195799452901669046046766),(823,403775690471964392167288567360666),(6121,868636751444029538404960924462641),(131071,162260592151167408613834878265715),(524221,155706099195799452901669046046766)]⟩ else none
private def state196 : State := ⟨524287,[19,47,823,15583,391711,524287],0,5717993691281511654807500670111678430747324653653404585820160,2860308642076977427687400042012352431172262289511325264394045⟩
private def state197 : State := ⟨15583,[19,47,823,12241,15583],0,27842413430010547177148953430090697850909737615360,13927656317155684523685628694918424978152918590685⟩
private def state198 : State := ⟨6121,[19,47,487,823,6121],0,145940410430686427290219585164335508357120,73014660949516526345198070050952232749395⟩
private def state199 : State := ⟨487,[19,47,103,383,487],0,6167243198248137546855874560,3092782204803784850638996715⟩
private def pick199 (s : State) : Option Offer :=
  if s.den=15377118277005515638931501410186955 then some ⟨8191,43203,43203,15752719344533410340178904586800371,[(47,15752719344533410340178904586800371),(103,51628336659222950002029222793471130),(383,15752719344533410340178904586800371),(487,43676340254259846420661610503371610),(607,35040919258669391768445536755408116),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=51758026468392384915286221219968072615 then some ⟨3571,19221,8190,35407353095149936367865835017092578,[(103,51628336659222950002029222793471130),(487,43676340254259846420661610503371610),(3061,111203387882659628582802159291427521),(3571,35407353095149936367865835017092578)]⟩ else none
private def state200 : State := ⟨255850591,[823,6007,98047,524287,19886533,255850591],0,131604512237398692268971391170627173974427383166176733824818377768270498365440,65832344175965496241891255851991101673977542726283423339671575469979878191955⟩
private def state201 : State := ⟨67108351,[607,823,6007,98047,524287,31975711,67108351],0,55503715210500931171098313244943256239626705256245871267139216982993818091520,27764547354511874291127230578208368015110805264009962808944527262990497720585⟩
private def state202 : State := ⟨67108351,[607,823,6007,16381,98047,524287,31981567,67108351],0,55513880105539787333329757902762365559492334956250067446481224043060296417280,27769632126178343929154946085840582610842436966448918500725991611090593832745⟩
private def state203 : State := ⟨31981567,[607,823,6007,16381,98047,131071,524287,31981567],0,827227587194210749406120983313110796693269042819738256223029050736640,413802927837972712653227704639033413454644966115303868824402966049495⟩
private def pick203 (s : State) : Option Offer :=
  if s.den=20362970210383047641593122174684886431150439080791365630207052326546954431785 then some ⟨1272971263,8225980913,2147483646,82733565885904326669417986147,[(607,192344951690852615412211654101),(823,131781765616582838959916128171),(16381,82733565885904326669417986147),(98047,165007249733662842913823810447),(131071,108196042980040229871869564134),(524287,133656990479636708255852393838),(31981567,82733565885904326669417986147),(49209343,82733565885904326669417986147)]⟩ else none
private def state204 : State := ⟨255850591,[607,823,98047,524287,33548287,49209343,255850591],0,10925205660286290937275599017160675827103747882164844911057478497627139777356124651520,5465100604119719922190059613877842177476582286584617321216659214697345853402904404535⟩
private def state205 : State := ⟨49209343,[61,607,823,98047,131071,524287,33548287,49209343],0,42701506277094293130561132401681821502698527592872815830957618021173622210560,21360515849344744809247126632112576114692587466349129211965194228131940697385⟩
private def pick205 (s : State) : Option Offer :=
  if s.den=21360515849344744809247126632112576114692587466349129211965194228131940697385 then some ⟨1023408223,12652478137,2147483646,53789046420217254466436167917,[(61,332498518417543057419157091566),(607,534626942616617316005637537216),(823,133966938236603693694323910300),(98047,156132240402225433812272519293),(131071,92631196937186266403174763954),(524287,131471817859615853521444611709),(33548287,53789046420217254466436167917),(49209343,53789046420217254466436167917)]⟩ else none
private def state206 : State := ⟨33548287,[61,607,823,6007,98047,131071,524287,33548287],0,867751991920361570570035081176490007724925729407667288370225338122240,434074396184170652496765230783767548261975118553180626938368070228695⟩
private def pick206 (s : State) : Option Offer :=
  if s.den=29130016939240384791651947472033077731174066209133457678980059824099914331945 then some ⟨536866807,3406301701,2147483646,199795788388938401591911489600,[(61,399716592355722963464403295201),(607,668867540526841111210982423567),(823,527993138098358899726388936760),(6007,200661862796117256678107630076),(98047,527127063691180044640192796284),(524287,400388385830163247756306439110),(33548287,199795788388938401591911489600),(67108351,199795788388938401591911489600)]⟩ else 
  if s.den=15638939182025898388545541294642120239918225286904073660983655734433502656364850249615 then some ⟨603138841,24290805481,2147483646,28017380254195652414921629946,[(61,433853356743985913708910547069),(607,686368959924562013876334119738),(823,520036681949786982006247399205),(6007,62608713059067453244386315511),(98047,534217445432573107274138193364),(524287,382886966432442345090954742938),(33548287,28017380254195652414921629946),(536866807,28017380254195652414921629946)]⟩ else none
private def state207 : State := ⟨524287,[61,607,823,6007,16381,98047,131071,524287],0,25865760778027229603192719735102131224249825487597676768788480,12938794644989493874806938154063351975675393457590863788018985⟩
private def pick207 (s : State) : Option Offer :=
  if s.den=257307766687806854594646044229739933154883909282364813218944549829005 then some ⟨645541447,5837794815,2147483646,116579077444310095528211745631,[(61,440458873420858261410057026710),(823,131781765616582838959916128171),(6007,116579077444310095528211745631),(98047,131781765616582838959916128171),(131071,116579077444310095528211745631),(524287,224539432447625299519111680775),(19886533,267362440065204006029308418684)]⟩ else 
  if s.den=20359241639060948160758140908024157934171513158516915656035039663802059568905 then some ⟨1272971263,7412111545,2147483646,91817929305309304668154345061,[(607,190073860836001370912527564373),(823,131781765616582838959916128171),(98047,167278340588514087413507900176),(131071,112738224689742718871237743591),(524287,133656990479636708255852393838),(31975711,166279711051234606692272424238),(49209343,91817929305309304668154345061)]⟩ else 
  if s.den=42728530227456628550494522112835705424214548325223223817684451490612690616105 then some ⟨161385361,1884181475,1884181475,361199142902026954132297269754,[(61,665118825679268914367552699388),(607,1047561231043418855407531012193),(823,527127063691180044640192796284),(16381,1091338193686890409354769146512),(98047,527127063691180044640192796284),(524287,447914063321206998546974297607),(49209343,361199142902026954132297269754),(67108351,1267660295320767004035539524237)]⟩ else 
  if s.den=6895759275757500110464465179702473053576523022918095381400803387899517186261417838905 then some ⟨318184543,2394726991,2147483646,284193035949239412454907773186,[(61,701348254788846009613453319261),(607,647768228636765858495233352670),(16381,628889396569691819121652079515),(524287,421487697720238500472055510006),(49209343,284193035949239412454907773186),(67108351,1267660295320767004035539524237),(161385361,284193035949239412454907773186)]⟩ else none
private def state208 : State := ⟨16381,[61,383,607,823,6007,16381],0,3838898887882144167478235588971732580601692160,1920365115342482455859104547617607054452857815⟩
private def state209 : State := ⟨1048573,[61,823,6007,98047,131071,155383,1048447,1048573],0,5239010659805154882735877668895911107372233376243484183884007733613065383444480,2620706429919489536686993196018283099543530069667978657344577300949444184069615⟩
private def state210 : State := ⟨155383,[61,823,6007,8191,98047,131071,155383],0,9089361658140028419201733258851340198934009089819102653972480,4546782008928689657762115076481478604258833600635086151480795⟩
private def pick210 (s : State) : Option Offer :=
  if s.den=8833351314126883693537789880414722416335336047521196269563076512252542241428128976145 then some ⟨2096893,69130973,69130973,9844570448066410506427404325172,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(98047,9844570448066410506427404325172),(131071,162260592151167408613834878265715),(155383,9844570448066410506427404325172),(524287,40564901414425672137713545389419),(1685503,9844570448066410506427404325172),(2096893,9844570448066410506427404325172)]⟩ else 
  if s.den=20953552026796197519760506733427486937989468406589393304737717302036710239964742512315 then some ⟨16777183,240016201,240016201,2835494983281886571176706587668,[(823,2835494983281886571176706587668),(6007,13829990529885096348712592313540),(98047,2835494983281886571176706587668),(131071,10141282475904666512092000695347),(155383,2835494983281886571176706587668),(499711,10639974203868356764326386018562),(1048447,2835494983281886571176706587668),(16777183,2835494983281886571176706587668)]⟩ else none
private def state211 : State := ⟨131071,[61,823,6007,8191,19423,98047,131071],0,58496123527132963620461136660475597223227675242104094720,29261772580840179799348159557232635515203295087848002365⟩
private def pick211 (s : State) : Option Offer :=
  if s.den=15341566961090955346460848529782826776359389971722565615938755 then some ⟨524287,4159369,4159369,163622110431143985284005630388537,[(61,163622110431143985284005630388537),(823,403775690471964392167288567360666),(6007,163622110431143985284005630388537),(8191,649117583396643152748686355676436),(19423,163622110431143985284005630388537),(98047,163622110431143985284005630388537),(131071,163622110431143985284005630388537),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=7666349767693722387135297079666306151241327122159454986506371199805 then some ⟨524287,10504601,10504601,64787299759588862720892417985561,[(823,403775690471964392167288567360666),(6007,64787299759588862720892417985561),(8191,649117583396643152748686355676436),(19423,64787299759588862720892417985561),(98047,64787299759588862720892417985561),(131071,162260592151167408613834878265715),(499711,64787299759588862720892417985561),(524287,649039583206376793321535588270083)]⟩ else none
private def state212 : State := ⟨131071,[61,383,823,6007,8191,19423,131071],0,596607003989198796716517793942513842436639964528640,298446383681705506536132258582441436405023051065795⟩
private def pick212 (s : State) : Option Offer :=
  if s.den=6372710057867993068339587362082048845101404354737679039801565448645 then some ⟨524287,4181859,4181859,162742152196398043771143220004199,[(61,162742152196398043771143220004199),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(6007,162742152196398043771143220004199),(131071,162742152196398043771143220004199),(155383,162742152196398043771143220004199),(262111,162742152196398043771143220004199),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=12149483675722395031772964661129760713722307997414531746696170980645 then some ⟨524287,3515211,3515211,193605656628258425149087555445047,[(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(6007,193605656628258425149087555445047),(8191,649117583396643152748686355676436),(131071,193605656628258425149087555445047),(155383,193605656628258425149087555445047),(499711,193605656628258425149087555445047),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=3340708439245617194278046826538013727627903292244940843923816441054130545 then some ⟨524287,5223603,5223603,130286458186404465830720522762457,[(61,130286458186404465830720522762457),(383,433821700522497891289554474576538),(823,403775690471964392167288567360666),(6007,130286458186404465830720522762457),(131071,162260592151167408613834878265715),(155383,130286458186404465830720522762457),(524221,130286458186404465830720522762457),(524287,649039583206376793321535588270083)]⟩ else none
private def state213 : State := ⟨19423,[61,383,823,6007,8191,19423],0,4551750213540640233738081313648329486363525120,2276982579530983257441632844660080692182275645⟩
private def pick213 (s : State) : Option Offer :=
  if s.den=9088359941966977177867292277695215941728766334448524800820314761765 then some ⟨524287,4086529,4086529,166538579278864025417842187064753,[(823,403775690471964392167288567360666),(6007,166538579278864025417842187064753),(8191,649117583396643152748686355676436),(98047,166538579278864025417842187064753),(155383,166538579278864025417842187064753),(499711,166538579278864025417842187064753),(524287,649039583206376793321535588270083)]⟩ else none
private def state214 : State := ⟨4194271,[61,751,1213,13183,48991,524287,4194271],0,2000685953508190627444889698135226906005906210728416519556956160,1000801027284206573713568948836841645607247433940986607326430845⟩
private def pick214 (s : State) : Option Offer :=
  if s.den=1000801027284206573713568948836841645607247433940986607326430845 then some ⟨7287703,334460209,334460209,2034815250150958695737552489730,[(61,85119641923893259356547862563745),(751,3626934644846059859432368077798),(1213,26305941574822261477286208649675),(13183,2034815250150958695737552489730),(48991,27132087562401929202023698346338),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=6157119072848650124941455464913477640530097197864832336714201906731395 then some ⟨9471103,74492039,74492039,9136073370764853502355455928164,[(61,21279906488690295119593243647405),(1213,9136073370764853502355455928164),(13183,9136073370764853502355455928164),(48991,27132087562401929202023698346338),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277)]⟩ else 
  if s.den=39610612602714439394736240266794270445255195893315419466280485269180803647685 then some ⟨6433303,585665725,585665725,1162036132201311468119035333447,[(1213,1162036132201311468119035333447),(48991,27132087562401929202023698346338),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(6433303,1162036132201311468119035333447)]⟩ else 
  if s.den=49228574420982441571105788551070034905795574364933699681473699497263035000445 then some ⟨15990781,201004389,201004389,3385820266053379197241057332652,[(1213,3385820266053379197241057332652),(13183,3385820266053379197241057332652),(48991,27132087562401929202023698346338),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(7995391,3385820266053379197241057332652)]⟩ else 
  if s.den=58314708922214068744283393678108432821657525160989207138750887821449435378685 then some ⟨9471103,169451649,169451649,4016276842734513176243857118579,[(13183,4016276842734513176243857118579),(48991,27132087562401929202023698346338),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(9471103,4016276842734513176243857118579)]⟩ else none
private def state215 : State := ⟨13183,[61,751,1213,1531,13183],0,141682861310738124681551318873607178813440,70876007979385636760458749483539288093885⟩
private def pick215 (s : State) : Option Offer :=
  if s.den=238611436238670933211890445046789214527923311092913788195 then some ⟨6152191,81426137,81426137,8358062397604308883359519006331,[(61,91274679544929702086410115042644),(751,36137932672385085301070762812673),(1213,57247435423329712988808435714317),(13183,14513100018640751613221771485230),(48991,27132087562401929202023698346338),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=1467983130524625167267793489002851184515759043196024371509185245 then some ⟨6152191,99765357,99765357,6821653871712972739893560596025,[(61,92042883807875370158143094247797),(1213,28699360885603268499364212702822),(13183,13744895755695083541488792280077),(48991,27132087562401929202023698346338),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(6152191,13827690848212828229658459770277)]⟩ else none
private def state216 : State := ⟨4194271,[383,1213,6007,210943,499423,524287,4194271],0,38988935124111164931549423096626922877017541937653439057505084970924769280,19503384572913270183797615262521639883667410806995251800659062070139493065⟩
private def state217 : State := ⟨15607,[103,383,1213,6007,15607],0,1284009843047645666284423342732197503843696640,642309192170372432652582941088791670763355255⟩
private def pick217 (s : State) : Option Offer :=
  if s.den=44138730645560990151017809426357988719952403005539286135 then some ⟨524287,5037613,5037613,135096668569395252657706976471503,[(103,274988982836289810789512709651998),(383,433821700522497891289554474576538),(1213,135096668569395252657706976471503),(6007,274988982836289810789512709651998),(15607,135096668569395252657706976471503),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state218 : State := ⟨16381,[103,383,751,1213,15607,16381],0,28681066352567094615703245482628751179971580395520,14347090625776436637379481246042498863779276384515⟩
private def state219 : State := ⟨8191,[103,383,751,1213,1951,8191],0,112171135502977847602073836879527983185920,56118234681518969372421980964310060287545⟩
private def state220 : State := ⟨1213,[61,103,383,751,1213],0,7014736457135425480206213583994880,3511638530739722478742997916310745⟩
private def state221 : State := ⟨3061,[103,607,751,1951,3061],0,52909838696882424313969543117212808642560,26469442508115281495614747349861503002965⟩
private def pick221 (s : State) : Option Offer :=
  if s.den=54146555898199245996649222622190930017006069412605 then some ⟨210943,1601381,524286,424986142486939040070257618183017,[(103,742789446689888218537283622726120),(607,617888275989935933697672801468121),(751,549887313186891324909868439441016),(3061,424986142486939040070257618183017),(15607,1362704754379816922215579639790671),(131071,424986142486939040070257618183017)]⟩ else none
private def state222 : State := ⟨13183,[607,1531,1951,6007,8191,13183],0,11212393040021084971948367049042864900418956165120,5609062442261669786136144010492908715540536302615⟩
private def pick222 (s : State) : Option Offer :=
  if s.den=36017469076303959592509028193582092030131776529579002129015 then some ⟨131071,8342605,524286,81577005484722928500959737979149,[(607,81577005484722928500959737979149),(1951,2725245804769535118196540267587422),(6007,81577005484722928500959737979149),(8191,2596485192636209709384415760037910),(13183,81577005484722928500959737979149),(48991,81577005484722928500959737979149),(131071,162260592151167408613834878265715)]⟩ else none
private def state223 : State := ⟨16381,[103,607,1531,6007,15607,16381],0,217452946509072319620390684887115798040165155424174080,108776696008754157479316331926348089054410185798159635⟩
private def pick223 (s : State) : Option Offer :=
  if s.den=56983506315190047543474166606959822698608619568911805995738203754959085 then some ⟨16777183,123384363,123384363,5515810247704378284359657591810,[(1531,5515810247704378284359657591810),(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(499423,10646109909806177994078685600385),(524287,5515810247704378284359657591810),(2000671,10630257846967227196231970538377)]⟩ else 
  if s.den=89305559617596444693777829654129356397824652202320407426388043449935245 then some ⟨7292497,81770867,81770867,8322826439419762137617413483748,[(103,16573121492853041929254574373589),(607,11129547574238189852005654267799),(6007,17800449277990079839937070227069),(16381,23092846448102001335012233761324),(499423,10646109909806177994078685600385),(524287,40564901414425672137713545389419),(3135487,8322826439419762137617413483748)]⟩ else 
  if s.den=956022713431599107415566548937454019062110655885014480050997064488235726557555 then some ⟨16777183,320404657,320404657,2124078782793337884994440685872,[(1531,2124078782793337884994440685872),(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(499423,10646109909806177994078685600385),(2000671,10630257846967227196231970538377),(16777183,2124078782793337884994440685872)]⟩ else none
private def state224 : State := ⟨155383,[103,1531,6007,8191,15607,131071,155383],0,5251136020858752049502997460529887613666676484410005951222906880,2626768975745980903046172075168588484155226077103136755489887065⟩
private def pick224 (s : State) : Option Offer :=
  if s.den=2626768975745980903046172075168588484155226077103136755489887065 then some ⟨47788633,219279681,219279681,3103637923670077424669133912429,[(103,12602662744748058438030096460060),(1531,3391855561554209250349261680791),(6007,13829990529885096348712592313540),(8191,3391855561554209250349261680791),(15607,3103637923670077424669133912429),(131071,10141282475904666512092000695347),(155383,3103637923670077424669133912429)]⟩ else none
private def state225 : State := ⟨2096893,[103,6007,15607,19423,131071,195967,2096893],0,14559803166562823380220566187731573430677735537796995833866064932801473413120,7283230781942500153596844901472287072926760154408792964494771918218659083635⟩
private def state226 : State := ⟨262111,[103,1531,6007,15607,19423,131071,262111],0,8857963269701701701586583370066479831857848341410154712756387840,4431019114071390052182897799595283243150218893286783484153413105⟩
private def pick226 (s : State) : Option Offer :=
  if s.den=29102724942408772247748164087264048233206011969083340826668847866580123426258741455 then some ⟨16004551,959852281,959852281,709030699112207378217137575218,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,1638400958249656270356485126484),(262111,709030699112207378217137575218),(499423,10646109909806177994078685600385),(3135487,6782885196618253800797699213661),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=30551617270091020989131741439259717826457492741092816133801867838336827039969958895 then some ⟨16004551,750016861,750016861,907399245577596324100171415832,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(15607,907399245577596324100171415832),(19423,1539216685016961797414968206177),(262111,907399245577596324100171415832),(524287,40564901414425672137713545389419),(3135487,6782885196618253800797699213661),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=465776045579753258286470127290985910414805512065804751510803735791922780961852766812361705 then some ⟨16004551,1181157493,1181157493,576184579850840371315960669154,[(6007,13829990529885096348712592313540),(262111,576184579850840371315960669154),(499423,10646109909806177994078685600385),(3135487,6782885196618253800797699213661),(4194271,20282570392060316055143472046468),(16004551,576184579850840371315960669154)]⟩ else none
private def state227 : State := ⟨63926143,[103,1531,19423,1048573,2096893,33554167,49209343,63926143],0,9031042890699316943131553377760383592066214237250584131454512748827642357462064622035707157969456641507070263710187520,4517586163128055385253438913615447181373298099870222632552776329449487428649452742440465586887770322137293178496456545⟩
private def state228 : State := ⟨63926143,[1531,6007,19423,1048573,2096893,33554167,54001663,63926143],0,9910543488511719209109905088429573603945477651399342532803087737684670953952044279750188377781697716133611982416773120,4957537546370092215207818925852098661077851033039236194193607849170191027436889212922347290558433014589516993904277345⟩
private def state229 : State := ⟨4194271,[103,1531,6007,19423,499423,1048573,2096893,4194271],0,85558930244674102812358215811213037129542226278596402022103950693351893872064413455953942282240,42799028805817275442692701656982054563978738589734574309368467867022354962537068770536688208615⟩
private def state230 : State := ⟨1237441,[1531,19423,131071,499423,524287,1048447,1237441],0,11480427097020275348689727215190506331761498615038340110656556879085710519765565440,5742843577109954179296071218857224086005191043743709962079932493983252788930759985⟩
private def pick230 (s : State) : Option Offer :=
  if s.den=37757937354474948804633239160459672405390044361062458018548626040234408665335576966808756031635 then some ⟨16777183,271762255,271762255,2504265111583935476715665370320,[(19423,2504265111583935476715665370320),(131071,10141282475904666512092000695347),(499423,10646109909806177994078685600385),(524287,2504265111583935476715665370320),(1237441,4296699438822208269495056695214),(2096893,2504265111583935476715665370320),(3135487,6782885196618253800797699213661)]⟩ else none
private def state231 : State := ⟨524287,[103,1531,6007,8191,19423,131071,499423,524287],0,8848839076566344006266183040946153744374796976704920639410032963747840,4426454500536558596918056941939107412407108597644806759225081129079055⟩
private def pick231 (s : State) : Option Offer :=
  if s.den=10204163919264462273108414229071525078846535807947215215556760129954014645819754796611065 then some ⟨4194271,261574013,261574013,2601805607661327300608983717598,[(103,28247259607181144839643695161591),(1531,2601805607661327300608983717598),(6007,17800449277990079839937070227069),(19423,14275943721989430210998104505600),(131071,10141282475904666512092000695347),(499423,10646109909806177994078685600385),(1048573,2601805607661327300608983717598),(2096893,2601805607661327300608983717598)]⟩ else 
  if s.den=63997446905142795329080792887546332272865617427551663913017406804718372704005624582715364542285 then some ⟨16004551,1064836825,1064836825,639125843381568745921938992732,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,1673353386114975586504084417727),(499423,10646109909806177994078685600385),(1048447,639125843381568745921938992732),(1048573,639125843381568745921938992732),(3135487,6782885196618253800797699213661),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1024250402863150030126835332889172539724023690265739410230746651093862236578265922920921770300591939035 then some ⟨16004551,1325930785,1325930785,513273197621606565931531045087,[(6007,13829990529885096348712592313540),(499423,10646109909806177994078685600385),(1048447,513273197621606565931531045087),(1048573,513273197621606565931531045087),(3135487,6782885196618253800797699213661),(4194271,20282570392060316055143472046468),(16004551,513273197621606565931531045087)]⟩ else none
private def state232 : State := ⟨524287,[103,1531,6007,8191,15607,19423,131071,524287],0,17718089392112401499059282375188524669168476037805393091661660160,8863137061241790219749705043498411992253277477498646957038584785⟩
private def state233 : State := ⟨131071,[103,1531,6007,8191,15607,19423,131071],0,33794573578095248220556797743203210199677421641932283576320,16905124600155621290914527813007783889841398847384442027055⟩
private def pick233 (s : State) : Option Offer :=
  if s.den=16905124600155621290914527813007783889841398847384442027055 then some ⟨524287,5454679,5454679,124767146488707571412863931106402,[(103,274988982836289810789512709651998),(1531,217052391189715701784906459433574),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(15607,124767146488707571412863931106402),(19423,124767146488707571412863931106402),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=14568146135739282863611444294841496906924480762534055135853117688026472239345 then some ⟨4194271,236247569,236247569,2880726928630858956803696104334,[(103,28279689519953059645641220945303),(6007,17456668131476718571747306272910),(15607,2880726928630858956803696104334),(19423,14243513809217515405000578721888),(195967,3568289221657581493183224012653),(1048447,2880726928630858956803696104334),(4194271,20282570392060316055143472046468)]⟩ else none
private def state234 : State := ⟨524287,[103,1531,6007,155383,262111,499423,524287],0,2749600336596791179882232085188277163972146219978356379468217629800147189760,1375428886646492350948602190424150336005386178762084357677548558411691648665⟩
private def state235 : State := ⟨262111,[103,1531,6007,15607,155383,262111],0,10500990026087411630243909228320388047740172627881435240836628480,5252916686389474410650221702699406399359205791483854385166892665⟩
private def state236 : State := ⟨155383,[103,1531,6007,8191,15607,155383],0,40062988440389648815177898105849362286885654330520675287040,20040809757657917487820891540986095201495571690939542351015⟩
private def pick236 (s : State) : Option Offer :=
  if s.den=10008841331598790125519973116073898623816522900604099059570964345 then some ⟨524287,5525559,5525559,123166675777396807621952677523403,[(103,274988982836289810789512709651998),(1531,217052391189715701784906459433574),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(155383,123166675777396807621952677523403),(499423,123166675777396807621952677523403)]⟩ else 
  if s.den=11016175244436389720936048954827944778534044426725167639003500378423335 then some ⟨1048573,7298615,7298615,93245736874992985234424505863584,[(103,274988982836289810789512709651998),(1531,217052391189715701784906459433574),(6007,274988982836289810789512709651998),(15607,93245736874992985234424505863584),(155383,93245736874992985234424505863584),(524287,93245736874992985234424505863584),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=11551263924584398478851075660710802540261778566664489206732817402304491650955 then some ⟨1048573,18096041,18096041,37608487615709807848398951730025,[(103,274988982836289810789512709651998),(1531,217052391189715701784906459433574),(6007,274988982836289810789512709651998),(15607,37608487615709807848398951730025),(155383,37608487615709807848398951730025),(1048447,324558791698321576374343177838218),(1048573,37608487615709807848398951730025)]⟩ else none
private def state237 : State := ⟨195967,[103,6007,8191,15607,19423,195967],0,50526847800843579126633259125824330874713020052537427886080,25275206205176558029744545108618202238027858244198846050735⟩
private def pick237 (s : State) : Option Offer :=
  if s.den=13251462035693402079740678321362111396768911715276280399401700945 then some ⟨524287,9973649,9973649,68236282813028303575426527930103,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(15607,68236282813028303575426527930103),(19423,68236282813028303575426527930103),(195967,68236282813028303575426527930103),(524287,649039583206376793321535588270083)]⟩ else none
private def state238 : State := ⟨19423,[103,1531,6007,8191,15607,19423],0,257832134842645631565527326532006913754863141189058560,128976849189795006453864911483148704822892927095882705⟩
private def pick238 (s : State) : Option Offer :=
  if s.den=7123845791263386104551622292524365686501153641255414792068545205356815 then some ⟨524287,12905525,12905525,52734370267143485207052732443162,[(1531,217052391189715701784906459433574),(6007,52734370267143485207052732443162),(8191,649117583396643152748686355676436),(19423,52734370267143485207052732443162),(210943,52734370267143485207052732443162),(499423,52734370267143485207052732443162),(524287,649039583206376793321535588270083)]⟩ else none
private def state239 : State := ⟨1022698591,[103,6007,131071,155383,1048573,100335583,1022698591],0,974876764972524209705580988697258641571245260458015210983572062739803637184879954867644678914703360,487661262679315056436388665175943874780005474354582147848277679909360067451075383749591013230149095⟩
private def state240 : State := ⟨2147483647,[103,1951,6007,16381,131071,155383,100335583,2147477503,2147483647],0,4396029015021317011857928454350625815917496076186047574858342323668951987297183381384212495930127937815183360,2199019545204019967647745214914280995007678303338369234895425640902858521956086321661387245425152713638292345⟩
private def pick240 (s : State) : Option Offer :=
  if s.den=462291452543075330001770123534093966612438589893888212682875261796980484270423019451977742663706783404995801910760790023867079323820170645 then some ⟨68718952447,1168724009041,1168724009041,582314326202912838040644538,[(16381,582314326202912838040644538),(131071,618974742046327996080654355),(155383,582314326202912838040644538),(100335583,3311955629434707125739445759),(2147477503,582314326202912838040644538),(2147483647,582314326202912838040644538),(4091543551,5197952231911493096301978306),(10137124861,8391984206450883915718631972)]⟩ else 
  if s.den=485183143794521117887778167416716570954656954052780620151451718145326810933876181890455523188349698096463213398181330502535463138908367895 then some ⟨16366174207,450100154709,450100154709,1512029548805370941561022478,[(1951,2598976115300689578687784926),(155383,1512029548805370941561022478),(100335583,3311955629434707125739445759),(2147477503,1512029548805370941561022478),(2147483647,1512029548805370941561022478),(4294148101,4952704804921724337324741175),(10137124861,8391984206450883915718631972)]⟩ else 
  if s.den=1849165810511262482302484835539489131417731697827112810646898911676796293778217303871982519469665406373130874239880370623374138936527887765 then some ⟨16366174207,317768471457,317768471457,2141699995350136637853340621,[(16381,16711119527593993326425703866),(131071,9903595873011468038156846017),(155383,16711119527593993326425703866),(100335583,3311955629434707125739445759),(2147477503,2141699995350136637853340621),(2147483647,2141699995350136637853340621),(10137124861,8391984206450883915718631972),(16366174207,20791808924787541972677362533)]⟩ else 
  if s.den=31768184343962150821530473544964718874869773137625838863288327406659377666766230962294614498209669561559235253740202467242273819102375220933180318315 then some ⟨68718952447,4452798072169,4452798072169,152839792600423808748288910,[(16381,152839792600423808748288910),(155383,152839792600423808748288910),(100335583,3311955629434707125739445759),(2147477503,152839792600423808748288910),(2147483647,152839792600423808748288910),(4091543551,5197952231911493096301978306),(10137124861,8391984206450883915718631972),(68718952447,152839792600423808748288910)]⟩ else none
private def state241 : State := ⟨100335583,[103,1951,6007,16381,131071,155383,1048573,100335583],0,953239568919367603574036199217979016804244569115447859131864398557618858230402213037998080,476837718337401186892207877478090585127251313827792442757240172935136142620416872902087545⟩
private def pick241 (s : State) : Option Offer :=
  if s.den=476837718337401186892207877478090585127251313827792442757240172935136142620416872902087545 then some ⟨4091543551,51943900957,51943900957,13101918055889937941511488449,[(103,67135873656574150841301683924),(1951,41583617849575083945354725065),(6007,67135873656574150841301683924),(16381,81047877631900038580431513490),(131071,77438676160195983195517298073),(155383,133664477081132059220400072584),(1048573,13101918055889937941511488449),(100335583,13101918055889937941511488449)]⟩ else none
private def state242 : State := ⟨3995647,[103,1531,6007,16381,131071,155383,1048573,3995647],0,12106794128816918208723874509766432559213143035730355266179022221068437366002155520,6056165449787292758554223966415151774019827677849380604093255486220469411737851815⟩
private def state243 : State := ⟨23895847,[103,6007,16381,155383,1048573,4194271,23895847],0,303683344737280807585759436179543950186745776031280338485989975196769903346610014194237440,151911109195135796278224511752830195185201153598288084448609238361029906492911585938110865⟩
private def state244 : State := ⟨49209343,[103,1531,1951,155383,1048573,33548287,33554167,49209343],0,703984244936891221121472697543410733442308450197401240200188922554800141534854467999255765309667021946880,352153074196498679453299088789732851152571214883557450708227800113710074933254905089891305980593133516865⟩
private def pick244 (s : State) : Option Offer :=
  if s.den=45088126977215558554522705732954920329434486667204274383881314950188736646733577326833141486987076380373718742215 then some ⟨1529334271,50539178137,2147483646,13466082333136159185000899828,[(1531,211965090699263481226495689638),(1951,166334471459280184596043029987),(1048573,316913557049165736464488099147),(33548287,13466082333136159185000899828),(33554167,13466082333136159185000899828),(49209343,13466082333136159185000899828),(128035591,41526828144125332942518979495)]⟩ else none
private def state245 : State := ⟨33548287,[103,1531,1951,6007,155383,1048573,4194271,33548287],0,426352574307033626501124474162580886416862087383586044080355535112798398583897779223920640,213273774717705327520527218420791715411433060047900849288254125471561686790485449236300665⟩
private def state246 : State := ⟨4194271,[103,1531,1951,6007,16381,155383,1048573,4194271],0,12708623888856374027226798403619907114689789457619597282590263178639649170291425280,6357218021823448914709928957648171884645945113319820153209435863940286631936988295⟩
private def state247 : State := ⟨1237441,[1531,1951,16381,131071,155383,524287,1237441],0,3575754576573353073242691246972156537378913975068706366053566598625540177920,1788695641884171863035551639617873372705964388135917608028548945227055685965⟩
private def pick247 (s : State) : Option Offer :=
  if s.den=5608431932084476382313752703850526927765706161463123893044610846623145151619339955 then some ⟨16777183,458411145,458411145,1484616465513457197744939676071,[(1951,5912045593879530291621323758001),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(155383,1484616465513457197744939676071),(524287,1484616465513457197744939676071),(1237441,4296699438822208269495056695214),(3135487,6782885196618253800797699213661)]⟩ else 
  if s.den=7502274258581167404145986211051697368812817960191223281743510013046428079028106515 then some ⟨16777183,909192421,909192421,748537623194592079564584508194,[(1531,11474457301588363663971579973138),(1951,17006004693432734435118496806883),(16381,20286125313283573620623992977273),(155383,748537623194592079564584508194),(524287,748537623194592079564584508194),(1237441,4296699438822208269495056695214),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=94093688867624831725255792529245094913553033395094377305281863337581438244280412764246765 then some ⟨33548287,2216305417,2147483646,307071727850167920663774299147,[(1951,6487988892603770166976840958294),(16381,4159367197806712889563286992818),(131071,10141282475904666512092000695347),(155383,307071727850167920663774299147),(1237441,4296699438822208269495056695214),(3135487,6782885196618253800797699213661),(16777183,307071727850167920663774299147)]⟩ else none
private def state248 : State := ⟨524287,[103,1531,1951,6007,16381,131071,155383,524287],0,2889634081090954625140161112175080963292755519102072150495592196341760,1445479535496376686270740697631542330265414179856589209528817087220365⟩
private def pick248 (s : State) : Option Offer :=
  if s.den=1515690812974042191052969385537599235873396142814763317203260319597919789145 then some ⟨4194271,242104157,242104157,2811041091879628183859516360405,[(103,16573121492853041929254574373589),(1531,12983912520847742377339764582435),(1951,15496549474173355721750312197586),(6007,17800449277990079839937070227069),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(155383,2811041091879628183859516360405),(1048573,2811041091879628183859516360405)]⟩ else 
  if s.den=75955731853225803572025773134839284744416717634662278275025792758850302505466683020948435 then some ⟨4194271,83947129,83947129,8107063838262734713973949184892,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(16381,20286125313283573620623992977273),(155383,8107063838262734713973949184892),(524287,40564901414425672137713545389419),(3135487,8107063838262734713973949184892),(3995647,8107063838262734713973949184892),(4194271,20282570392060316055143472046468)]⟩ else none
private def state249 : State := ⟨195967,[103,1951,6007,16381,19423,131071,195967],0,6951072150647516814520276340118800934174457104407456107242455040,3477140986532246403483065224675665950633673342168627131394691355⟩
private def pick249 (s : State) : Option Offer :=
  if s.den=3642036449133354373224019419528017908589598473004486522436328885480147223035 then some ⟨16004551,255789941,255789941,2660639160325217506996294333809,[(103,16971924581442813559896188770380),(6007,17401646189400308209295455830278),(16381,20286125313283573620623992977273),(19423,2660639160325217506996294333809),(195967,3458245337504760768279523127391),(249727,5322724481440967050149101218232),(4194271,20282570392060316055143472046468)]⟩ else none
private def state250 : State := ⟨131071,[103,1531,1951,6007,16381,19423,131071],0,35470444922882903405251246836824384257503557235913292513280,17743502663878338717656877049072884468475168483309062910565⟩
private def state251 : State := ⟨19423,[103,1531,1951,6007,16381,19423],0,270618018515647151224145865149111818370846231353098240,135373215004679438759579747229157361036958354504879515⟩
private def pick251 (s : State) : Option Offer :=
  if s.den=2754043746983723788880326404753394507634725354144291670377146010485005 then some ⟨524287,14666465,14666465,46402778981975338087722516288932,[(103,274988982836289810789512709651998),(1531,217052391189715701784906459433574),(6007,274988982836289810789512709651998),(16381,46402778981975338087722516288932),(155383,46402778981975338087722516288932),(249727,46402778981975338087722516288932),(524287,649039583206376793321535588270083)]⟩ else none
private def state252 : State := ⟨6007,[103,607,1531,1951,6007],0,103815255026410713676789358278319580119040,51944443366954752023573272567990215138455⟩
private def pick252 (s : State) : Option Offer :=
  if s.den=6969737682370356729628777595075805026873209828805 then some ⟨48991,931073,131070,730946696813114467852412447642169,[(103,3226312132443405897956543575312344),(607,730946696813114467852412447642169),(1531,3472871487104277920285912938282848),(1951,2725245804769535118196540267587422),(6007,730946696813114467852412447642169),(16381,730946696813114467852412447642169)]⟩ else 
  if s.den=404863511158918892880200927690839892226459113945946665 then some ⟨131071,552797,524286,1231129571690651228076037342575189,[(103,3226312132443405897956543575312344),(1951,2725245804769535118196540267587422),(6007,1231129571690651228076037342575189),(8191,2596485192636209709384415760037910),(19423,4379945771336943319861690638964208),(48991,1231129571690651228076037342575189)]⟩ else 
  if s.den=1083175792923407528090890485872222969811071881039561865 then some ⟨131071,509419,509419,1335962604146835761773214612850201,[(103,3226312132443405897956543575312344),(1531,3472871487104277920285912938282848),(1951,2725245804769535118196540267587422),(6007,1335962604146835761773214612850201),(8191,2596485192636209709384415760037910),(19423,4379945771336943319861690638964208),(131071,1335962604146835761773214612850201)]⟩ else 
  if s.den=42640115290440407901106607222728947152716880550492261717935 then some ⟨131071,955633,524286,712161189328829087031056079963267,[(103,3226312132443405897956543575312344),(607,712161189328829087031056079963267),(6007,712161189328829087031056079963267),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(48991,712161189328829087031056079963267),(131071,712161189328829087031056079963267)]⟩ else 
  if s.den=53065865271110658208700815793366075514014222524009175328215 then some ⟨131071,1432593,524286,475057977975514976637990842384081,[(103,3226312132443405897956543575312344),(1951,2725245804769535118196540267587422),(6007,475057977975514976637990842384081),(8191,2596485192636209709384415760037910),(19423,4379945771336943319861690638964208),(48991,475057977975514976637990842384081),(131071,475057977975514976637990842384081)]⟩ else none
private def state253 : State := ⟨13183,[607,751,1531,1951,8191,13183],0,1866243848205906286942138323742154610589040640,933754360289940034315988681620261147917518945⟩
private def state254 : State := ⟨33554167,[607,16381,1237441,1566847,7995391,33554167],0,468374871723956246797782557058350764388958671746693729672664295012980189175287122468807020380160,234294520410426787547172664182929585164855116129469003169038697220490841834499141935130455620745⟩
private def state255 : State := ⟨4194271,[61,607,16381,1237441,1566847,4194271],0,1745851704381293647253206973726987500845453853145652171048890076853684399358607360,873325141527386464036124669362928719285586204913717360858240495170913267500531585⟩
private def state256 : State := ⟨1566847,[61,607,16381,131071,1237441,1566847],0,416246658390608345680300889815202137783494693035085032885060882282714234880,208218577561484812029581462276264151573798213065802701079219844204371455135⟩
private def state257 : State := ⟨131071,[61,103,607,6007,12241,16381,131071],0,214683684446427751512973993174518999988224764047839293268295680,107391122915324020594652024087477946067075868196061826295337505⟩
private def pick257 (s : State) : Option Offer :=
  if s.den=705750934006054805066362492727272426956587186713319956958142242879388405185 then some ⟨4194271,36899499,36899499,18443739136996871608656508178161,[(61,85119641923893259356547862563745),(103,25026851116170814417154787682750),(607,43728522351020825829241234225361),(6007,49595455316142368628013074157330),(16381,20286125313283573620623992977273),(1566847,18443739136996871608656508178161),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1379442791535127386081849892068334937434370345287743944212934061161737552157283455 then some ⟨7995391,79667609,79667609,8542552517697335775782466558819,[(61,22969692073219197128837488882487),(607,12929196197905878680332426040416),(12241,8542552517697335775782466558819),(16381,22982983408963214515929707223788),(2474881,8542552517697335775782466558819),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=11289295620368090776510968102409125686882540896151432499600868671363060961331159727066785 then some ⟨7995391,182482149,182482149,3729486624151258361861735938147,[(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(1566847,3729486624151258361861735938147),(2000671,10630257846967227196231970538377),(4194271,20282570392060316055143472046468),(7995391,42559820961946629678273931281873)]⟩ else none
private def state258 : State := ⟨524287,[61,607,6007,16381,210943,391711,524287],0,70956646943895945726090912463919924935957810166127363688080962786332508160,35494555810231175387284033852748051085378925251276798742665564386605947905⟩
private def pick258 (s : State) : Option Offer :=
  if s.den=35494555810231175387284033852748051085378925251276798742665564386605947905 then some ⟨16777183,256377257,256377257,2654544095702985569140203473133,[(61,24441694178717784680498054653909),(607,11457194092407291128671860268995),(6007,13829990529885096348712592313540),(16381,25926987619960389619250838766631),(210943,2654544095702985569140203473133),(391711,2654544095702985569140203473133),(524287,2654544095702985569140203473133)]⟩ else 
  if s.den=595498658331961701777560108925749105952750853283991836159870081512370736890651615 then some ⟨18957823,976353265,976353265,697047634538178071158239241269,[(61,21279906488690295119593243647405),(607,7502859210710886099387522565601),(6007,13829990529885096348712592313540),(16381,26719534811629305087630365463522),(210943,697047634538178071158239241269),(391711,1855788646251300109802521588912),(16777183,697047634538178071158239241269)]⟩ else none
private def state259 : State := ⟨210943,[61,607,6007,12241,16381,210943],0,345506554655969662591192520265241515606049229639491362603663360,172833087724418024401261010575068934983537051406351289180805665⟩
private def state260 : State := ⟨783421,[103,607,6007,16381,499711,524287,783421],0,131686558989783760200006263467295285492188517006370396987567751677966810045480960,65873501033766553853595435756803088210752368420916875190620175946652431712589885⟩
private def pick260 (s : State) : Option Offer :=
  if s.den=866104350693466517795246636813873282167994176184707971110221849573102016096817716913060535654729985 then some ⟨33548287,489409125,489409125,1390584480503662302836607745848,[(6007,13829990529885096348712592313540),(16381,1390584480503662302836607745848),(499711,10639974203868356764326386018562),(1048573,1390584480503662302836607745848),(2000671,10630257846967227196231970538377),(6267367,3393394410227740709247552806858)]⟩ else none
private def state261 : State := ⟨499711,[103,607,6007,16381,391711,499711],0,320609043719664096964978387354813023620414839078571296245459305103360,160378610966753816623877643804441245390907708652266170023032726752255⟩
private def state262 : State := ⟨1000333,[61,6007,16381,524287,783421,1000333],0,131850749794580990039095491352340232661227269295242857562416805684468666068013898792960,65955568304018330717754298601636177324235425302778553261374086277034183781344559546385⟩
private def state263 : State := ⟨16381,[61,103,607,6007,12241,16381],0,1637906528064176570991317696949150085359380829222406717440,819335496908729014005020363676770193765790054215362866655⟩
private def pick263 (s : State) : Option Offer :=
  if s.den=429566949667786808565650111411002814578884770154409951269949985 then some ⟨524287,4752909,4752909,143189094056266788808022458427784,[(61,143189094056266788808022458427784),(103,288436538434011370841602338508595),(607,170084205251709908912201716140977),(6007,261541427238568250737423080795402),(12241,434353302010457266972471586144099),(16381,143189094056266788808022458427784),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=214659329985439413895149582823303627476029087378630351159057976954335 then some ⟨524287,38757121,38757121,17559733960679817443786632522667,[(103,329424527327128521685089860209644),(607,184635332688160798804621976975317),(6007,220553438345451099893935559094352),(12241,434353302010457266972471586144099),(16381,20286125313283573620623992977273),(499711,17559733960679817443786632522667),(524287,649039583206376793321535588270083)]⟩ else none
private def state264 : State := ⟨15990781,[103,6007,19423,97927,131071,1048447,15990781],0,3341442809729029155813207272303785022542874834372270372069336475752217602136632312463360,1671485437582751155249093572882207148274716350297597001047716167685878501194346235606585⟩
private def state265 : State := ⟨7995391,[103,6007,19423,97927,131071,1048447,7995391],0,208960563012429858390490675959673830994811562959977215127398802369528744881684480,104528067614880796331904837723823942575082252098730950104795767491649000833314285⟩
private def state266 : State := ⟨131071,[61,103,6007,8191,19423,97927,131071],0,24927439613693379656791401181944549979097161155535239029930097377280,12469433786685618191195656506937617801750087916265472410900405860205⟩
private def pick266 (s : State) : Option Offer :=
  if s.den=13073540445349176335704512477729224571391474425544785752791297822914351635 then some ⟨16004551,873487489,873487489,779135067659654741691153420589,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,1603348773975932588619477203799),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(1048447,779135067659654741691153420589)]⟩ else 
  if s.den=52300184517915674496404397413009749154964142994642699234339656187687885555 then some ⟨4194271,37396579,37396579,18198582652222732109446407246597,[(61,85119641923893259356547862563745),(103,54535418310499068024830917228313),(6007,24892559491628448636989395558207),(8191,46298218582756777758790340964443),(19423,21261601664585287525320899833596),(97927,18198582652222732109446407246597),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=209236144808153605472775990879953738843287993408827226364621718363021709374290885 then some ⟨16004551,1038947641,1038947641,655052003570483035464873070407,[(61,21279906488690295119593243647405),(6007,13829990529885096348712592313540),(97927,13573662511942927488648356049027),(131071,10141282475904666512092000695347),(1048447,655052003570483035464873070407),(16004551,655052003570483035464873070407)]⟩ else none
private def state267 : State := ⟨155383,[61,103,6007,8191,97927,155383],0,29551126685593659245230675363580871230713144599851132060445085532160,14782354831172199887103590382445299623023658251581798411722942250965⟩
private def pick267 (s : State) : Option Offer :=
  if s.den=52309044283532391574173607117161367965367649339484315881302978741038721095398765 then some ⟨11725663,188625021,188625021,3608029996412177613100168799258,[(61,21279906488690295119593243647405),(6007,13829990529885096348712592313540),(97927,13573662511942927488648356049027),(155383,3608029996412177613100168799258),(524287,40564901414425672137713545389419),(6749383,12604203211061724994903223092207)]⟩ else 
  if s.den=61965851083448121376520415389390103803264508062450870522316914671947394494824405 then some ⟨15990781,99341277,99341277,6850774968816607087975617777327,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(8191,6850774968816607087975617777327),(97927,13573662511942927488648356049027),(155383,6850774968816607087975617777327),(524287,40564901414425672137713545389419),(7995391,6850774968816607087975617777327)]⟩ else 
  if s.den=990882354154031633793356504520766873485269833499386193781725395114797628887342693810305 then some ⟨15990781,720357481,720357481,944759722488225157929260423498,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(8191,944759722488225157929260423498),(97927,13573662511942927488648356049027),(155383,2657717021657325619098366379472),(524287,40564901414425672137713545389419),(15990781,944759722488225157929260423498)]⟩ else none
private def state268 : State := ⟨210943,[61,6007,8191,19423,97927,210943],0,40117598128287782885148661277192010122609493734689525313793750466560,20068052973310834266202175695180031524552103785893046873622420774765⟩
private def state269 : State := ⟨1048573,[61,103,6007,19423,97927,524221,1048573],0,14366100371048392827642182758557826878131168521955911488947348043842205624316534456320,7186336389288169233777813637217282479741097070358562842550745772375886547972956055755⟩
private def pick269 (s : State) : Option Offer :=
  if s.den=7186336389288169233777813637217282479741097070358562842550745772375886547972956055755 then some ⟨16004551,291838805,291838805,2331988488788791904924189964606,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,2331988488788791904924189964606),(97927,13573662511942927488648356049027),(524221,2331988488788791904924189964606),(1048573,2331988488788791904924189964606)]⟩ else none
private def state270 : State := ⟨262111,[61,103,6007,19423,97927,262111],0,49848793426699822453315031025709914277047081793210239964393903226880,24935918389742613314253227050147827815722145202373211763803711579405⟩
private def pick270 (s : State) : Option Offer :=
  if s.den=6850338585115018925186791506764294916140145774636933271680981343097141554371369791705 then some ⟨49209343,470135061,470135061,1447594085823513866639163963276,[(103,12602662744748058438030096460060),(6007,1458261838892493506963227302098),(19423,1458261838892493506963227302098),(97927,13573662511942927488648356049027),(262111,1447594085823513866639163963276),(499711,10639974203868356764326386018562),(1048573,1447594085823513866639163963276)]⟩ else 
  if s.den=337100661101059660741008162325851008681496669494109549834261597489067921068613885459849899815 then some ⟨49209343,542061977,542061977,1255510924430467711862308347932,[(103,12602662744748058438030096460060),(19423,1255510924430467711862308347932),(97927,13573662511942927488648356049027),(262111,1255510924430467711862308347932),(499711,10639974203868356764326386018562),(1048573,1255510924430467711862308347932),(49209343,1255510924430467711862308347932)]⟩ else none
private def state271 : State := ⟨262111,[61,103,6007,12241,131071,155383,262111],0,10367259976592590823855520885732189388063427716732591448236502812805038080,5186006214847796922341489207937839025786863690970552976687408377680847395⟩
private def pick271 (s : State) : Option Offer :=
  if s.den=34081296763941138648673147438848542463552025683037830118711890826108593968558334586115 then some ⟨12867583,252447965,252447965,2695861437591215785505536615689,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(155383,2695861437591215785505536615689),(262111,2695861437591215785505536615689),(1566847,2695861437591215785505536615689),(4194271,20282570392060316055143472046468)]⟩ else none
private def state272 : State := ⟨499711,[103,6007,8191,131071,155383,391711,499711],0,7742188483149236088997261474416937834613113835634456738759512991437547330600960,3872865927337960189418841894538576044438039655557007527618195780808953502194845⟩
private def pick272 (s : State) : Option Offer :=
  if s.den=16243849245921713621633955411848207884481181024152745519870697635769350214604274732995 then some ⟨19799071,1170428149,1170428149,581466478248445583930286364690,[(103,12602662744748058438030096460060),(6007,13829990529885096348712592313540),(8191,581466478248445583930286364690),(155383,2657717021657325619098366379472),(391711,848347377976858460782254278481),(499711,10639974203868356764326386018562),(4194271,20282570392060316055143472046468)]⟩ else none
private def state273 : State := ⟨16777183,[61,6007,155383,391711,4194271,6749383,16777183],0,3857924066174135971786577372057512147087750199308723970729413615410714740837807693073569021197025280,1929844182124412204616753181009911258319152447104433592484866959202096358202999066167135143857887435⟩
private def state274 : State := ⟨15990781,[103,6007,8191,155383,391711,524287,4194271,15990781],0,4355920392234953467954573273019664040868914472142843929803213818440263467068130127185445500192030720,2178956260418125854912491636430881758375954378278284716259826724408931097124686671191545783142043465⟩
private def state275 : State := ⟨7995391,[103,6007,8191,155383,391711,524287,4194271,7995391],0,272401962095096629292712093318492118826265936971865661717057603464312343640738153217612840960,136263279474475065033564754368838004746356940181863832433189268517211954633403250985148616765⟩
private def state276 : State := ⟨4194271,[61,103,6007,8191,155383,391711,524287,4194271],0,34069869506722951081411904922046613702776041121169001059242324011669764739582268538880,17042728676368055675271510094858150745392806953639144406219691884638531703252942974915⟩
private def pick276 (s : State) : Option Offer :=
  if s.den=17042728676368055675271510094858150745392806953639144406219691884638531703252942974915 then some ⟨16777183,287405829,287405829,2367957310433940179156036584295,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(8191,2367957310433940179156036584295),(155383,2657717021657325619098366379472),(391711,2367957310433940179156036584295),(524287,3005791781660808884272995895468),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=285928977822774645418218699547782554097041529144876441666574108952195535236776319578713364445 then some ⟨19799071,1097156401,1097156401,620298740655004324152641219348,[(61,21279906488690295119593243647405),(103,12602662744748058438030096460060),(6007,13829990529885096348712592313540),(8191,620298740655004324152641219348),(155383,2141462300153770881751099087159),(391711,1377908371689332245958053307560),(4194271,20282570392060316055143472046468),(16777183,620298740655004324152641219348)]⟩ else none
private def state277 : State := ⟨524287,[61,103,6007,8191,131071,155383,391711,524287],0,8122951851172969011406962858404656088774414516075495594764079204131197199319040,4063335124594489882811938020899973021627073442235645814545529338623692103646365⟩
private def pick277 (s : State) : Option Offer :=
  if s.den=519507742923174457471272513490635621393075072707100880286425632585240938681522169452461651415 then some ⟨15990781,243039669,243039669,2800220789643508471560456309145,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(8191,2800220789643508471560456309145),(131071,10141282475904666512092000695347),(155383,2800220789643508471560456309145),(391711,2800220789643508471560456309145),(524287,40564901414425672137713545389419),(15990781,2800220789643508471560456309145)]⟩ else none
private def state278 : State := ⟨200555743,[61,131071,1048447,49209343,128035591,200555743],0,100782519280381731831737691432816360968300253332813538658921766315912666740871161424779134533422557076514315886919680,50414300971935589660695984432671008139725359599729967024879790204718302939059464172062506953806677198003163064176345⟩
private def state279 : State := ⟨6267367,[61,103,6007,131071,155383,1048447,6267367],0,79757552051337351984739557678000397891384487693154295210251823856779930369177729416969584640,39897011860545810783846415016811723934644649423785164812151272752314827645441814388477819455⟩
private def state280 : State := ⟨7995391,[103,6007,131071,155383,783421,1048447,7995391],0,101748117169894324596859603830862166909234051969813214524771124090672097287773857280855900160,50897324116602910062370461472526071353654958805043185227957925042909279466627161579225544215⟩
private def state281 : State := ⟨783421,[61,103,6007,8191,131071,155383,783421],0,12137792940425166566571170151628670658836039293313783473665741840856305641717760,6071678425451975460925812191169107310644939705141824763301537402212741287750295⟩
private def pick281 (s : State) : Option Offer :=
  if s.den=6071678425451975460925812191169107310644939705141824763301537402212741287750295 then some ⟨4194271,62735793,62735793,10848109210030658685174334448336,[(61,85119641923893259356547862563745),(103,57038534988662043337950372262442),(6007,23521372761579061103218145683441),(8191,43795101904593802445670885930314),(131071,10848109210030658685174334448336),(155383,10848109210030658685174334448336),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=25265893675600312532396258011565568065859811584195762988223134104479642170246826892031082130242672428382465 then some ⟨67108351,1599123393,1599123393,425586128513271600252769996758,[(8191,425586128513271600252769996758),(155383,425586128513271600252769996758),(1237441,4296699438822208269495056695214),(6267367,3393394410227740709247552806858),(7995391,2659988498224531496395127078736),(67108351,1267660295320767004035539524237)]⟩ else none
private def state282 : State := ⟨1048447,[61,103,6007,131071,155383,391711,1048447],0,16243920559804147747176375188767709478308405591107027445486467959237948305571840,8125685972331412249711566340951642925736934673740978027917565376391163837729565⟩
private def state283 : State := ⟨63963007,[12241,131071,155383,1048447,16777183,49209343,54001663,63963007],0,30982491670559763002649855595985754473958646468564157993177805635125553854521716718633577039310694998466912678051840,15498329176749011949992717240392789072801313430195788087642798366724062230673765439186024604495002104674112215368995⟩
private def state284 : State := ⟨67108351,[103,12241,155383,1048447,16777183,49209343,63963007,67108351],0,38502220169826481876899264476083214736197604589665245300400183578594712049321297899234124470186325319933790120837120,19259912686518815778753067586308048827431760665122349022976416030305309085053510622155560162158094631015512673422115⟩
private def pick284 (s : State) : Option Offer :=
  if s.den=45449549562049208047646685702333979889284583875926630121510088834789125700902017966184310689944899872609890190967204528784701807929967707567205 then some ⟨2147483647,60789969109,60789969109,11195345939748451253432421199,[(103,24617603320981068964479264557),(12241,106043151297951917852069229067),(155383,133664477081132059220400072584),(1048447,79237910696394224121581550991),(16777183,11195345939748451253432421199),(49209343,11195345939748451253432421199),(536866807,11195345939748451253432421199),(2046816223,11195345939748451253432421199),(2147483647,11195345939748451253432421199)]⟩ else none
private def state285 : State := ⟨49209343,[103,12241,131071,155383,499711,1048447,16777183,49209343],0,8969749613724371205925687347902072403785572751049936658326002004458270959984384916286251941043896320,4486925660220241425282074003045774325430529094808491870037946479216395996619825488764453649375884195⟩
private def pick285 (s : State) : Option Offer :=
  if s.den=16260450580549062254738988678440816063674353129373560341013230904174737881255301483630450542343745330581613574896035 then some ⟨2147483647,57946655609,57946655609,11744676663206337605407760175,[(12241,106043151297951917852069229067),(155383,133664477081132059220400072584),(499711,27814652719003449764847302635),(1048447,79237910696394224121581550991),(16777183,11744676663206337605407760175),(49209343,11744676663206337605407760175),(54001663,11744676663206337605407760175),(67108351,11744676663206337605407760175)]⟩ else 
  if s.den=40255641418266307573575853508442854253851218866552660207770799825259067003631284121829481088945608403785616243932291419055554148830210707238295 then some ⟨5091590143,61587169329,61587169329,11050430491557182880161873447,[(103,25246078715009621667791492531),(131071,12307381279614288286786329395),(1048447,79237910696394224121581550991),(16777183,11050430491557182880161873447),(49209343,11050430491557182880161873447),(100278271,13255394040815629498395949737),(127926013,41562398914043197568012638705),(2147483647,11050430491557182880161873447),(5091590143,11050430491557182880161873447)]⟩ else none
private def state286 : State := ⟨16777183,[103,6007,12241,131071,155383,499711,1048447,16777183],0,182277366138519773925978109927701381343054944017338183949901913028108461677204738114091745280,91180361018439962209657503516065522870941989508140595781535764036036733849907841459384118365⟩
private def state287 : State := ⟨4194271,[103,6007,8191,155383,499711,524287,1566847,4194271],0,68100490523774157323178023329623029706566484242966415429264400866078085910184538304403210240,34065821183301968240578174216203728202948302153226780542121275957722090381691114254971783005⟩
private def pick287 (s : State) : Option Offer :=
  if s.den=34065821183301968240578174216203728202948302153226780542121275957722090381691114254971783005 then some ⟨19799071,1250830909,1250830909,544090115574428075575120933364,[(103,12602662744748058438030096460060),(6007,13829990529885096348712592313540),(8191,544090115574428075575120933364),(155383,2657717021657325619098366379472),(499711,10639974203868356764326386018562),(524287,2093858184231052832482538070003),(1566847,544090115574428075575120933364),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=571528516037533665432368054631131513343124804763979737656007854936203773476171673329570263311174915 then some ⟨33554167,1814501857,1814501857,375069736752480450576220719109,[(103,12602662744748058438030096460060),(6007,13829990529885096348712592313540),(8191,375069736752480450576220719109),(155383,2657717021657325619098366379472),(499711,10639974203868356764326386018562),(1566847,375069736752480450576220719109),(4194271,375069736752480450576220719109),(16777183,375069736752480450576220719109)]⟩ else none
private def state288 : State := ⟨524287,[103,6007,8191,12241,131071,155383,499711,524287],0,10362553394977296306031462461959571071178927953846494502723295551973921694679040,5183651361453309030968842744681529031889036807475452069593044390719136824866365⟩
private def pick288 (s : State) : Option Offer :=
  if s.den=5434783718961637493592190269133115068896964973687215296008618612316306846620665785155 then some ⟨54001663,2091942613,2091942613,325326674648066422330080053140,[(103,4316866810777131202628303956223),(6007,325326674648066422330080053140),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,2657717021657325619098366379472),(499711,10639974203868356764326386018562),(524287,1984476463767872005860017629891),(1048447,325326674648066422330080053140)]⟩ else 
  if s.den=5435436859033180610530092343318944941554982992324957202969387335909537457860598947145 then some ⟨54001663,696618285,696618285,976955024718992162151972819467,[(103,2657717021657325619098366379472),(6007,976955024718992162151972819467),(8191,976955024718992162151972819467),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,2657717021657325619098366379472),(499711,10639974203868356764326386018562),(1048573,976955024718992162151972819467)]⟩ else 
  if s.den=54818411680031688059617091796377431899273990744005866033864794117346779821010496890535737365 then some ⟨6749383,765601309,765601309,888928383274063768517863407760,[(6007,13829990529885096348712592313540),(131071,10141282475904666512092000695347),(155383,888928383274063768517863407760),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(1566847,888928383274063768517863407760),(6749383,12604203211061724994903223092207)]⟩ else 
  if s.den=267442136157198823263838393075033772083819381049160152216134644249657168108604733510056703165 then some ⟨63963007,847416705,847416705,803105166355998288854536110265,[(103,4077977564923165269366075927660),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,2657717021657325619098366379472),(499711,803105166355998288854536110265),(524287,2223365709621837939122245658453),(1048447,803105166355998288854536110265),(49209343,803105166355998288854536110265)]⟩ else 
  if s.den=267474276751006433044524725944055720027094111428485186461241199912628645735210259775497175735 then some ⟨63963007,423194579,423194579,1608160330054409621647703608377,[(103,2657717021657325619098366379472),(8191,1608160330054409621647703608377),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,2657717021657325619098366379472),(499711,1608160330054409621647703608377),(1048573,1608160330054409621647703608377),(49209343,1608160330054409621647703608377)]⟩ else 
  if s.den=293487358869253057857130118345605782090795684231860867823502667397832851735801882565570712765 then some ⟨54001663,2494596229,2147483646,272815586719095023103536173455,[(6007,272815586719095023103536173455),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,272815586719095023103536173455),(499711,10639974203868356764326386018562),(524287,272815586719095023103536173455),(1048447,272815586719095023103536173455),(54001663,272815586719095023103536173455)]⟩ else 
  if s.den=293522629519288325147980298082789966249406887522263925364175454230254640285264765321879102135 then some ⟨54001663,2491627993,2147483646,273140587500967656260694938687,[(6007,273140587500967656260694938687),(8191,273140587500967656260694938687),(12241,6786761816312516429798292440262),(131071,10141282475904666512092000695347),(155383,273140587500967656260694938687),(499711,10639974203868356764326386018562),(1048573,316913557049165736464488099147),(54001663,273140587500967656260694938687)]⟩ else 
  if s.den=17106403227117861432816657983127136689033743656783098160321685763083331191330861329736891474939817155 then some ⟨67108351,1015608333,1015608333,670105503990460983079339518243,[(103,4144477396105933922253674223671),(12241,6786761816312516429798292440262),(131071,670105503990460983079339518243),(155383,2657717021657325619098366379472),(524287,2156865878439069286234647362442),(1048447,670105503990460983079339518243),(49209343,670105503990460983079339518243),(63963007,5319987101934178382163193009281)]⟩ else 
  if s.den=17108459036144561733871966357232717628483060838958977981016676098699865455561773992491944280018035145 then some ⟨67108351,507066389,507066389,1342161004171540399469760980083,[(103,2657717021657325619098366379472),(8191,1342161004171540399469760980083),(12241,6786761816312516429798292440262),(131071,1342161004171540399469760980083),(155383,2657717021657325619098366379472),(1048573,1342161004171540399469760980083),(49209343,1342161004171540399469760980083),(63963007,5319987101934178382163193009281)]⟩ else none
private def state289 : State := ⟨499711,[103,6007,8191,12241,131071,155383,499711],0,19765002050356476413786816524428503172262054355328549390265074829051822080,9887049195294388437952577013508877831968057204308808094789770470599379395⟩
private def state290 : State := ⟨49209343,[61,103,131071,155383,1048573,1566847,2096893,49209343],0,3685903012416159211223910387831597955168238533440816087147462059499842488927062734223787356406513422827520,1843794240283385801350539304439317240897716859511349946925524951083684477507258446781114224896672104126245⟩
private def state291 : State := ⟨2096893,[61,103,6007,131071,155383,1048573,1566847,2096893],0,74902502508795061588789120778192002623896765082680559349611774127690921645431053383353115953070080,37468377504722747494323167542377414811201947148762988908946111129418746304076005379326324777322715⟩
private def state292 : State := ⟨1048573,[61,103,6007,12241,131071,155383,1048447,1048573],0,22797802301440601527226946462124856585274986394330407308347347200501046312326492323840,11404126522215362702779093770350698437974143561686903839582569213350009943910723166665⟩
private def pick292 (s : State) : Option Offer :=
  if s.den=17868521428953574404761314736792680795444472917198440220338429824229823030586684861519555255 then some ⟨4194271,152677689,152677689,4457525774063012749208885489900,[(61,85119641923893259356547862563745),(103,24091542294098899577453820780464),(6007,23521372761579061103218145683441),(131071,10141282475904666512092000695347),(155383,4457525774063012749208885489900),(1048447,4457525774063012749208885489900),(1048573,4457525774063012749208885489900),(1566847,4457525774063012749208885489900)]⟩ else 
  if s.den=74945421242338537472232644322402174072589684866890819061399086397302244072321845300810486538944105 then some ⟨12867583,280151961,280151961,2429269926980368082901797767047,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(155383,2657717021657325619098366379472),(1048447,2429269926980368082901797767047),(1048573,2429269926980368082901797767047),(1566847,2429269926980368082901797767047),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=100298580005010688890339852104982083124641271336377636268323783032356250788713365860452490606999995 then some ⟨7995391,89507985,89507985,7603396879528423379509093125754,[(61,34519250773525134031073565510652),(103,24091542294098899577453820780464),(6007,23521372761579061103218145683441),(12241,7603396879528423379509093125754),(155383,7603396879528423379509093125754),(1048573,7603396879528423379509093125754),(2096893,7603396879528423379509093125754),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=12823428863008824307480961418730262228441190960946168080857972687572548851711078945000493566501983054182464548145 then some ⟨15990781,154273671,154273671,4411412066819081053219698226171,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(12241,6786761816312516429798292440262),(155383,4411412066819081053219698226171),(1048573,4411412066819081053219698226171),(2096893,4411412066819081053219698226171),(4194271,20282570392060316055143472046468),(15990781,4411412066819081053219698226171)]⟩ else none
private def state293 : State := ⟨1566847,[61,131071,155383,524287,1048447,1237441,1566847],0,42154662654881644825147191992179159365859483386318762291909447404833368130754296064570818560,21086983000292530958743212031219067929648774106457971991168766447471732002247070925651928835⟩
private def state294 : State := ⟨2474881,[61,12241,131071,155383,524287,2096893,2474881],0,139620672220536111486328058122971394173022530509166400722032793045780265098555051740619123468533760,69842286512002714808695288086278078643895297778374729061265994310455136658125202012504732697773065⟩
private def state295 : State := ⟨1048447,[61,103,6007,12241,131071,155383,524287,1048447],0,21741719994431105031430253336555032439555993563001187620852078346879711219548160,10875853681351095920626502656801861613806710225884992117461129757632525292860605⟩
private def pick295 (s : State) : Option Offer :=
  if s.den=118364267571242471312108014347728898153814011464875100352107912753181658627712382603523255347235415 then some ⟨4194271,121530269,121530269,5599960729469601741165809604713,[(61,85119641923893259356547862563745),(12241,6786761816312516429798292440262),(155383,5599960729469601741165809604713),(524287,40564901414425672137713545389419),(1237441,5599960729469601741165809604713),(2096893,5599960729469601741165809604713),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=149872759631528737489676280288673141495723046530465013169435332087416226127835802713165801093587305 then some ⟨4194271,52470049,52470049,12970537417296426136875710081070,[(61,85119641923893259356547862563745),(103,24183510962235991502165224185716),(6007,23475388427510515140862443980815),(155383,12970537417296426136875710081070),(524287,40564901414425672137713545389419),(1566847,12970537417296426136875710081070),(2096893,12970537417296426136875710081070),(4194271,20282570392060316055143472046468)]⟩ else none
private def state296 : State := ⟨524287,[61,103,6007,8191,12241,131071,155383,524287],0,20737051331521549024300922255138101688930679979361100999622373591136337920,10373298489433510631082451146125518613536697826294502361551065297180043715⟩
private def pick296 (s : State) : Option Offer :=
  if s.den=17042846637887823041852678043613726583646548578228980788097471616810218380697054654665 then some ⟨1566847,27067815,27067815,25142950542623293639577084994247,[(61,85119641923893259356547862563745),(103,51067810571325039158333664307941),(6007,28369319642854981300622820385484),(8191,49765826321930806625287593884816),(131071,162260592151167408613834878265715),(155383,25142950542623293639577084994247),(1048573,25142950542623293639577084994247),(1566847,25142950542623293639577084994247)]⟩ else none
private def state297 : State := ⟨155383,[61,103,6007,8191,12241,131071,155383],0,39552786505740259216882557401920512559758529623720361708874461347840,19785534429489021530349696151393260968776066975329356557669874128445⟩
private def state298 : State := ⟨391711,[61,6007,19423,131071,210943,262111,391711],0,5513047640952939399134359534796722487824178018667431649109138484646890553999360,2757785072213379798597708225436716109868902663426753375723287501066158807748245⟩
private def state299 : State := ⟨524287,[61,6007,12241,19423,131071,210943,262111,524287],0,7378953725134626183760913864725880339883288347181374082101472504897855962480640,3691167371239348025629601038494041727433841201038577540834531667661804756154165⟩
private def pick299 (s : State) : Option Offer :=
  if s.den=5783494522124258735913663498361273798504531784323692104123963439880895796765884967755 then some ⟨11725663,256936381,256936381,2648767493311415976263591938985,[(61,21279906488690295119593243647405),(6007,13829990529885096348712592313540),(19423,2648767493311415976263591938985),(131071,10141282475904666512092000695347),(210943,2648767493311415976263591938985),(262111,2648767493311415976263591938985),(524287,40564901414425672137713545389419),(1566847,2648767493311415976263591938985)]⟩ else none
private def state300 : State := ⟨262111,[61,6007,12241,19423,131071,210943,262111],0,14074237299222233169099643449260483436361862844813106693461365709109985280,7040356467429762755188667730639977202245795148532344957694033358946158795⟩
private def state301 : State := ⟨33554167,[6007,19423,210943,391711,1048447,1048573,31981567,33554167],0,54566180812301967568182337879107829521664684734042521434028234959248597695751008492516516966278137384609345699840,27295565661189718237510694283270224087565739620346106990904739048298884079817623646374551375672119989859072138185⟩
private def state302 : State := ⟨1048447,[61,6007,19423,131071,210943,391711,524287,1048447],0,11561698886319738766773420367118016158785450580204441617792527991354195819100865822720,5783499997384259032957711114786695724648126010729523846397076267903803598840918799755⟩
private def pick302 (s : State) : Option Offer :=
  if s.den=50865521008262072178665662174703187863141837843664436011854074530486399892884664697216763068899265 then some ⟨4194271,442193641,442193641,1539064949696725573054428466699,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(19423,1539064949696725573054428466699),(210943,1539064949696725573054428466699),(391711,1780138774531959914990514070306),(524287,40564901414425672137713545389419),(2096893,1539064949696725573054428466699),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=41999094447139085862272452789870603238793287271580575074077176523377774241049064902271861948370797719765626321865 then some ⟨191154967,2524574211,2147483646,269576046081965196358709541957,[(61,672791422045870996709409491043),(19423,1069308937826532905003653223990),(210943,269576046081965196358709541957),(391711,848347377976858460782254278481),(1048447,269576046081965196358709541957),(1048573,657206460677493675754740498624),(33554167,633830307042730286126058675436),(49209343,269576046081965196358709541957)]⟩ else none
private def state303 : State := ⟨391711,[61,6007,8191,19423,131071,210943,391711],0,21033175287483745113288821323696444603162686251172901847718297844611809280,10521439665688886763995819425498037510325406653771697394322586618135670795⟩
private def pick303 (s : State) : Option Offer :=
  if s.den=4321549254707938117862670215334974444392095668595297903726410478429015218897618522465 then some ⟨4194271,85524561,85524561,7957535541654249788277185250487,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(8191,7957535541654249788277185250487),(19423,7957535541654249788277185250487),(131071,10141282475904666512092000695347),(210943,7957535541654249788277185250487),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330)]⟩ else 
  if s.den=18121457682623576395640306019034716180115828308153453154835560921186582395417548358822762845 then some ⟨2096893,50989097,50989097,13347259980734252401582032622848,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(19423,13347259980734252401582032622848),(131071,162260592151167408613834878265715),(210943,13347259980734252401582032622848),(783421,108588637370448275547773851864330),(2096893,13347259980734252401582032622848)]⟩ else 
  if s.den=46246855593246807663829400658137225785595078921257299169578883680393404068710492214242602645 then some ⟨16777183,529461429,529461429,1285390581004677730597726345168,[(6007,13829990529885096348712592313540),(8191,1285390581004677730597726345168),(19423,1458261838892493506963227302098),(131071,10141282475904666512092000695347),(210943,1285390581004677730597726345168),(391711,1285390581004677730597726345168),(499711,10639974203868356764326386018562),(16777183,1285390581004677730597726345168)]⟩ else 
  if s.den=113600719340999644670483193946017571061321942517230751812555662849905690555912372630764466631876505 then some ⟨6267367,446572201,446572201,1523974695061408282614414717820,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(8191,1523974695061408282614414717820),(19423,1523974695061408282614414717820),(210943,1523974695061408282614414717820),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468),(6267367,3393394410227740709247552806858)]⟩ else none
private def state304 : State := ⟨210943,[61,6007,8191,12241,19423,131071,210943],0,53695509168684505742200446562005873200623637394751505819883735613440,26860209863110524759314442089954169043824162849069077443121552925845⟩
private def pick304 (s : State) : Option Offer :=
  if s.den=13422342330904823438001779171213087767058416241471157758179714334126930795 then some ⟨524287,15414457,15414457,44151067653040060180306657241546,[(6007,44151067653040060180306657241546),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(19423,44151067653040060180306657241546),(131071,162260592151167408613834878265715),(210943,44151067653040060180306657241546),(499711,44151067653040060180306657241546)]⟩ else 
  if s.den=68041724166137014660810473269389133967059457353028295347247176423606894867839184836752966218089195658845 then some ⟨33554167,568114021,568114021,1197936873031121558830087763076,[(6007,13829990529885096348712592313540),(12241,6786761816312516429798292440262),(19423,1458261838892493506963227302098),(210943,1197936873031121558830087763076),(499711,10639974203868356764326386018562),(1048573,1197936873031121558830087763076),(2096893,1197936873031121558830087763076),(4194271,1197936873031121558830087763076)]⟩ else 
  if s.den=2283083375638497134810282975430118989116085530952889377806854747996168492746918937156276766227123292032560157115 then some ⟨33554167,2161884625,2147483646,314801597630066371801293149427,[(6007,13829990529885096348712592313540),(12241,6786761816312516429798292440262),(19423,1835515508990726773564407339380),(210943,314801597630066371801293149427),(499711,10639974203868356764326386018562),(1048573,316913557049165736464488099147),(2096893,314801597630066371801293149427),(33554167,633830307042730286126058675436)]⟩ else none
private def state305 : State := ⟨4194271,[19423,262111,391711,499711,524287,1237441,4194271],0,35538223000152019419278654982935109241843153912631647125465055421451206170358589481464125309583360,17777237972394613157395686956342029622196782936661947340444265804036269264401142137976802176226805⟩
private def state306 : State := ⟨499711,[103,6007,19423,131071,262111,391711,499711],0,13060035188276866149405667247479614437175722684998575945462425148095546555105280,6533023310661269786326445414359361742170630069941388698065637259569036583241365⟩
private def pick306 (s : State) : Option Offer :=
  if s.den=3591550421392834208914353994191048634717057035320415851217874611789812810067349614228935615 then some ⟨16004551,1315351477,1315351477,517401429003661602249258898931,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,1734215593303929158340424464628),(131071,10141282475904666512092000695347),(262111,517401429003661602249258898931),(391711,848347377976858460782254278481),(499711,10639974203868356764326386018562),(1048573,517401429003661602249258898931)]⟩ else 
  if s.den=57481151888253106131114433132084341617809509891694396832024886335995260399176210335757325725983865 then some ⟨16004551,1800322249,1800322249,378023842242632267178490674124,[(6007,13829990529885096348712592313540),(131071,10141282475904666512092000695347),(262111,378023842242632267178490674124),(391711,848347377976858460782254278481),(499711,10639974203868356764326386018562),(1048573,378023842242632267178490674124),(16004551,378023842242632267178490674124)]⟩ else none
private def state307 : State := ⟨191154967,[103,6007,19423,524221,1048573,33554167,191154967],0,202627072248170459810112009112151327083101109921901006308179401068426348908117411250892518074545253647615766036480,101359861732651681798874448436023966132917542453949074568298356276577079460955254403296745522134774417090098530035⟩
private def state308 : State := ⟨33554167,[61,103,6007,19423,391711,524221,1048573,33554167],0,1060014680069264324901626460015160720714834416032028036583278343403695105157389428931256016712813101711360,530249688634309365337467000980539344985566304714169810551134443064600458229030765406670000482565406825605⟩
private def pick308 (s : State) : Option Offer :=
  if s.den=530249688634309365337467000980539344985566304714169810551134443064600458229030765406670000482565406825605 then some ⟨802224127,10253981957,2147483646,66370775440781958743478722787,[(61,465604886431463164793794578382),(103,67135873656574150841301683924),(6007,67135873656574150841301683924),(19423,66370775440781958743478722787),(391711,66370775440781958743478722787),(524221,199477143454702066118116209603),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436)]⟩ else 
  if s.den=337478932436164755596743833942088073400208368311663772593437124186375455590978540358156481103340134758916043957115 then some ⟨1023279391,38519324209,2147483646,17668137949389664665566542647,[(61,332498518417543057419157091566),(103,67135873656574150841301683924),(6007,67135873656574150841301683924),(391711,17668137949389664665566542647),(524221,17668137949389664665566542647),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(636452863,17668137949389664665566542647)]⟩ else 
  if s.den=425379093556680652855773525252921320020197756399940860799139217447130307206584171834507641114215612211070812371835 then some ⟨1023279391,12203841869,2147483646,55766433320529689905534551537,[(61,332498518417543057419157091566),(103,67135873656574150841301683924),(6007,67135873656574150841301683924),(19423,55766433320529689905534551537),(524221,55766433320529689905534551537),(1048573,316913557049165736464488099147),(33554167,633830307042730286126058675436),(802224127,55766433320529689905534551537)]⟩ else none
private def state309 : State := ⟨4194271,[61,103,6007,19423,391711,524221,1048573,4194271],0,31591147784360629204146157342216344649488385944542807217967030009615947120411074681728243618283520,15802796971067985843232734729505856753516375617793456489357475125655792862598280726404860549289315⟩
private def pick309 (s : State) : Option Offer :=
  if s.den=853377316489034121595024971431171432929665381093499040943445458266546780163837660166710480944716478130845 then some ⟨191154967,4191453825,2147483646,162369612610936236885956679927,[(61,715344896760292480861108745166),(6007,1004792176284695172904379030067),(19423,1911731501500291841022075574130),(391711,848347377976858460782254278481),(524221,247476562039779205189355188173),(1048573,614652985963072191603041244501),(4194271,162369612610936236885956679927),(54001663,162369612610936236885956679927)]⟩ else none
private def state310 : State := ⟨1048573,[61,103,6007,19423,131071,391711,524221,1048573],0,7531974031336219778818864714118765938281634082039220922717227211209942302361667217035100160,3767710043310979629888658775149687932304892940344926803575037265273462983817278551244032765⟩
private def pick310 (s : State) : Option Offer :=
  if s.den=3767710043310979629888658775149687932304892940344926803575037265273462983817278551244032765 then some ⟨16004551,289829041,289829041,2348159216528880992732364645487,[(61,21279906488690295119593243647405),(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,2348159216528880992732364645487),(131071,10141282475904666512092000695347),(391711,2348159216528880992732364645487),(524221,2348159216528880992732364645487),(1048573,2348159216528880992732364645487)]⟩ else none
private def state311 : State := ⟨2474881,[61,19423,131071,391711,524221,524287,2474881],0,21998297872177520829179715285424397288246202522955889124122465006609899084309483747216882359336960,11004178460843617414158618156485919546268207373520592316430516900782087745758259808358720687139905⟩
private def pick311 (s : State) : Option Offer :=
  if s.den=11004178460843617414158618156485919546268207373520592316430516900782087745758259808358720687139905 then some ⟨191154967,4108964953,2147483646,165629237928882604155604053619,[(61,1476036257213768304629512396497),(19423,1069308937826532905003653223990),(131071,1183972202574723591858782646575),(391711,848347377976858460782254278481),(524221,207388737318237913985576984444),(524287,249064512689911553832807834769),(2474881,165629237928882604155604053619)]⟩ else none
private def state312 : State := ⟨524221,[61,103,6007,19423,131071,391711,524221],0,13700607082617338239973700242956459799814956809873133883681407362610751004999680,6853457324209716233298517626309764987847835780870832790730375016456591763446015⟩
private def pick312 (s : State) : Option Offer :=
  if s.den=3593178580137939494807379910745067756183778278045426311353656126252977125881820866305 then some ⟨1237441,65056485,65056485,10461135947352165228827675132826,[(61,85119641923893259356547862563745),(103,27963778766340241550593708320658),(6007,25457490997699732089788089453538),(19423,18205608891834849175107450213214),(131071,162260592151167408613834878265715),(391711,10461135947352165228827675132826),(524221,10461135947352165228827675132826),(524287,40564901414425672137713545389419)]⟩ else 
  if s.den=792465616289397053060786605425088432607479069378121514817945072850861087542343836435059178435602446067457720549984547945 then some ⟨158392447,1638303883,1638303883,415408118667003688549976545996,[(19423,1069308937826532905003653223990),(391711,848347377976858460782254278481),(524221,415408118667003688549976545996),(524287,415408118667003688549976545996),(7995391,2659988498224531496395127078736),(33554167,633830307042730286126058675436),(158392447,415408118667003688549976545996)]⟩ else none
private def state313 : State := ⟨2474881,[61,19423,131071,262111,524287,783421,2474881],0,32875290460181102134282099775167299679052799144139598432340248559595630020159215706727578033192960,16445171967495708104439842728109624713349875889693232345003942957126105142429779915959485254195905⟩
private def state314 : State := ⟨524287,[61,103,6007,19423,131071,262111,391711,524287],0,13702332000815072681343650882601562688184364784260800991960577204559261959454720,6854320182018537019324635813416608178962266444963910853158603196462898521581205⟩
private def pick314 (s : State) : Option Offer :=
  if s.den=5630646559067131939825003092753902780724601899233267841966573772126262862886294482468560765 then some ⟨4194271,88187029,88187029,7717288376297118785198549039038,[(61,85119641923893259356547862563745),(103,28649740659104003161500989844105),(6007,25800471944081612895241730215261),(19423,16833685106307325953292887166320),(131071,10141282475904666512092000695347),(262111,7717288376297118785198549039038),(783421,108588637370448275547773851864330),(1048573,7717288376297118785198549039038)]⟩ else 
  if s.den=6644833415221058347629580059853231211258188126901144881311037967937086729596202773369501505 then some ⟨4194271,34197117,34197117,19901231259988288688977764261928,[(61,85119641923893259356547862563745),(19423,19901231259988288688977764261928),(131071,19901231259988288688977764261928),(262111,19901231259988288688977764261928),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(1237441,19901231259988288688977764261928)]⟩ else 
  if s.den=23616457573945058548381755546848004570012556732499017544792983341789792664180961245277892828377315 then some ⟨6267367,119627477,119627477,5689033580820875516138731362391,[(61,85119641923893259356547862563745),(103,29156804357973063978765944263267),(6007,26054003793516143303874207424842),(19423,15819557708569204318762978327997),(262111,5689033580820875516138731362391),(783421,5689033580820875516138731362391),(1048573,5689033580820875516138731362391),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=27870232093292643616770666387220671925675091973205791842481328528817452694430195002463272446877855 then some ⟨4194271,265258453,265258453,2565666526909424925760044355170,[(61,85119641923893259356547862563745),(19423,2565666526909424925760044355170),(262111,2565666526909424925760044355170),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(1237441,4296699438822208269495056695214),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=148013006855843319759195718116382137857945887650892170092656565627883067480329838536933571342108647579605 then some ⟨7995391,78556731,78556731,8663353543083111833239970421676,[(61,32358409736870831370055158651661),(103,28413224367407504899490634498445),(6007,25682213798233363764236552542432),(19423,17306717689700322477313597857639),(262111,8663353543083111833239970421676),(1048573,8663353543083111833239970421676),(4194271,20282570392060316055143472046468),(6267367,8663353543083111833239970421676)]⟩ else 
  if s.den=18923839840216309593212024027114344122509793389935305991066842159647031511160622460112695382155879914270396546588483455 then some ⟨15990781,248773113,248773113,2735684438060140875942446460698,[(103,28180320191981738051976963790041),(6007,17800449277990079839937070227069),(19423,14342883137188836998664835877150),(262111,2735684438060140875942446460698),(1048573,2735684438060140875942446460698),(4194271,20282570392060316055143472046468),(6267367,3393394410227740709247552806858),(15990781,2735684438060140875942446460698)]⟩ else none
private def state315 : State := ⟨63963007,[12241,19423,131071,524221,1048573,1237441,63963007],0,760528420277415940530278335774694279618377987042560232395241806932467337685749293403876101195126548725760,380438086476998413170622728362900471057026354109802470222892006574560096930481251162050474765197766315555⟩
private def state316 : State := ⟨1237441,[12241,19423,131071,499711,524221,1048573,1237441],0,11890129061432131842990847706453928489704205078075131056926556783140457335679855666010518160670720,5947783012718561107838828283399816882546287326826308685313872228905062217141874695823016493974365⟩
private def state317 : State := ⟨1237441,[12241,19423,131071,499711,524221,524287,1237441],0,11339332332703397035393637174347188171463535313745268390143715925762471066114414114798305280,5672264127264922049145675392557138971293641288519071810273459481509691950051998950786465505⟩
private def state318 : State := ⟨499711,[103,6007,12241,19423,131071,262111,499711],0,33340911660293445565634106811840368528857228486741728477714303233231421440,16678171689488602021200439646472429270994764175479852998934513607146688715⟩
private def pick318 (s : State) : Option Offer :=
  if s.den=7531079033367279180287338611990513392531039992351814175106518016004973182351396908237407621481955 then some ⟨16004551,1266188725,1266188725,537490755054604460268550578717,[(103,16573121492853041929254574373589),(6007,17800449277990079839937070227069),(19423,1724170930278457729330778624735),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524221,537490755054604460268550578717),(1048573,537490755054604460268550578717),(1566847,537490755054604460268550578717)]⟩ else 
  if s.den=120531538474557321372146905469871383106946048640634219908015198019570409550575231739127910385796644377205 then some ⟨16004551,566648089,566648089,1201035964037067328619808007265,[(6007,13829990529885096348712592313540),(131071,10141282475904666512092000695347),(499711,10639974203868356764326386018562),(524221,1201035964037067328619808007265),(1048573,1201035964037067328619808007265),(1566847,1201035964037067328619808007265),(16004551,1201035964037067328619808007265)]⟩ else none
private def state319 : State := ⟨262111,[61,103,6007,12241,19423,131071,262111],0,66720254186998602326208109494749712892340445069843686919094004613120,33375634495715727733030570962961450260239947040349027735900377632565⟩
private def state320 : State := ⟨1048447,[103,6007,19423,131071,499711,524287,783421,1048447],0,21457050297476556327484782849776627485981706063345256999097076881809859985106405777809080320,10733459945050641758011303134599719420183908406642712009505200082275426404341100397468706335⟩
private def pick320 (s : State) : Option Offer :=
  if s.den=767681007308226468216027043536178503991750089728489240100523494595716365727670564722868454507518637042485524348265662850655 then some ⟨33554167,426561853,426561853,1595465532268017709794479008098,[(19423,1595465532268017709794479008098),(499711,10639974203868356764326386018562),(1048573,1595465532268017709794479008098),(1237441,4296699438822208269495056695214),(2096893,1595465532268017709794479008098),(4194271,1595465532268017709794479008098),(6267367,3393394410227740709247552806858)]⟩ else none
private def state321 : State := ⟨131071,[61,103,6007,8191,12241,19423,131071],0,254548644041473119606153512600528449259631169385009793214709760,127333971087500058116716089606927791127575519685740116728791915⟩
private def pick321 (s : State) : Option Offer :=
  if s.den=49878117148655735264956976176019291990373734391620946863951809816565 then some ⟨524287,4063311,4063311,167490190596259288773797825188261,[(61,167490190596259288773797825188261),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(19423,167490190596259288773797825188261),(131071,167490190596259288773797825188261),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=66759545699552142969838728471747350826903186489477628579388126739605 then some ⟨524287,4208173,4208173,161724514139955017753963350571267,[(61,161724514139955017753963350571267),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(19423,161724514139955017753963350571267),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=24924643798471906124986915521894776419801649186571294978332222835245512715 then some ⟨524287,31493161,31493161,21609921399820009395905009816689,[(103,289392431359693767537465519291843),(6007,260585534312885854041559900012154),(8191,649117583396643152748686355676436),(19423,21609921399820009395905009816689),(131071,162260592151167408613834878265715),(391711,868709930614328108711481982670262),(499711,21609921399820009395905009816689)]⟩ else 
  if s.den=26150448405517269474858498168396626539757074082979771368460702513297414155 then some ⟨783421,11506757,11506757,59144790651430018633986032282036,[(61,85119641923893259356547862563745),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(19423,59144790651430018633986032282036),(131071,162260592151167408613834878265715),(391711,59144790651430018633986032282036),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=33360479341068900915601080843345340429062618223843355255034620201174754155 then some ⟨524287,31982185,31982185,21279494626207587972077242842024,[(103,289557644746499978249379402779175),(6007,260420320926079643329646016524821),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(19423,21279494626207587972077242842024),(131071,162260592151167408613834878265715),(499711,21279494626207587972077242842024),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13067666723169440246551014978227646644808547247079904530304866113622364124809205 then some ⟨1048447,16157389,16157389,42120959880453266733056263908949,[(103,279136912119377138868889892245713),(6007,270841053553202482710135527058284),(8191,50416818446627922891810629096378),(19423,42120959880453266733056263908949),(131071,162260592151167408613834878265715),(391711,42120959880453266733056263908949),(499711,42120959880453266733056263908949),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=13700755972906830118175672000877841441809586935559184665084545962229026799563836554635 then some ⟨1048573,20012469,20012469,34007035006119281280423180911038,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(19423,34007035006119281280423180911038),(131071,162260592151167408613834878265715),(391711,34007035006119281280423180911038),(499711,34007035006119281280423180911038),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=21479334945699898057099609843689091135043872171400493504255860051660712700623160981985 then some ⟨1048573,8470617,8470617,80344174909794283807985795469626,[(61,85119641923893259356547862563745),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(19423,80344174909794283807985795469626),(131071,162260592151167408613834878265715),(524287,80344174909794283807985795469626),(783421,108588637370448275547773851864330),(1048447,324558791698321576374343177838218)]⟩ else 
  if s.den=22522650682017379205427109192626601358746358174381929675238079941950028498630529780362957405 then some ⟨1048573,63685225,63685225,10686383440458551052096451176290,[(61,85119641923893259356547862563745),(103,276228048752290916405961220582842),(6007,273749916920288705173064198721155),(19423,18318232638388042086741838234946),(131071,162260592151167408613834878265715),(783421,108588637370448275547773851864330),(1048447,324558791698321576374343177838218),(1048573,10686383440458551052096451176290)]⟩ else none
private def state322 : State := ⟨262111,[61,6007,12241,155383,210943,262111],0,16684809024828700857142478925475242296414578981616514362005621714358108160,8346252862789166376921521602719377876239277853715935306523731301455936035⟩
private def pick322 (s : State) : Option Offer :=
  if s.den=2186651321924791297607244609715271528238505773850104939885802899652001550201923688995 then some ⟨16777183,253227643,253227643,2687560985756507345158795380264,[(6007,13829990529885096348712592313540),(12241,6786761816312516429798292440262),(155383,2687560985756507345158795380264),(210943,2687560985756507345158795380264),(262111,2687560985756507345158795380264),(499711,10639974203868356764326386018562),(524287,2687560985756507345158795380264)]⟩ else none
private def state323 : State := ⟨391711,[61,6007,8191,155383,210943,391711],0,24934531470263475423303758335580813203566214297883988805434112489983836160,12473032627917207407053905210093472716824413196534760978569069256248712035⟩
private def pick323 (s : State) : Option Offer :=
  if s.den=5371342402625108175304393581445157825886576420825604679402488268760299805812322836422651415 then some ⟨2096893,30629273,30629273,22219421722542253187881710900012,[(61,85119641923893259356547862563745),(6007,29020311767552097567145855597046),(155383,22219421722542253187881710900012),(210943,22219421722542253187881710900012),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330),(1048447,22219421722542253187881710900012)]⟩ else 
  if s.den=70590171062827393659701862161668677151070567661194578200865612249689658764246716191546391679825614034365 then some ⟨6267367,133606917,133606917,5093783683683659334245016782055,[(61,85119641923893259356547862563745),(6007,25295353788149498181705529930114),(155383,5093783683683659334245016782055),(210943,5093783683683659334245016782055),(524287,40564901414425672137713545389419),(2096893,5093783683683659334245016782055),(6267367,5093783683683659334245016782055)]⟩ else none
private def state324 : State := ⟨783421,[103,6007,155383,262111,499711,524287,783421],0,6359257323118395287303725239428885431827128248113325907798195255667006080485866080053493760,3181085889419907517025973420227995493505734673729489118303419231665500000940744272395607415⟩
private def state325 : State := ⟨49209343,[61,103,155383,524221,1048573,6267367,49209343],0,2157415126876232402672117721135884852181540602758836786882068368650818807414912868392099107837216934194556436480,1079200814127612001294019249180155114632825916047571976081924721296517325508377410835241328816827640567660290345⟩
private def pick325 (s : State) : Option Offer :=
  if s.den=216439921123568121735238991975628149870436573782576421009088641349690955529705484354478075285166178356984051301737201335 then some ⟨511703623,4264131631,2147483646,159602186971483040253911245843,[(61,418989180666112624038578316854),(103,159602186971483040253911245843),(155383,159602186971483040253911245843),(524221,246092849220052606873332471131),(1048573,316913557049165736464488099147),(49209343,159602186971483040253911245843),(200555743,424174299692221682172916247037)]⟩ else none
private def state326 : State := ⟨1048573,[61,103,6007,155383,524221,783421,1048573],0,6995213081144621043679533399205682736889276918006522031029346717389403745825097036415563663933440,3499206488386922360550400918607792837589307613206763734965641445909763508996947359679051246009745⟩
private def state327 : State := ⟨391711,[61,103,6007,155383,262111,391711],0,30982819671257300848343611123595637280098735029424719706509529036022087680,15498589927781472486265513188505000058212710387910111901573966957067104195⟩
private def pick327 (s : State) : Option Offer :=
  if s.den=3337112903333313332071683057457890712033694948474511297702345421739605644048575883299542565 then some ⟨1237441,31386705,31386705,21683216949401886146594528315844,[(61,85119641923893259356547862563745),(103,26444934792017526172623155417372),(6007,26639452846244277554131542046282),(155383,21683216949401886146594528315844),(524221,21683216949401886146594528315844),(524287,40564901414425672137713545389419),(783421,108588637370448275547773851864330)]⟩ else none
private def state328 : State := ⟨155383,[61,103,6007,8191,12241,155383],0,301763813062593530402241191115726566770618664731753247900958720,150952799852667802415100946444242135703367388478987392769337795⟩
private def pick328 (s : State) : Option Offer :=
  if s.den=79142590576355644124806029908412376601511378003482863192857804527165 then some ⟨524287,3364791,3364791,202260625947310524465486627509268,[(61,202260625947310524465486627509268),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(155383,202260625947310524465486627509268),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=16694575483948188638618958366970231957452614610188685610491003860373766595 then some ⟨524287,36250909,36250909,18773728786825095252832121116289,[(61,85119641923893259356547862563745),(6007,27767222916619497633765294331488),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(155383,18773728786825095252832121116289),(210943,18773728786825095252832121116289),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=20744143558559154237197033305323876443398748799870896754343152002419745315 then some ⟨524287,5229595,5229595,130137177705324585733072869861536,[(61,130137177705324585733072869861536),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(12241,434353302010457266972471586144099),(155383,130137177705324585733072869861536),(262111,130137177705324585733072869861536),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=29547847558483266240578326971935638275728724550487960934289017256364516195 then some ⟨524287,7947985,7947985,85627329925997208968908372985548,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(155383,85627329925997208968908372985548),(391711,868709930614328108711481982670262),(499711,85627329925997208968908372985548)]⟩ else 
  if s.den=31001023297254845715771894781454120450954623389122275824137523469140329315 then some ⟨783421,4419261,4419261,153999669592241084409078625332050,[(61,153999669592241084409078625332050),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(155383,153999669592241084409078625332050),(391711,153999669592241084409078625332050),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=39548423079501255281250946011562657123917852213498425048966166358074149315 then some ⟨524287,4138931,4138931,164430074780632227724199609721336,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(12241,434353302010457266972471586144099),(155383,164430074780632227724199609721336),(499711,164430074780632227724199609721336),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=15491552352894516207474089313135219984666985808401681574355585990287583102327965 then some ⟨783421,35150401,35150401,19361506966645328652914918804584,[(103,290516638576281107908960564797895),(6007,259461327096298513670064854506101),(8191,649117583396643152748686355676436),(155383,19361506966645328652914918804584),(391711,19361506966645328652914918804584),(499711,19361506966645328652914918804584),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=24286852672558688485495733581581568497807322010129562448421642773717385932286615 then some ⟨783421,10480777,10480777,64934568671948360978079126658600,[(61,85119641923893259356547862563745),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(155383,64934568671948360978079126658600),(524287,649039583206376793321535588270083),(783421,108588637370448275547773851864330)]⟩ else none
private def state329 : State := ⟨210943,[61,6007,8191,12241,19423,210943],0,409664224004245801866153309341475473027218913229000135954923520,204928701719758945604400989463376101836593623677770654401977195⟩
private def pick329 (s : State) : Option Offer :=
  if s.den=21030836886767715466641825823807512464205273339951448461796273566279667932491765 then some ⟨524287,9183565,9183565,74106812968806441390326002468926,[(6007,74106812968806441390326002468926),(8191,649117583396643152748686355676436),(19423,74106812968806441390326002468926),(210943,74106812968806441390326002468926),(391711,868709930614328108711481982670262),(499711,74106812968806441390326002468926),(524287,649039583206376793321535588270083)]⟩ else none
private def state330 : State := ⟨262111,[61,103,6007,12241,19423,262111],0,509035142417897051438965679128644660128329811629056449272872960,254637826031049795401199128433913300884558346547665217598861515⟩
private def state331 : State := ⟨524287,[607,6007,8191,24481,50263,131071,524287],0,8454851351146678431041964420069081520875939778066207662015263054506229760,4229359699778716170179623701211135021016934256776355477662632586510365405⟩
private def state332 : State := ⟨24481,[61,103,607,6007,8191,24481],0,2447761422296860628190052487895805908299863353743313469440,1224476668080251205167993622072584769768653093049648882155⟩
private def pick332 (s : State) : Option Offer :=
  if s.den=1224476668080251205167993622072584769768653093049648882155 then some ⟨210943,1078221,524286,631192245227904972103816578292889,[(61,1361919380924690174154508044392821),(103,680338861339912076117478212097121),(607,680338861339912076117478212097121),(6007,631192245227904972103816578292889),(8191,2596485192636209709384415760037910),(24481,631192245227904972103816578292889)]⟩ else 
  if s.den=160493381361946605712574092038675758358347129559110528632938005 then some ⟨262111,1632705,524286,416832638989821754038083557570741,[(61,1361919380924690174154508044392821),(103,680338861339912076117478212097121),(607,680338861339912076117478212097121),(6007,416832638989821754038083557570741),(8191,649117583396643152748686355676436),(24481,416832638989821754038083557570741),(131071,416832638989821754038083557570741)]⟩ else 
  if s.den=258294781794852429971752078620857249089308989407172084148422165 then some ⟨210943,2566361,524286,265186672429123154118516145960579,[(61,1361919380924690174154508044392821),(607,265186672429123154118516145960579),(6007,265186672429123154118516145960579),(8191,2596485192636209709384415760037910),(24481,265186672429123154118516145960579),(210943,265186672429123154118516145960579)]⟩ else 
  if s.den=42067080682161186769928507838349341699064724475868019770508013428555 then some ⟨499711,3948621,524286,172355040871706078381984296508462,[(61,172355040871706078381984296508462),(103,731655832322203942321242418668889),(607,629021890357620209913714005525353),(6007,274988982836289810789512709651998),(24481,172355040871706078381984296508462),(131071,172355040871706078381984296508462),(262111,1298242596318104854692207880018955)]⟩ else none
private def state333 : State := ⟨12241,[61,103,607,6007,8191,12241],0,99982085707738772493670961845266150980306484508753920,50017428539694097674441143011828960000353461584479755⟩
private def pick333 (s : State) : Option Offer :=
  if s.den=1562094310723186364470471337402430249771038958744887228405 then some ⟨131071,831031,524286,818940248729442014710340787363572,[(103,3226312132443405897956543575312344),(607,818940248729442014710340787363572),(6007,818940248729442014710340787363572),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(31231,818940248729442014710340787363572)]⟩ else 
  if s.den=152971209566189471113499846657807787069328532113010571616016435 then some ⟨131071,6785617,524286,100295188166658525956703600404140,[(103,3226312132443405897956543575312344),(607,610439218276359279439948186407401),(6007,240094474293764119311763651783580),(8191,2596485192636209709384415760037910),(31231,100295188166658525956703600404140),(97927,100295188166658525956703600404140)]⟩ else 
  if s.den=204745263400798759977509148664673935267739847361651113914271755 then some ⟨210943,1165907,524286,583721286382084443207519308884445,[(103,680338861339912076117478212097121),(607,680338861339912076117478212097121),(6007,583721286382084443207519308884445),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(31231,583721286382084443207519308884445),(131071,583721286382084443207519308884445)]⟩ else 
  if s.den=380542737513681403704534001999063805039816087400118614063765515 then some ⟨499711,1940677,524286,350684185901042227494193631842670,[(61,350684185901042227494193631842670),(103,350684185901042227494193631842670),(6007,350684185901042227494193631842670),(8191,649117583396643152748686355676436),(19423,350684185901042227494193631842670),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=43189580097554692825935712346772313927182846622008770922418226814965 then some ⟨210943,2754737,524286,247052525828010778134808954489499,[(607,247052525828010778134808954489499),(6007,247052525828010778134808954489499),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(31231,247052525828010778134808954489499),(131071,247052525828010778134808954489499),(210943,247052525828010778134808954489499)]⟩ else 
  if s.den=49878020551609758868150827895207962283236935274431992842762633131885 then some ⟨524287,10399929,10399929,65439363465065667941266638922587,[(61,85119641923893259356547862563745),(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(19423,65439363465065667941266638922587),(97927,65439363465065667941266638922587),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=99699145678063341597691441876751124541725837500895732315347148595969849355 then some ⟨524287,2861539,2861539,237831717073182272520748176021203,[(103,274988982836289810789512709651998),(6007,274988982836289810789512709651998),(8191,649117583396643152748686355676436),(19423,237831717073182272520748176021203),(391711,868709930614328108711481982670262),(499711,237831717073182272520748176021203),(524287,649039583206376793321535588270083)]⟩ else none
private def state334 : State := ⟨262111,[61,6007,6121,13183,131071,155383,262111],0,11165002085557647232618133259066589192307484971197719788723252171542364160,5585092715492076368534258004104610070823317052370296535550208695610375885⟩
private def pick334 (s : State) : Option Offer :=
  if s.den=10082860725157921326210174195491488280809361864506605282849108412607499294229071644863831326002947094795 then some ⟨12535807,536004821,536004821,1269698904148246321326929286824,[(6007,13829990529885096348712592313540),(13183,1269698904148246321326929286824),(131071,10141282475904666512092000695347),(155383,1269698904148246321326929286824),(499711,10639974203868356764326386018562),(524221,1269698904148246321326929286824),(1048573,1269698904148246321326929286824),(12535807,1269698904148246321326929286824)]⟩ else none
private def state335 : State := ⟨19423,[61,6007,6121,8191,13183,19423],0,2091489462527802860368778127253897816059563966411738972160,1046248924679565846476564564826021773794228007814441855995⟩
private def pick335 (s : State) : Option Offer :=
  if s.den=1046248924679565846476564564826021773794228007814441855995 then some ⟨155383,2572477,524286,264556197719892899694243802709815,[(61,1361919380924690174154508044392821),(6007,264556197719892899694243802709815),(6121,868636751444029538404960924462641),(8191,2596485192636209709384415760037910),(13183,264556197719892899694243802709815),(19423,264556197719892899694243802709815)]⟩ else 
  if s.den=137132892806675375063529794076311499912983259212246708507120645 then some ⟨262111,12522109,524286,54349050454829687788754211839519,[(61,1361919380924690174154508044392821),(6007,54349050454829687788754211839519),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(13183,54349050454829687788754211839519),(19423,54349050454829687788754211839519),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=162569296663484979923068031776361741277468530538231418910071085 then some ⟨262111,3470113,524286,196121778697661121389058285670679,[(61,1361919380924690174154508044392821),(6007,196121778697661121389058285670679),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(13183,196121778697661121389058285670679),(155383,196121778697661121389058285670679)]⟩ else 
  if s.den=11171570458802546413655743277458762509783047744795394545570434916487584045 then some ⟨524287,8982129,8982129,75768755251887044477623202123187,[(61,85119641923893259356547862563745),(6007,75768755251887044477623202123187),(6121,868636751444029538404960924462641),(8191,649117583396643152748686355676436),(13183,75768755251887044477623202123187),(131071,162260592151167408613834878265715),(155383,75768755251887044477623202123187),(524287,649039583206376793321535588270083)]⟩ else none
private def state336 : State := ⟨131071,[103,6007,6121,16381,19423,31231,131071],0,10638615926566024484623282938551824829754006598295611572134577438720,5321740408396640323071808442638118534279691234127680055633329284465⟩
private def state337 : State := ⟨19423,[61,103,6007,6121,16381,19423],0,2598815259035988050558352797381170663128623854502207815680,1300053374434951690141288336222033124214765151787026628465⟩
private def state338 : State := ⟨8191,[61,103,607,6007,6121,8191],0,8167136555116710708517477687082678563985172725760,4086057392344914441176467854899841516244870646555⟩
private def state339 : State := ⟨13183,[61,607,6007,12241,13183],0,160908669185892086982001704219725211733930748506275840,80500520136587387332701451388712144998737600301330315⟩
private def state340 : State := ⟨6007,[61,103,607,3061,6007],0,162849544513765166638488224922241062666240,81497663324576369012894816673817554351005⟩
private def state341 : State := ⟨7995391,[751,13183,16381,19423,24481,131071,7995391],0,1791189912639836502515024935406658171809719622576369270815752050937205452963840,896004466731334304148061359132452627247312188155657012191773163560737756975385⟩
private def state342 : State := ⟨67108351,[61,751,13183,19423,12534271,33548287,67108351],0,6321904410011129258836346326252541766361273877779850295541766096079635013262023347890752061440,3162397550891446869902639889879061691399160103686526624939886850051184841943883630789038680345⟩
private def state343 : State := ⟨131071,[61,751,13183,16381,19423,24481,131071],0,224027779080730063330856690379490858210544226296392881151512277438955520,112065121859748235470668208613243883538317536710294344853400310699093735⟩
private def state344 : State := ⟨131071,[751,12241,13183,16381,19423,31231,131071],0,285795098286470114285978112651427925971396016489214217144188850950635520,142964168980098735426838724856019759273934683591323993469079902922404985⟩
private def pick344 (s : State) : Option Offer :=
  if s.den=300528797255900527997523789278245947989120093729667171488392301555427355247499779025756630546785 then some ⟨16777183,1134837589,1134837589,599702319026618818604138794405,[(12241,6786761816312516429798292440262),(13183,599702319026618818604138794405),(16381,20286125313283573620623992977273),(31231,599702319026618818604138794405),(155383,599702319026618818604138794405),(524287,599702319026618818604138794405),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277)]⟩ else 
  if s.den=5042026628332140988011080159574570188421949821479778665153140018986589382193314085174680704146802006655 then some ⟨33548287,526734209,526734209,1292045821618312485428014444499,[(12241,6786761816312516429798292440262),(13183,1292045821618312485428014444499),(16381,1292045821618312485428014444499),(31231,1292045821618312485428014444499),(155383,1292045821618312485428014444499),(4194271,20282570392060316055143472046468),(6152191,13827690848212828229658459770277),(16777183,1292045821618312485428014444499)]⟩ else none
private def state345 : State := ⟨19423,[61,751,12241,13183,16381,19423],0,69814407016036479757940699001664980017600493472427182789754880,34924862177158153136872683075388177496807240046635339134180985⟩
private def state346 : State := ⟨13183,[61,607,751,8191,12241,13183],0,219401434415916773727789274462048757410845654421340160,109768563415812766712528315019966901895232176472148595⟩
private def state347 : State := ⟨16381,[61,103,607,751,12241,16381],0,272620926774996100364733305084745353754890284491079680,136396786567126521392545424284463158609254212454696665⟩
private def state348 : State := ⟨6121,[61,103,607,751,6121],0,165939565831103586910922921600193040220160,83044314501370393662049138148899159344515⟩
private def state349 : State := ⟨1531,[61,103,607,751,1531],0,8852204491212085531858253056573440,4432249456358215263772077337074815⟩
private def state350 : State := ⟨751,[61,103,383,607,751],0,5778201365020943558654212177920,2895002910749977311412199436365⟩
private def pick350 (s : State) : Option Offer :=
  if s.den=277907861279377122028144138213199119659755 then some ⟨8191,40901,40901,16639317714527198037376817556136438,[(103,51628336659222950002029222793471130),(383,16639317714527198037376817556136438),(607,35040919258669391768445536755408116),(1951,43609171718690050424628297761344126),(6007,16639317714527198037376817556136438),(8191,41548518549565135954013993581412481)]⟩ else none
private def state351 : State := ⟨524287,[823,1213,1531,11467,131071,262111,524287],0,19926171861018937885265829594532843975538829234547253198192640,9967645466434541155833967603535549805211013410991260762140665⟩
private def state352 : State := ⟨131071,[823,1213,1531,8191,11467,131071],0,144999682030206094870256379201470444624326101565440,72533435128307335409588831601155778763235401520345⟩
private def state353 : State := ⟨31231,[47,823,1213,1531,16381,31231],0,49355568297432601524362948887934026426107675279360,24689262720881183248538093566754390590929459231935⟩
private def pick353 (s : State) : Option Offer :=
  if s.den=12944259484142632921826291461832959179746633392333505345 then some ⟨770047,6020571,6020571,113039898348823878487065299099295,[(47,113039898348823878487065299099295),(823,403775690471964392167288567360666),(1213,113039898348823878487065299099295),(1531,217052391189715701784906459433574),(16381,113039898348823878487065299099295),(31231,113039898348823878487065299099295),(524287,649039583206376793321535588270083)]⟩ else none
private def state354 : State := ⟨131071,[47,61,823,1213,16381,48991,131071],0,10147789647854449369732572713621671124638918199759339520,5076275077107856403917952175862386063381888154785301985⟩
private def pick354 (s : State) : Option Offer :=
  if s.den=316724639217163570291431187140550281618519741693156979681124537780682727294898682455 then some ⟨4247703,917504125,917504125,741756593020087977181300645230,[(1213,1070135382288499112775866201729),(16381,20286125313283573620623992977273),(48991,27132087562401929202023698346338),(131071,10141282475904666512092000695347),(366973,14488565124746217203377011507352),(1048573,741756593020087977181300645230),(1685503,741756593020087977181300645230)]⟩ else 
  if s.den=904988754675639891447561024156535488052153024269619957934342403847121866137812715305 then some ⟨4194271,239239761,239239761,2844697432388243051817583177002,[(1213,2844697432388243051817583177002),(16381,20286125313283573620623992977273),(48991,27132087562401929202023698346338),(154723,2844697432388243051817583177002),(499711,10639974203868356764326386018562),(1048573,2844697432388243051817583177002),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=1068289661977447036835429128123219810168350822345724141659039612560214734533180080155 then some ⟨4194271,161169689,161169689,4222659596010493802756852219673,[(1213,4222659596010493802756852219673),(16381,20286125313283573620623992977273),(48991,27132087562401929202023698346338),(499711,10639974203868356764326386018562),(524287,40564901414425672137713545389419),(1237783,4222659596010493802756852219673),(4194271,20282570392060316055143472046468)]⟩ else none
private def state355 : State := ⟨16381,[47,61,823,1213,1531,16381],0,1580288431654476227086416140110592546942484480,790537053596784709056325239881988748068568385⟩
private def state356 : State := ⟨8191,[47,61,823,1213,1531,8191],0,96464926849864255102332812850115526000640,48259389145765503269417327384285986696085⟩
private def pick356 (s : State) : Option Offer :=
  if s.den=56856964065934579956628051036678289146291427259929791655 then some ⟨524287,9499681,9499681,71640798658594633538405049060441,[(823,403775690471964392167288567360666),(1213,71640798658594633538405049060441),(8191,649117583396643152748686355676436),(11467,71640798658594633538405049060441),(195967,71640798658594633538405049060441),(524287,649039583206376793321535588270083)]⟩ else none
private def state357 : State := ⟨2147483647,[607,3061,131071,154723,262111,499423,16777183,2147483647],0,371728434870428787314172584119554389335541665829550657790435049499812730423701594806765486080,185949203382941693977810140767716324235349433857032973357060480875946316253928099537685159295⟩
private def state358 : State := ⟨262111,[607,3061,15607,131071,154723,262111],0,39403747157644316687116423509810925890513856847073857139501957120,19710960458178330591436282318282268127294146410696162533916783295⟩
private def state359 : State := ⟨262111,[47,607,823,3061,15607,131071,262111],0,254671202642410464356637777654474586298918440882305635450880,127395154296247685162750737241924394739593637731275650898165⟩
private def state360 : State := ⟨131071,[47,607,823,3061,8191,15607,131071],0,971612145351645343809660670455662412628641347524362240,486035131285019267267496355520845728487524894915801515⟩
private def pick360 (s : State) : Option Offer :=
  if s.den=254821900876028896577873861746957644451538964580720828894805 then some ⟨524287,3241299,3241299,209966662699700622166220769778887,[(47,883797505398218972537678547597854),(607,209966662699700622166220769778887),(823,403775690471964392167288567360666),(3061,209966662699700622166220769778887),(8191,649117583396643152748686355676436),(15607,209966662699700622166220769778887),(131071,209966662699700622166220769778887),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=127263918201208979615611497655250827664920944307797338529130197515 then some ⟨524287,7738105,7738105,87949793113672782538715772771698,[(47,883797505398218972537678547597854),(607,87949793113672782538715772771698),(823,403775690471964392167288567360666),(3061,87949793113672782538715772771698),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(499423,87949793113672782538715772771698),(524287,649039583206376793321535588270083)]⟩ else none
private def state361 : State := ⟨15607,[47,607,823,3061,8191,15607],0,7412812388241923094250951160092639256505137233920,3708182063805260257932695680362900477508563258965⟩
private def state362 : State := ⟨154723,[1951,3061,8191,19423,131071,154723],0,187086319978420297948934503553825156446649348312857344737280,93587838976021219770934601936569230249257572240711600259705⟩
private def pick362 (s : State) : Option Offer :=
  if s.den=1903958642902300945972315072001020203217364522087102590770364495173005852735 then some ⟨524287,8971609,8971609,75857600776168124015073462838554,[(3061,75857600776168124015073462838554),(8191,649117583396643152748686355676436),(131071,162260592151167408613834878265715),(154723,549826006390363510639797003724030),(155383,75857600776168124015073462838554),(249727,75857600776168124015073462838554),(524287,649039583206376793321535588270083)]⟩ else none
private def state363 : State := ⟨19423,[47,823,1951,3061,8191,19423],0,9225170927038128791820250854282382426855188725760,4614853605772382263716713538776742229425823295885⟩
private def pick363 (s : State) : Option Offer :=
  if s.den=604873476962191915687613360241006380753072085214942835 then some ⟨249727,1341507,524286,507313591238716553045753182699410,[(47,1115982838468186055850706613329268),(823,507313591238716553045753182699410),(1951,739498924308683636358781248430824),(3061,507313591238716553045753182699410),(8191,2596485192636209709384415760037910),(19423,507313591238716553045753182699410),(131071,507313591238716553045753182699410)]⟩ else 
  if s.den=717069797825730073283094099795746537834872701184498955 then some ⟨249727,1141667,524286,596114921287798392111490666598524,[(47,1071582173443645136317837871379711),(823,596114921287798392111490666598524),(1951,783899589333224555891649990380381),(3061,596114921287798392111490666598524),(8191,2596485192636209709384415760037910),(155383,596114921287798392111490666598524)]⟩ else 
  if s.den=93987055470816266435288426754328294460554599816953462530805 then some ⟨262111,1764707,524286,385653104930097136196971630340639,[(47,1176813081622495764275097389508653),(823,403775690471964392167288567360666),(1951,678668681154373927934390472251438),(3061,385653104930097136196971630340639),(8191,649117583396643152748686355676436),(131071,385653104930097136196971630340639),(155383,385653104930097136196971630340639)]⟩ else 
  if s.den=151053238781337300528920621612905800446322432624472029356045 then some ⟨249727,3153573,524286,215807509083150105270037895068082,[(47,883797505398218972537678547597854),(823,403775690471964392167288567360666),(3061,215807509083150105270037895068082),(8191,2596485192636209709384415760037910),(19423,215807509083150105270037895068082),(131071,215807509083150105270037895068082),(249727,215807509083150105270037895068082)]⟩ else 
  if s.den=179071689401626094010767240259692395653889255048701370535285 then some ⟨249727,1331949,524286,510954048422182025683227522122496,[(47,883797505398218972537678547597854),(823,510954048422182025683227522122496),(3061,510954048422182025683227522122496),(8191,2596485192636209709384415760037910),(155383,510954048422182025683227522122496),(249727,510954048422182025683227522122496)]⟩ else none
private def state364 : State := ⟨3061,[47,607,823,1951,3061],0,57975674316796698982328329160350205214720,29007125411689582784142392901379516606445⟩
private def state365 : State := ⟨1531,[47,61,607,823,1531],0,9699755985051540529589362391777280,4857178831668190628607749198951495⟩
private def pick365 (s : State) : Option Offer :=
  if s.den=91005953175270085198224288544000010839595 then some ⟨8191,100553,100553,6768219086868387088667162738690407,[(47,22165613605773641579536284108081681),(61,37189412893605124069055135293936149),(607,35040919258669391768445536755408116),(823,6768219086868387088667162738690407),(6121,55601693941329814291401079645713761)]⟩ else none
private def state366 : State := ⟨12241,[47,103,1213,1951,8191,12241],0,52441237038564800537200820243146298160577502364303360,26238672666439549525712779105580324744370912388221545⟩
private def pick366 (s : State) : Option Offer :=
  if s.den=11591044343070726260017602562765847284241657391028281845036750683797395 then some ⟨131071,3190133,524286,213334282251516449918153636498396,[(47,883797505398218972537678547597854),(1213,213334282251516449918153636498396),(12241,1737419861228656217422963965340524),(13183,213334282251516449918153636498396),(15607,1362704754379816922215579639790671),(16381,213334282251516449918153636498396),(131071,213334282251516449918153636498396)]⟩ else none
private def state367 : State := ⟨1531,[47,61,103,1213,1531],0,14290659910015255100632871290798080,7158879614597223854800971784116845⟩
private def pick367 (s : State) : Option Offer :=
  if s.den=1098671083672329290294712872264539076183207495 then some ⟨8191,38793,38793,17543493255017063050724337248048268,[(47,27553250689847979560564871362760611),(61,31801775809530786088026548039257218),(103,51628336659222950002029222793471130),(1213,17543493255017063050724337248048268),(6121,55601693941329814291401079645713761),(8191,41548518549565135954013993581412481)]⟩ else none
private def state368 : State := ⟨262111,[19,823,6007,6121,15607,262111],0,88390873043107863168729767730777259507372214869916135467253760,44215806770345604043190989567872517323181999190422566271478165⟩
private def state369 : State := ⟨524287,[19,823,6007,6121,8191,499423,524287],0,88299825544660135055751938882453266075376188898319869016331266293760,44170257865039265953520846191449579280995207267407427328626556977515⟩
private def state370 : State := ⟨15607,[19,823,6007,6121,8191,15607],0,337225586936530426568527071369404145965740656169561620480,168691152871667362465485956590423588949651098925350581515⟩
private def pick370 (s : State) : Option Offer :=
  if s.den=88442578465627866464942235722923412179645725702275280330754805 then some ⟨913063,38767381,38767381,17555086680781374602703990111263,[(19,68328063772068912204906985773406),(823,403775690471964392167288567360666),(6007,17555086680781374602703990111263),(6121,54289667041901966808257021117234),(8191,649117583396643152748686355676436),(15607,17555086680781374602703990111263),(524287,649039583206376793321535588270083)]⟩ else none
private def state371 : State := ⟨2147483647,[19,823,1951,6007,6121,16381,67108351,2147477503,2147483647],0,7893219420469058504753943211240387481768921147140858946142467838188206791230185660655990007052369920,3948414287418152191917962274749990849167298431595882687485845175671591342159403209689521958374685195⟩
private def state372 : State := ⟨3209166847,[19,823,1951,6007,16381,67108351,2147477503,3209166847],0,11795506853684352321191134374024026312477433188879198635092296298229983830351554303924637410441297920,5900450160402764287174805143428585021816965520870671394863867906110375095671306022215778499054877195⟩
private def pick372 (s : State) : Option Offer :=
  if s.den=619804333750525177754915275880504966638611258221904776653143084873234918835840421174093016532626806217535728755714534945 then some ⟨806239728913,14508124697781,14508124697781,46909214527634193409129541,[(19,130333342567398091942973017),(823,48134124035490846534248701),(6007,211028899655238146397417007),(16381,130333342567398091942973017),(67108351,309487375634638975474918881),(2147477503,46909214527634193409129541),(6418333693,828394445890429205334909688),(16366174207,46909214527634193409129541)]⟩ else none
private def state373 : State := ⟨6418333693,[19,823,1951,6007,16381,1048573,67108351,2147483647,6418333693],0,75707715678322195151633117478744130966639325142758514952496515361361415024069563128367235906280051743402229760,37871166418656604388244875275635844003007882166251520239080356290724781929084667794802925213139070811941595615⟩
private def pick373 (s : State) : Option Offer :=
  if s.den=619806107030022282329096291736043365646703231527000916411375400525630119343485193182467203271426638226345089744637302305 then some ⟨806239728913,47865246804205,47865246804205,14218347951401114969099199,[(19,131368510955417531384666563),(823,48134124035490846534248701),(6007,211028899655238146397417007),(16381,129298174179378652501279471),(1048573,77371473816916064492066293),(67108351,309487375634638975474918881),(2147483647,14218347951401114969099199),(6418333693,828394445890429205334909688),(16366174207,14218347951401114969099199)]⟩ else none
private def state374 : State := ⟨2147483647,[19,823,1951,6007,6121,16381,1048573,67108351,2147483647],0,3675577232248882503196617053475027918974149657560677732781720370556303993408531491958292480,1838628941119180698545349219777130698615424997817023784433026107315449414586674349756632565⟩
private def pick374 (s : State) : Option Offer :=
  if s.den=1838628941119180698545349219777130698615424997817023784433026107315449414586674349756632565 then some ⟨10198679551,82392659713,82392659713,8260016562306662757444187702,[(19,13347733127919526343137832013),(823,8260016562306662757444187702),(1951,41583617849575083945354725065),(6007,18806253415917818093013747410),(6121,30290661246418607423293369871),(16381,22736292799197651416374714455),(1048573,8260016562306662757444187702),(67108351,8260016562306662757444187702),(2147483647,8260016562306662757444187702)]⟩ else none
private def state375 : State := ⟨67108351,[19,823,1951,6007,6121,16381,1048573,67108351],0,1711574025568031940235112352983573413907619965058135675630401992498107251435765760,856178320001512308859667521266638403703488130830466707825424529212002616281936395⟩
private def pick375 (s : State) : Option Offer :=
  if s.den=1838623680759582609253723585979880036389072643585947962045573227907141936042599913539421685 then some ⟨4091543551,149805209569,149805209569,4542997775577424631630763918,[(19,28928570251163738005718490072),(823,4629162318653029720401950393),(1951,41583617849575083945354725065),(6007,18469060628906780225426195936),(6121,30921964548902880614082879582),(16381,37802101156379106786061364887),(67108351,4542997775577424631630763918),(2147477503,4542997775577424631630763918)]⟩ else none
private def state376 : State := ⟨1048573,[19,823,1951,6007,6121,16381,131071,1048573],0,25504635035115032183104606010643405665923966737525243886638759844648058880,12758148684081245102560596687387511633291185039406894498501751730004550645⟩
private def state377 : State := ⟨12535807,[19,6007,16381,131071,524287,1685503,3995647,12535807],0,2053474760967939743025405995962125873210221443301065641490227401991487649062674833080320,1027206900948965700759664064932070592169236963372498294690356570630066206094596700057255⟩
private def state378 : State := ⟨16777183,[19,6007,6121,16381,131071,1685503,3995647,16777183],0,2748249167833070127561777674718681301277792052575114875990409180250140614952935080591360,1374752990061483175544113197968765065842323155171797161300268943252958987144965150473095⟩
private def state379 : State := ⟨49209343,[19,1951,16381,524287,1685503,12535807,33554167,49209343],0,3559203248043652440329794187973222902374952704343502495183465786369948490592631759931653811362500444160,1780415356370481122772724899747528795646392376071751166224214465286689447960030522681691939265383796415⟩
private def pick379 (s : State) : Option Offer :=
  if s.den=1780415356370481122772724899747528795646392376071751166224214465286689447960030522681691939265383796415 then some ⟨1022698591,5020575501,2147483646,135555123851104679747499969898,[(19,300840859427322415326403933364),(1951,166334471459280184596043029987),(16381,135555123851104679747499969898),(524287,232907780603352426194659574129),(1685503,135555123851104679747499969898),(12535807,178584417000388576092128353654),(33554167,633830307042730286126058675436),(49209343,160458909525790772534615945377)]⟩ else none
private def state380 : State := ⟨33554167,[19,1951,6007,16381,524287,1685503,12535807,33554167],0,72327793031413961550265620041047954274191354884623182442413086961085042925844160002044607856640,36180433385799951094098632850016485602061225976371014874639038876960609857360430979167755587905⟩
private def state381 : State := ⟨12535807,[19,1951,6007,16381,524287,1685503,4194271,12535807],0,2155553165002152982910070070610838995447342186658396132558348249346699430182389263892480,1078269455647638372131206024277595256710179274495803006363979736911979065293453149326215⟩
private def state382 : State := ⟨33548287,[19,1951,6007,6121,1685503,4194271,16777183,33548287],0,96782277378767463176646277721285073860173621054360748392956891453199526043532621184218190315520,48413267755946529913815602569094728957707024726425843611607554942834903751935295102158175413145⟩
private def pick382 (s : State) : Option Offer :=
  if s.den=1624466871298745107798664335809033574266637444743622069659763037013557813921363465052097478227961325215 then some ⟨238180351,2145059249,2145059249,317270832569845219658428751804,[(19,533748672681845100084135898017),(1951,2661351562862034724447459240961),(6007,317270832569845219658428751804),(6121,317270832569845219658428751804),(1685503,317270832569845219658428751804),(16777183,533748672681845100084135898017),(33548287,317270832569845219658428751804),(33554167,633830307042730286126058675436)]⟩ else none
private def state383 : State := ⟨33554167,[19,1951,6007,6121,16381,1685503,16777183,33554167],0,96799240384181842374877754693016124822723418554960470238690139794269711598549198239135663390720,48421753137462580661679218846823194706383591053207040635480525041816824028045410039925361262945⟩
private def pick383 (s : State) : Option Offer :=
  if s.den=2382802658802722281445739636205387048662214421708996512646299126602853436766728202230330796787173695135 then some ⟨159354367,1421770285,1421770285,478674185993327977681534689596,[(19,1456212475876826690618251278067),(1951,2661351562862034724447459240961),(6121,1401137989188309568215650069646),(16381,478674185993327977681534689596),(1685503,478674185993327977681534689596),(16777183,533748672681845100084135898017),(33554167,633830307042730286126058675436),(49209343,478674185993327977681534689596)]⟩ else none
private def state384 : State := ⟨1685503,[19,1951,6007,6121,16381,131071,524287,1685503],0,40996786464499908642357664646809383814149034433397880046525258372984340480,20507773785387370134555432381323678008538453934514276924838039932534845095⟩
private def pick384 (s : State) : Option Offer :=
  if s.den=20507773785387370134555432381323678008538453934514276924838039932534845095 then some ⟨12535807,212605965,212605965,3201061333541967775583103770694,[(19,17079924734058540621401898676906),(1951,5323678045205241528270063975556),(6007,13829990529885096348712592313540),(6121,3201061333541967775583103770694),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,40564901414425672137713545389419),(1685503,3201061333541967775583103770694)]⟩ else 
  if s.den=257081494173275492244350931133824032045182410601461614274323174852549838885816665 then some ⟨16777183,134902021,134902021,5044881676323269663445214174098,[(19,17079924734058540621401898676906),(1951,5323678045205241528270063975556),(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(524287,5044881676323269663445214174098),(1685503,5044881676323269663445214174098),(12535807,5044881676323269663445214174098)]⟩ else 
  if s.den=4313103273658476642798556287852563275419889571041861570155732105642226663607862293154695 then some ⟨16777183,337685605,337685605,2015379760833681160103787115426,[(19,17079924734058540621401898676906),(1951,5586663070924744643487299254263),(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(131071,10141282475904666512092000695347),(1685503,2015379760833681160103787115426),(12535807,2015379760833681160103787115426),(16777183,2015379760833681160103787115426)]⟩ else none
private def state385 : State := ⟨622477,[823,1951,6007,6121,131071,622477],0,28878465834449390653169471039517794643914486194476038914170389790720,14445853571152636885675005428136720360991621321896143261626963505915⟩
private def state386 : State := ⟨131071,[19,823,1951,6007,6121,16381,131071],0,46392749357325705732844327091909745635852971823062082377482240,23207047924907485554767494105222715636066266419315321307657895⟩
private def pick386 (s : State) : Option Offer :=
  if s.den=51032339226100736884853926649461225690224573745860512138997895931287489415 then some ⟨4194271,54707825,54707825,12439988865246917180983693189476,[(19,17079924734058540621401898676906),(823,26490638185842854923533967882915),(1951,26490638185842854923533967882915),(6007,13829990529885096348712592313540),(6121,54289667041901966808257021117234),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=203907213131751731031755937455139798045468747413926317746650525884161063218576505 then some ⟨12535807,83180027,83180027,8181828720034882014726314225212,[(19,17079924734058540621401898676906),(823,8181828720034882014726314225212),(6007,13829990529885096348712592313540),(6121,8181828720034882014726314225212),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3995647,8181828720034882014726314225212),(4194271,20282570392060316055143472046468)]⟩ else 
  if s.den=2556141469727505272130003303041703666316973442112729431492685888932347445422873881414535 then some ⟨12535807,199444933,199444933,3412293927977989427922689892872,[(19,17079924734058540621401898676906),(823,3412293927977989427922689892872),(6007,13829990529885096348712592313540),(16381,20286125313283573620623992977273),(524287,40564901414425672137713545389419),(3995647,3412293927977989427922689892872),(4194271,20282570392060316055143472046468),(12535807,3412293927977989427922689892872)]⟩ else none
private def state387 : State := ⟨16381,[19,823,1951,6007,6121,16381],0,353948588236432691443209282622602429472755217155930193920,177057075363028324761140863388718447528944361600318310745⟩
private def pick387 (s : State) : Option Offer :=
  if s.den=92828722870856031304044259843481028699607652510346086185563815 then some ⟨622477,25119313,25119313,27093286103878594407687392360752,[(19,372682651255816651512574838764256),(823,403775690471964392167288567360666),(1951,170326583947095645341641680685311),(6007,372682651255816651512574838764256),(6121,868636751444029538404960924462641),(16381,27093286103878594407687392360752),(524287,649039583206376793321535588270083)]⟩ else none
private def state388 : State := ⟨6121,[19,823,1951,6007,6121],0,2637444437489632677920194917143321824502407495680,1319580684819344212428102502099401747631446292595⟩
private def state389 : State := ⟨16381,[19,751,823,12241,15607,16381],0,11256668897654444708218103118344033069337244657514078420336640,5631083698703242133031690143753205988074182848171232057205545⟩
private def pick389 (s : State) : Option Offer :=
  if s.den=551435133362912392361394320707320202794140503772864241665967405215 then some ⟨131071,1524393,524286,446449658219289203589067395916629,[(19,795347751358461057491697123648310),(751,695137993116812869979140348622174),(823,446449658219289203589067395916629),(15607,1362704754379816922215579639790671),(16381,546659416460937391101624170942765),(97927,446449658219289203589067395916629)]⟩ else 
  if s.den=289110831675355578914750115827693160831109348493712634032270965039707145 then some ⟨456607,1712551,524286,397398228631951356150414916030844,[(19,546659416460937391101624170942765),(751,397398228631951356150414916030844),(823,403775690471964392167288567360666),(15607,1362704754379816922215579639790671),(16381,546659416460937391101624170942765),(131071,397398228631951356150414916030844),(391711,868709930614328108711481982670262)]⟩ else 
  if s.den=18925121393191637181037053535438858520043865956979884439720721430450991479114331265 then some ⟨524287,4231425,4231425,160835825718729961402305184391438,[(19,546659416460937391101624170942765),(751,160835825718729961402305184391438),(823,403775690471964392167288567360666),(16381,546659416460937391101624170942765),(97927,160835825718729961402305184391438),(131071,162260592151167408613834878265715),(499423,160835825718729961402305184391438),(524287,649039583206376793321535588270083)]⟩ else none
private def state390 : State := ⟨499423,[823,24481,28537,131071,262111,499423],0,8237200493614380387061213858605153895596060129827694518245096839624809520845291520,4120495467426157338483721884678767695144862651608051499991910339879492304352876395⟩
private def state391 : State := ⟨262111,[823,15607,24481,28537,131071,262111],0,16493401385625000775015245279772605833111865128283171249769928637039488532480,8250512025730007105166806263785944370092812408735784094829253638457764869365⟩
private def state392 : State := ⟨131071,[823,8191,15607,24481,28537,131071],0,62925014442776373363353243192881691159168085124996838182799446942679040,31477168168180683394313120257394555627550207388227827503726488542860715⟩
private def pick392 (s : State) : Option Offer :=
  if s.den=31477168168180683394313120257394555627550207388227827503726488542860715 then some ⟨524287,3665491,3665491,185668095718111687336498497708367,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(15607,185668095718111687336498497708367),(24481,185668095718111687336498497708367),(28537,745267355074757197280223673773177),(131071,185668095718111687336498497708367)]⟩ else 
  if s.den=15720421758057301442838041458308761155178007224450906295393594087541126867445 then some ⟨524287,9512793,9512793,71542052249205562123211260337899,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(24481,71542052249205562123211260337899),(28537,745267355074757197280223673773177),(131071,162260592151167408613834878265715),(499423,71542052249205562123211260337899)]⟩ else 
  if s.den=16503070067390945954754242880388619386301415580951802998446249498670815685205 then some ⟨913183,10552945,10552945,64490503252113692142501378986012,[(823,403775690471964392167288567360666),(8191,649117583396643152748686355676436),(15607,64490503252113692142501378986012),(24481,64490503252113692142501378986012),(28537,64490503252113692142501378986012),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else none
private def state393 : State := ⟨24481,[19,751,823,8191,15607,24481],0,16822473931899408823501135425668332169668808674475623726448640,8415515537998539201437568305306283852881024986635732372410045⟩
private def state394 : State := ⟨16381,[19,751,823,1951,12241,16381],0,721211487548337052038576570883138971638726592613664686080,360805004081709626003183836980406611653372387273097459935⟩
private def state395 : State := ⟨6121,[19,751,823,1951,6121],0,438988754575504773288980512174321209138216960,219673828003886168208440569685267479212826085⟩
private def pick395 (s : State) : Option Offer :=
  if s.den=73383293936627431206389964153845001157271883757539593934895710167341595 then some ⟨131071,998271,524286,681743468298565146064294379846291,[(823,681743468298565146064294379846291),(8191,2596485192636209709384415760037910),(12241,1737419861228656217422963965340524),(15607,1362704754379816922215579639790671),(57073,681743468298565146064294379846291),(131071,681743468298565146064294379846291)]⟩ else 
  if s.den=7186205825332114455748150019693579428328163760724579815262532209557260373565 then some ⟨131071,8789545,524286,77428892376326297541766862205443,[(823,403775690471964392167288567360666),(8191,2596485192636209709384415760037910),(15607,1362704754379816922215579639790671),(57073,93159873123240079236091782542630),(97927,77428892376326297541766862205443),(131071,162260592151167408613834878265715)]⟩ else none
private def state396 : State := ⟨823,[19,61,383,751,823],0,7830983428909962980807682293760,3925185165646180110860362662485⟩
private def state397 : State := ⟨383,[19,47,61,103,383],0,12637793439033068743557120,6350682145387648563940445⟩
private def state398 : State := ⟨19423,[823,15583,16381,18013,19423],0,29914569364590426199781867880651339175109876830039084892160,14964369176902389896991074150086616049727126824704320670735⟩
private def state399 : State := ⟨823,[487,563,607,823],0,4538054897053323547378051889233920,2271158715093662523244251156035015⟩
private def state400 : State := ⟨262111,[6007,9871,15583,19423,131071,262111],0,22930271612704793504492290507009125393273574341369587316408975360,11470419644844571265824707561680230237496808226409095304864131835⟩
private def state401 : State := ⟨131071,[6007,8191,9871,15583,19423,131071],0,87482723464415187036428284500553677028421340271981394657280,43761687395204975242644175794530676841097123838408518928485⟩
private def pick401 (s : State) : Option Offer :=
  if s.den=43761687395204975242644175794530676841097123838408518928485 then some ⟨524287,4308311,4308311,157965553982030760297190526603938,[(6007,157965553982030760297190526603938),(8191,649117583396643152748686355676436),(9871,538640502420982050396086078408100),(15583,341199853326533512077350603203784),(19423,157965553982030760297190526603938),(131071,162260592151167408613834878265715)]⟩ else 
  if s.den=22943683799369830855040186994787104968988287765867687163458615195 then some ⟨1048447,39129229,39129229,17392745812647546081900801440876,[(6007,17392745812647546081900801440876),(8191,17392745812647546081900801440876),(9871,538640502420982050396086078408100),(15583,341199853326533512077350603203784),(19423,17392745812647546081900801440876),(131071,162260592151167408613834878265715),(524287,649039583206376793321535588270083)]⟩ else 
  if s.den=24055236448397901050474318934123555843420863343260679003466694725352165 then some ⟨1048573,47302189,47302189,14387594913247607355480931651251,[(6007,14387594913247607355480931651251),(9871,538640502420982050396086078408100),(15583,341199853326533512077350603203784),(19423,14387594913247607355480931651251),(131071,162260592151167408613834878265715),(524287,40564901414425672137713545389419),(1048447,324558791698321576374343177838218)]⟩ else none
private def state402 : State := ⟨19423,[6007,8191,9871,15583,19423],0,667440211978265281955171848301343361117716524291850240,333877725776144038289508554863628696211191826097371035⟩
private def pick402 (s : State) : Option Offer :=
  if s.den=27199444726884531496278424486049581764053887724392267050069733235 then some ⟨524287,28597405,28597405,23798129020513467110975601277932,[(6007,23798129020513467110975601277932),(8191,649117583396643152748686355676436),(9871,538640502420982050396086078408100),(15583,341199853326533512077350603203784),(155383,23798129020513467110975601277932),(524287,649039583206376793321535588270083)]⟩ else none
private def state403 : State := ⟨8191,[487,607,617,6007,8191],0,223351880265698245612726974468238470021120,111752928804490645153378828967890682392565⟩
private def state404 : State := ⟨617,[47,487,607,617],0,6034647469485802589598473256960,3024296863083312528659181228995⟩
private def state405 : State := ⟨1213,[487,751,823,1213],1,7345598193363646382022606658039971840,3674851787882536577552669211110347015⟩
private def state406 : State := ⟨823,[487,607,751,823],1,6050739862737764729837402518978560,3029556296687993880917287066043155⟩
private def pick406 (s : State) : Option Offer :=
  if s.den=24815095626171357878593498357959482605 then some ⟨8191,39839,39839,37840493341023538154307748777720657,[(487,43676340254259846420661610503371610),(607,35040919258669391768445536755408116),(751,37693883333990549184954095269286717),(823,17229486932705744985487321895279404),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=149064279426411346776711144636262612008235 then some ⟨8191,50245,50245,17229486932705744985487321895279404,[(487,43676340254259846420661610503371610),(607,35040919258669391768445536755408116),(823,17229486932705744985487321895279404),(6007,13544924546559397490829917700538092),(8191,41548518549565135954013993581412481)]⟩ else 
  if s.den=152439132431570651448199860412945101642515 then some ⟨8191,49955,49955,13623555877126952796051430584797046,[(487,43676340254259846420661610503371610),(607,35040919258669391768445536755408116),(751,13623555877126952796051430584797046),(823,13623555877126952796051430584797046),(6143,27699012366376757302675995720941654),(8191,41548518549565135954013993581412481)]⟩ else none
private def state407 : State := ⟨607,[47,103,487,607],1,9764801730559551115855134720,4901615661399209932997052235⟩
private def state408 : State := ⟨487,[19,47,103,487],1,16060529162104524861603840,8075149359801004831955605⟩
private def pick408 (s : State) : Option Offer :=
  if s.den=27418606361917310012071702380009047315 then some ⟨8191,74709,74709,9109541472136916930045231697165488,[(103,51628336659222950002029222793471130),(487,43676340254259846420661610503371610),(563,75567925143446249936347903049471067),(1213,9109541472136916930045231697165488),(8191,41548518549565135954013993581412481)]⟩ else none
private def state409 : State := ⟨617,[47,61,607,617],0,12366080880093857765570641920,6210055160335344001353554885⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro (fun _ => none) state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ (fun _ => none) state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro (fun _ => none) state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state2] ⟨checked2,True.intro⟩ (fun _ => none) state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro (fun _ => none) state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state4] ⟨checked4,True.intro⟩ (fun _ => none) state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro (fun _ => none) state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [] True.intro (fun _ => none) state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state5,state6,state7] ⟨checked5,checked6,checked7,True.intro⟩ pick8 state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro (fun _ => none) state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ pick10 state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [] True.intro (fun _ => none) state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro (fun _ => none) state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ pick13 state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [] True.intro pick14 state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [] True.intro (fun _ => none) state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro (fun _ => none) state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [state14,state15,state16] ⟨checked14,checked15,checked16,True.intro⟩ pick17 state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [] True.intro (fun _ => none) state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [state13,state17,state18] ⟨checked13,checked17,checked18,True.intro⟩ pick19 state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [] True.intro (fun _ => none) state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state11,state19,state20] ⟨checked11,checked19,checked20,True.intro⟩ pick21 state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [state21] ⟨checked21,True.intro⟩ pick22 state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro (fun _ => none) state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state23] ⟨checked23,True.intro⟩ pick24 state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [] True.intro pick25 state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state22,state24,state25] ⟨checked22,checked24,checked25,True.intro⟩ pick26 state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [] True.intro (fun _ => none) state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro pick28 state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [] True.intro (fun _ => none) state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro (fun _ => none) state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro (fun _ => none) state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [state28,state29,state30,state31] ⟨checked28,checked29,checked30,checked31,True.intro⟩ (fun _ => none) state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [state27,state32] ⟨checked27,checked32,True.intro⟩ pick33 state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [] True.intro pick34 state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [] True.intro pick35 state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [state35] ⟨checked35,True.intro⟩ pick36 state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [] True.intro (fun _ => none) state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro pick38 state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state36,state37,state38] ⟨checked36,checked37,checked38,True.intro⟩ pick39 state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [state34,state39] ⟨checked34,checked39,True.intro⟩ pick40 state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro pick41 state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [] True.intro (fun _ => none) state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state42] ⟨checked42,True.intro⟩ (fun _ => none) state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [state33,state40,state41,state43] ⟨checked33,checked40,checked41,checked43,True.intro⟩ pick44 state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro (fun _ => none) state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [state45] ⟨checked45,True.intro⟩ pick46 state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state46] ⟨checked46,True.intro⟩ (fun _ => none) state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro (fun _ => none) state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [state47,state48] ⟨checked47,checked48,True.intro⟩ pick49 state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state44,state49] ⟨checked44,checked49,True.intro⟩ pick50 state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro (fun _ => none) state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state51] ⟨checked51,True.intro⟩ pick52 state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro pick53 state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [] True.intro (fun _ => none) state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state54] ⟨checked54,True.intro⟩ pick55 state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [state55] ⟨checked55,True.intro⟩ pick56 state56 (by decide +kernel)
  have checked57 : impossible state57 := replay [] True.intro pick57 state57 (by decide +kernel)
  have checked58 : impossible state58 := replay [] True.intro pick58 state58 (by decide +kernel)
  have checked59 : impossible state59 := replay [state56,state57,state58] ⟨checked56,checked57,checked58,True.intro⟩ pick59 state59 (by decide +kernel)
  have checked60 : impossible state60 := replay [] True.intro pick60 state60 (by decide +kernel)
  have checked61 : impossible state61 := replay [state52,state53,state59,state60] ⟨checked52,checked53,checked59,checked60,True.intro⟩ pick61 state61 (by decide +kernel)
  have checked62 : impossible state62 := replay [] True.intro pick62 state62 (by decide +kernel)
  have checked63 : impossible state63 := replay [] True.intro (fun _ => none) state63 (by decide +kernel)
  have checked64 : impossible state64 := replay [state50,state61,state62,state63] ⟨checked50,checked61,checked62,checked63,True.intro⟩ pick64 state64 (by decide +kernel)
  have checked65 : impossible state65 := replay [] True.intro pick65 state65 (by decide +kernel)
  have checked66 : impossible state66 := replay [] True.intro pick66 state66 (by decide +kernel)
  have checked67 : impossible state67 := replay [state66] ⟨checked66,True.intro⟩ pick67 state67 (by decide +kernel)
  have checked68 : impossible state68 := replay [] True.intro pick68 state68 (by decide +kernel)
  have checked69 : impossible state69 := replay [state68] ⟨checked68,True.intro⟩ pick69 state69 (by decide +kernel)
  have checked70 : impossible state70 := replay [state65,state67,state69] ⟨checked65,checked67,checked69,True.intro⟩ pick70 state70 (by decide +kernel)
  have checked71 : impossible state71 := replay [] True.intro (fun _ => none) state71 (by decide +kernel)
  have checked72 : impossible state72 := replay [state71] ⟨checked71,True.intro⟩ (fun _ => none) state72 (by decide +kernel)
  have checked73 : impossible state73 := replay [] True.intro (fun _ => none) state73 (by decide +kernel)
  have checked74 : impossible state74 := replay [state70,state72,state73] ⟨checked70,checked72,checked73,True.intro⟩ (fun _ => none) state74 (by decide +kernel)
  have checked75 : impossible state75 := replay [] True.intro pick75 state75 (by decide +kernel)
  have checked76 : impossible state76 := replay [state1,state3,state8,state10,state26,state64,state74,state75] ⟨checked1,checked3,checked8,checked10,checked26,checked64,checked74,checked75,True.intro⟩ pick76 state76 (by decide +kernel)
  have checked77 : impossible state77 := replay [] True.intro (fun _ => none) state77 (by decide +kernel)
  have checked78 : impossible state78 := replay [state77] ⟨checked77,True.intro⟩ (fun _ => none) state78 (by decide +kernel)
  have checked79 : impossible state79 := replay [] True.intro (fun _ => none) state79 (by decide +kernel)
  have checked80 : impossible state80 := replay [] True.intro (fun _ => none) state80 (by decide +kernel)
  have checked81 : impossible state81 := replay [] True.intro (fun _ => none) state81 (by decide +kernel)
  have checked82 : impossible state82 := replay [state81] ⟨checked81,True.intro⟩ (fun _ => none) state82 (by decide +kernel)
  have checked83 : impossible state83 := replay [state82] ⟨checked82,True.intro⟩ pick83 state83 (by decide +kernel)
  have checked84 : impossible state84 := replay [state83] ⟨checked83,True.intro⟩ pick84 state84 (by decide +kernel)
  have checked85 : impossible state85 := replay [] True.intro (fun _ => none) state85 (by decide +kernel)
  have checked86 : impossible state86 := replay [state78,state79,state80,state84,state85] ⟨checked78,checked79,checked80,checked84,checked85,True.intro⟩ (fun _ => none) state86 (by decide +kernel)
  have checked87 : impossible state87 := replay [] True.intro pick87 state87 (by decide +kernel)
  have checked88 : impossible state88 := replay [] True.intro pick88 state88 (by decide +kernel)
  have checked89 : impossible state89 := replay [state86,state87,state88] ⟨checked86,checked87,checked88,True.intro⟩ pick89 state89 (by decide +kernel)
  have checked90 : impossible state90 := replay [] True.intro (fun _ => none) state90 (by decide +kernel)
  have checked91 : impossible state91 := replay [state90] ⟨checked90,True.intro⟩ (fun _ => none) state91 (by decide +kernel)
  have checked92 : impossible state92 := replay [state91] ⟨checked91,True.intro⟩ (fun _ => none) state92 (by decide +kernel)
  have checked93 : impossible state93 := replay [] True.intro (fun _ => none) state93 (by decide +kernel)
  have checked94 : impossible state94 := replay [] True.intro pick94 state94 (by decide +kernel)
  have checked95 : impossible state95 := replay [state94] ⟨checked94,True.intro⟩ (fun _ => none) state95 (by decide +kernel)
  have checked96 : impossible state96 := replay [state93,state95] ⟨checked93,checked95,True.intro⟩ pick96 state96 (by decide +kernel)
  have checked97 : impossible state97 := replay [] True.intro pick97 state97 (by decide +kernel)
  have checked98 : impossible state98 := replay [] True.intro (fun _ => none) state98 (by decide +kernel)
  have checked99 : impossible state99 := replay [state98] ⟨checked98,True.intro⟩ pick99 state99 (by decide +kernel)
  have checked100 : impossible state100 := replay [] True.intro pick100 state100 (by decide +kernel)
  have checked101 : impossible state101 := replay [state97,state99,state100] ⟨checked97,checked99,checked100,True.intro⟩ pick101 state101 (by decide +kernel)
  have checked102 : impossible state102 := replay [state96,state101] ⟨checked96,checked101,True.intro⟩ pick102 state102 (by decide +kernel)
  have checked103 : impossible state103 := replay [] True.intro (fun _ => none) state103 (by decide +kernel)
  have checked104 : impossible state104 := replay [state103] ⟨checked103,True.intro⟩ pick104 state104 (by decide +kernel)
  have checked105 : impossible state105 := replay [state102,state104] ⟨checked102,checked104,True.intro⟩ (fun _ => none) state105 (by decide +kernel)
  have checked106 : impossible state106 := replay [state105] ⟨checked105,True.intro⟩ (fun _ => none) state106 (by decide +kernel)
  have checked107 : impossible state107 := replay [state92,state106] ⟨checked92,checked106,True.intro⟩ (fun _ => none) state107 (by decide +kernel)
  have checked108 : impossible state108 := replay [] True.intro (fun _ => none) state108 (by decide +kernel)
  have checked109 : impossible state109 := replay [] True.intro (fun _ => none) state109 (by decide +kernel)
  have checked110 : impossible state110 := replay [] True.intro pick110 state110 (by decide +kernel)
  have checked111 : impossible state111 := replay [state108,state109,state110] ⟨checked108,checked109,checked110,True.intro⟩ (fun _ => none) state111 (by decide +kernel)
  have checked112 : impossible state112 := replay [] True.intro pick112 state112 (by decide +kernel)
  have checked113 : impossible state113 := replay [] True.intro (fun _ => none) state113 (by decide +kernel)
  have checked114 : impossible state114 := replay [] True.intro pick114 state114 (by decide +kernel)
  have checked115 : impossible state115 := replay [] True.intro (fun _ => none) state115 (by decide +kernel)
  have checked116 : impossible state116 := replay [state115] ⟨checked115,True.intro⟩ (fun _ => none) state116 (by decide +kernel)
  have checked117 : impossible state117 := replay [state113,state114,state116] ⟨checked113,checked114,checked116,True.intro⟩ pick117 state117 (by decide +kernel)
  have checked118 : impossible state118 := replay [] True.intro (fun _ => none) state118 (by decide +kernel)
  have checked119 : impossible state119 := replay [state118] ⟨checked118,True.intro⟩ (fun _ => none) state119 (by decide +kernel)
  have checked120 : impossible state120 := replay [state119] ⟨checked119,True.intro⟩ pick120 state120 (by decide +kernel)
  have checked121 : impossible state121 := replay [] True.intro pick121 state121 (by decide +kernel)
  have checked122 : impossible state122 := replay [state112,state117,state120,state121] ⟨checked112,checked117,checked120,checked121,True.intro⟩ pick122 state122 (by decide +kernel)
  have checked123 : impossible state123 := replay [] True.intro (fun _ => none) state123 (by decide +kernel)
  have checked124 : impossible state124 := replay [state122,state123] ⟨checked122,checked123,True.intro⟩ (fun _ => none) state124 (by decide +kernel)
  have checked125 : impossible state125 := replay [] True.intro (fun _ => none) state125 (by decide +kernel)
  have checked126 : impossible state126 := replay [state125] ⟨checked125,True.intro⟩ (fun _ => none) state126 (by decide +kernel)
  have checked127 : impossible state127 := replay [] True.intro (fun _ => none) state127 (by decide +kernel)
  have checked128 : impossible state128 := replay [state126,state127] ⟨checked126,checked127,True.intro⟩ (fun _ => none) state128 (by decide +kernel)
  have checked129 : impossible state129 := replay [state128] ⟨checked128,True.intro⟩ (fun _ => none) state129 (by decide +kernel)
  have checked130 : impossible state130 := replay [] True.intro (fun _ => none) state130 (by decide +kernel)
  have checked131 : impossible state131 := replay [] True.intro (fun _ => none) state131 (by decide +kernel)
  have checked132 : impossible state132 := replay [] True.intro (fun _ => none) state132 (by decide +kernel)
  have checked133 : impossible state133 := replay [] True.intro (fun _ => none) state133 (by decide +kernel)
  have checked134 : impossible state134 := replay [] True.intro pick134 state134 (by decide +kernel)
  have checked135 : impossible state135 := replay [state131,state132,state133,state134] ⟨checked131,checked132,checked133,checked134,True.intro⟩ pick135 state135 (by decide +kernel)
  have checked136 : impossible state136 := replay [state130,state135] ⟨checked130,checked135,True.intro⟩ pick136 state136 (by decide +kernel)
  have checked137 : impossible state137 := replay [] True.intro pick137 state137 (by decide +kernel)
  have checked138 : impossible state138 := replay [state136,state137] ⟨checked136,checked137,True.intro⟩ pick138 state138 (by decide +kernel)
  have checked139 : impossible state139 := replay [] True.intro pick139 state139 (by decide +kernel)
  have checked140 : impossible state140 := replay [] True.intro (fun _ => none) state140 (by decide +kernel)
  have checked141 : impossible state141 := replay [state140] ⟨checked140,True.intro⟩ (fun _ => none) state141 (by decide +kernel)
  have checked142 : impossible state142 := replay [state141] ⟨checked141,True.intro⟩ pick142 state142 (by decide +kernel)
  have checked143 : impossible state143 := replay [] True.intro (fun _ => none) state143 (by decide +kernel)
  have checked144 : impossible state144 := replay [state143] ⟨checked143,True.intro⟩ pick144 state144 (by decide +kernel)
  have checked145 : impossible state145 := replay [] True.intro (fun _ => none) state145 (by decide +kernel)
  have checked146 : impossible state146 := replay [] True.intro (fun _ => none) state146 (by decide +kernel)
  have checked147 : impossible state147 := replay [] True.intro (fun _ => none) state147 (by decide +kernel)
  have checked148 : impossible state148 := replay [] True.intro (fun _ => none) state148 (by decide +kernel)
  have checked149 : impossible state149 := replay [state147,state148] ⟨checked147,checked148,True.intro⟩ pick149 state149 (by decide +kernel)
  have checked150 : impossible state150 := replay [] True.intro (fun _ => none) state150 (by decide +kernel)
  have checked151 : impossible state151 := replay [state144,state145,state146,state149,state150] ⟨checked144,checked145,checked146,checked149,checked150,True.intro⟩ pick151 state151 (by decide +kernel)
  have checked152 : impossible state152 := replay [] True.intro (fun _ => none) state152 (by decide +kernel)
  have checked153 : impossible state153 := replay [state152] ⟨checked152,True.intro⟩ pick153 state153 (by decide +kernel)
  have checked154 : impossible state154 := replay [state151,state153] ⟨checked151,checked153,True.intro⟩ pick154 state154 (by decide +kernel)
  have checked155 : impossible state155 := replay [] True.intro pick155 state155 (by decide +kernel)
  have checked156 : impossible state156 := replay [state155] ⟨checked155,True.intro⟩ pick156 state156 (by decide +kernel)
  have checked157 : impossible state157 := replay [state124,state129,state138,state139,state142,state154,state156] ⟨checked124,checked129,checked138,checked139,checked142,checked154,checked156,True.intro⟩ pick157 state157 (by decide +kernel)
  have checked158 : impossible state158 := replay [] True.intro pick158 state158 (by decide +kernel)
  have checked159 : impossible state159 := replay [state158] ⟨checked158,True.intro⟩ (fun _ => none) state159 (by decide +kernel)
  have checked160 : impossible state160 := replay [state157,state159] ⟨checked157,checked159,True.intro⟩ (fun _ => none) state160 (by decide +kernel)
  have checked161 : impossible state161 := replay [] True.intro (fun _ => none) state161 (by decide +kernel)
  have checked162 : impossible state162 := replay [] True.intro pick162 state162 (by decide +kernel)
  have checked163 : impossible state163 := replay [state162] ⟨checked162,True.intro⟩ (fun _ => none) state163 (by decide +kernel)
  have checked164 : impossible state164 := replay [] True.intro (fun _ => none) state164 (by decide +kernel)
  have checked165 : impossible state165 := replay [state164] ⟨checked164,True.intro⟩ pick165 state165 (by decide +kernel)
  have checked166 : impossible state166 := replay [state165] ⟨checked165,True.intro⟩ (fun _ => none) state166 (by decide +kernel)
  have checked167 : impossible state167 := replay [] True.intro (fun _ => none) state167 (by decide +kernel)
  have checked168 : impossible state168 := replay [state167] ⟨checked167,True.intro⟩ pick168 state168 (by decide +kernel)
  have checked169 : impossible state169 := replay [state168] ⟨checked168,True.intro⟩ (fun _ => none) state169 (by decide +kernel)
  have checked170 : impossible state170 := replay [] True.intro (fun _ => none) state170 (by decide +kernel)
  have checked171 : impossible state171 := replay [] True.intro (fun _ => none) state171 (by decide +kernel)
  have checked172 : impossible state172 := replay [] True.intro (fun _ => none) state172 (by decide +kernel)
  have checked173 : impossible state173 := replay [state172] ⟨checked172,True.intro⟩ (fun _ => none) state173 (by decide +kernel)
  have checked174 : impossible state174 := replay [state173] ⟨checked173,True.intro⟩ (fun _ => none) state174 (by decide +kernel)
  have checked175 : impossible state175 := replay [] True.intro (fun _ => none) state175 (by decide +kernel)
  have checked176 : impossible state176 := replay [state175] ⟨checked175,True.intro⟩ (fun _ => none) state176 (by decide +kernel)
  have checked177 : impossible state177 := replay [] True.intro (fun _ => none) state177 (by decide +kernel)
  have checked178 : impossible state178 := replay [state177] ⟨checked177,True.intro⟩ pick178 state178 (by decide +kernel)
  have checked179 : impossible state179 := replay [state176,state178] ⟨checked176,checked178,True.intro⟩ pick179 state179 (by decide +kernel)
  have checked180 : impossible state180 := replay [state179] ⟨checked179,True.intro⟩ (fun _ => none) state180 (by decide +kernel)
  have checked181 : impossible state181 := replay [state170,state171,state174,state180] ⟨checked170,checked171,checked174,checked180,True.intro⟩ pick181 state181 (by decide +kernel)
  have checked182 : impossible state182 := replay [state161,state163,state166,state169,state181] ⟨checked161,checked163,checked166,checked169,checked181,True.intro⟩ pick182 state182 (by decide +kernel)
  have checked183 : impossible state183 := replay [] True.intro (fun _ => none) state183 (by decide +kernel)
  have checked184 : impossible state184 := replay [] True.intro (fun _ => none) state184 (by decide +kernel)
  have checked185 : impossible state185 := replay [state182,state183,state184] ⟨checked182,checked183,checked184,True.intro⟩ pick185 state185 (by decide +kernel)
  have checked186 : impossible state186 := replay [] True.intro pick186 state186 (by decide +kernel)
  have checked187 : impossible state187 := replay [] True.intro (fun _ => none) state187 (by decide +kernel)
  have checked188 : impossible state188 := replay [state187] ⟨checked187,True.intro⟩ pick188 state188 (by decide +kernel)
  have checked189 : impossible state189 := replay [state186,state188] ⟨checked186,checked188,True.intro⟩ pick189 state189 (by decide +kernel)
  have checked190 : impossible state190 := replay [] True.intro pick190 state190 (by decide +kernel)
  have checked191 : impossible state191 := replay [state185,state189,state190] ⟨checked185,checked189,checked190,True.intro⟩ pick191 state191 (by decide +kernel)
  have checked192 : impossible state192 := replay [state191] ⟨checked191,True.intro⟩ (fun _ => none) state192 (by decide +kernel)
  have checked193 : impossible state193 := replay [] True.intro (fun _ => none) state193 (by decide +kernel)
  have checked194 : impossible state194 := replay [state192,state193] ⟨checked192,checked193,True.intro⟩ (fun _ => none) state194 (by decide +kernel)
  have checked195 : impossible state195 := replay [] True.intro pick195 state195 (by decide +kernel)
  have checked196 : impossible state196 := replay [] True.intro (fun _ => none) state196 (by decide +kernel)
  have checked197 : impossible state197 := replay [state196] ⟨checked196,True.intro⟩ (fun _ => none) state197 (by decide +kernel)
  have checked198 : impossible state198 := replay [state195,state197] ⟨checked195,checked197,True.intro⟩ (fun _ => none) state198 (by decide +kernel)
  have checked199 : impossible state199 := replay [state160,state194,state198] ⟨checked160,checked194,checked198,True.intro⟩ pick199 state199 (by decide +kernel)
  have checked200 : impossible state200 := replay [] True.intro (fun _ => none) state200 (by decide +kernel)
  have checked201 : impossible state201 := replay [] True.intro (fun _ => none) state201 (by decide +kernel)
  have checked202 : impossible state202 := replay [] True.intro (fun _ => none) state202 (by decide +kernel)
  have checked203 : impossible state203 := replay [state202] ⟨checked202,True.intro⟩ pick203 state203 (by decide +kernel)
  have checked204 : impossible state204 := replay [] True.intro (fun _ => none) state204 (by decide +kernel)
  have checked205 : impossible state205 := replay [state204] ⟨checked204,True.intro⟩ pick205 state205 (by decide +kernel)
  have checked206 : impossible state206 := replay [state205] ⟨checked205,True.intro⟩ pick206 state206 (by decide +kernel)
  have checked207 : impossible state207 := replay [state200,state201,state203,state206] ⟨checked200,checked201,checked203,checked206,True.intro⟩ pick207 state207 (by decide +kernel)
  have checked208 : impossible state208 := replay [state207] ⟨checked207,True.intro⟩ (fun _ => none) state208 (by decide +kernel)
  have checked209 : impossible state209 := replay [] True.intro (fun _ => none) state209 (by decide +kernel)
  have checked210 : impossible state210 := replay [state209] ⟨checked209,True.intro⟩ pick210 state210 (by decide +kernel)
  have checked211 : impossible state211 := replay [state210] ⟨checked210,True.intro⟩ pick211 state211 (by decide +kernel)
  have checked212 : impossible state212 := replay [] True.intro pick212 state212 (by decide +kernel)
  have checked213 : impossible state213 := replay [state211,state212] ⟨checked211,checked212,True.intro⟩ pick213 state213 (by decide +kernel)
  have checked214 : impossible state214 := replay [] True.intro pick214 state214 (by decide +kernel)
  have checked215 : impossible state215 := replay [state214] ⟨checked214,True.intro⟩ pick215 state215 (by decide +kernel)
  have checked216 : impossible state216 := replay [] True.intro (fun _ => none) state216 (by decide +kernel)
  have checked217 : impossible state217 := replay [state216] ⟨checked216,True.intro⟩ pick217 state217 (by decide +kernel)
  have checked218 : impossible state218 := replay [] True.intro (fun _ => none) state218 (by decide +kernel)
  have checked219 : impossible state219 := replay [state218] ⟨checked218,True.intro⟩ (fun _ => none) state219 (by decide +kernel)
  have checked220 : impossible state220 := replay [state215,state217,state219] ⟨checked215,checked217,checked219,True.intro⟩ (fun _ => none) state220 (by decide +kernel)
  have checked221 : impossible state221 := replay [] True.intro pick221 state221 (by decide +kernel)
  have checked222 : impossible state222 := replay [] True.intro pick222 state222 (by decide +kernel)
  have checked223 : impossible state223 := replay [] True.intro pick223 state223 (by decide +kernel)
  have checked224 : impossible state224 := replay [] True.intro pick224 state224 (by decide +kernel)
  have checked225 : impossible state225 := replay [] True.intro (fun _ => none) state225 (by decide +kernel)
  have checked226 : impossible state226 := replay [] True.intro pick226 state226 (by decide +kernel)
  have checked227 : impossible state227 := replay [] True.intro (fun _ => none) state227 (by decide +kernel)
  have checked228 : impossible state228 := replay [] True.intro (fun _ => none) state228 (by decide +kernel)
  have checked229 : impossible state229 := replay [state227,state228] ⟨checked227,checked228,True.intro⟩ (fun _ => none) state229 (by decide +kernel)
  have checked230 : impossible state230 := replay [] True.intro pick230 state230 (by decide +kernel)
  have checked231 : impossible state231 := replay [state229,state230] ⟨checked229,checked230,True.intro⟩ pick231 state231 (by decide +kernel)
  have checked232 : impossible state232 := replay [] True.intro (fun _ => none) state232 (by decide +kernel)
  have checked233 : impossible state233 := replay [state224,state225,state226,state231,state232] ⟨checked224,checked225,checked226,checked231,checked232,True.intro⟩ pick233 state233 (by decide +kernel)
  have checked234 : impossible state234 := replay [] True.intro (fun _ => none) state234 (by decide +kernel)
  have checked235 : impossible state235 := replay [state234] ⟨checked234,True.intro⟩ (fun _ => none) state235 (by decide +kernel)
  have checked236 : impossible state236 := replay [state235] ⟨checked235,True.intro⟩ pick236 state236 (by decide +kernel)
  have checked237 : impossible state237 := replay [] True.intro pick237 state237 (by decide +kernel)
  have checked238 : impossible state238 := replay [state233,state236,state237] ⟨checked233,checked236,checked237,True.intro⟩ pick238 state238 (by decide +kernel)
  have checked239 : impossible state239 := replay [] True.intro (fun _ => none) state239 (by decide +kernel)
  have checked240 : impossible state240 := replay [] True.intro pick240 state240 (by decide +kernel)
  have checked241 : impossible state241 := replay [state239,state240] ⟨checked239,checked240,True.intro⟩ pick241 state241 (by decide +kernel)
  have checked242 : impossible state242 := replay [] True.intro (fun _ => none) state242 (by decide +kernel)
  have checked243 : impossible state243 := replay [] True.intro (fun _ => none) state243 (by decide +kernel)
  have checked244 : impossible state244 := replay [] True.intro pick244 state244 (by decide +kernel)
  have checked245 : impossible state245 := replay [state244] ⟨checked244,True.intro⟩ (fun _ => none) state245 (by decide +kernel)
  have checked246 : impossible state246 := replay [state243,state245] ⟨checked243,checked245,True.intro⟩ (fun _ => none) state246 (by decide +kernel)
  have checked247 : impossible state247 := replay [] True.intro pick247 state247 (by decide +kernel)
  have checked248 : impossible state248 := replay [state241,state242,state246,state247] ⟨checked241,checked242,checked246,checked247,True.intro⟩ pick248 state248 (by decide +kernel)
  have checked249 : impossible state249 := replay [] True.intro pick249 state249 (by decide +kernel)
  have checked250 : impossible state250 := replay [state248,state249] ⟨checked248,checked249,True.intro⟩ (fun _ => none) state250 (by decide +kernel)
  have checked251 : impossible state251 := replay [state250] ⟨checked250,True.intro⟩ pick251 state251 (by decide +kernel)
  have checked252 : impossible state252 := replay [state222,state223,state238,state251] ⟨checked222,checked223,checked238,checked251,True.intro⟩ pick252 state252 (by decide +kernel)
  have checked253 : impossible state253 := replay [] True.intro (fun _ => none) state253 (by decide +kernel)
  have checked254 : impossible state254 := replay [] True.intro (fun _ => none) state254 (by decide +kernel)
  have checked255 : impossible state255 := replay [state254] ⟨checked254,True.intro⟩ (fun _ => none) state255 (by decide +kernel)
  have checked256 : impossible state256 := replay [state255] ⟨checked255,True.intro⟩ (fun _ => none) state256 (by decide +kernel)
  have checked257 : impossible state257 := replay [state256] ⟨checked256,True.intro⟩ pick257 state257 (by decide +kernel)
  have checked258 : impossible state258 := replay [] True.intro pick258 state258 (by decide +kernel)
  have checked259 : impossible state259 := replay [state258] ⟨checked258,True.intro⟩ (fun _ => none) state259 (by decide +kernel)
  have checked260 : impossible state260 := replay [] True.intro pick260 state260 (by decide +kernel)
  have checked261 : impossible state261 := replay [state260] ⟨checked260,True.intro⟩ (fun _ => none) state261 (by decide +kernel)
  have checked262 : impossible state262 := replay [] True.intro (fun _ => none) state262 (by decide +kernel)
  have checked263 : impossible state263 := replay [state257,state259,state261,state262] ⟨checked257,checked259,checked261,checked262,True.intro⟩ pick263 state263 (by decide +kernel)
  have checked264 : impossible state264 := replay [] True.intro (fun _ => none) state264 (by decide +kernel)
  have checked265 : impossible state265 := replay [state264] ⟨checked264,True.intro⟩ (fun _ => none) state265 (by decide +kernel)
  have checked266 : impossible state266 := replay [state265] ⟨checked265,True.intro⟩ pick266 state266 (by decide +kernel)
  have checked267 : impossible state267 := replay [] True.intro pick267 state267 (by decide +kernel)
  have checked268 : impossible state268 := replay [] True.intro (fun _ => none) state268 (by decide +kernel)
  have checked269 : impossible state269 := replay [] True.intro pick269 state269 (by decide +kernel)
  have checked270 : impossible state270 := replay [state269] ⟨checked269,True.intro⟩ pick270 state270 (by decide +kernel)
  have checked271 : impossible state271 := replay [] True.intro pick271 state271 (by decide +kernel)
  have checked272 : impossible state272 := replay [] True.intro pick272 state272 (by decide +kernel)
  have checked273 : impossible state273 := replay [] True.intro (fun _ => none) state273 (by decide +kernel)
  have checked274 : impossible state274 := replay [] True.intro (fun _ => none) state274 (by decide +kernel)
  have checked275 : impossible state275 := replay [state274] ⟨checked274,True.intro⟩ (fun _ => none) state275 (by decide +kernel)
  have checked276 : impossible state276 := replay [state273,state275] ⟨checked273,checked275,True.intro⟩ pick276 state276 (by decide +kernel)
  have checked277 : impossible state277 := replay [state276] ⟨checked276,True.intro⟩ pick277 state277 (by decide +kernel)
  have checked278 : impossible state278 := replay [] True.intro (fun _ => none) state278 (by decide +kernel)
  have checked279 : impossible state279 := replay [state278] ⟨checked278,True.intro⟩ (fun _ => none) state279 (by decide +kernel)
  have checked280 : impossible state280 := replay [] True.intro (fun _ => none) state280 (by decide +kernel)
  have checked281 : impossible state281 := replay [state279,state280] ⟨checked279,checked280,True.intro⟩ pick281 state281 (by decide +kernel)
  have checked282 : impossible state282 := replay [] True.intro (fun _ => none) state282 (by decide +kernel)
  have checked283 : impossible state283 := replay [] True.intro (fun _ => none) state283 (by decide +kernel)
  have checked284 : impossible state284 := replay [] True.intro pick284 state284 (by decide +kernel)
  have checked285 : impossible state285 := replay [state283,state284] ⟨checked283,checked284,True.intro⟩ pick285 state285 (by decide +kernel)
  have checked286 : impossible state286 := replay [state285] ⟨checked285,True.intro⟩ (fun _ => none) state286 (by decide +kernel)
  have checked287 : impossible state287 := replay [] True.intro pick287 state287 (by decide +kernel)
  have checked288 : impossible state288 := replay [state286,state287] ⟨checked286,checked287,True.intro⟩ pick288 state288 (by decide +kernel)
  have checked289 : impossible state289 := replay [state288] ⟨checked288,True.intro⟩ (fun _ => none) state289 (by decide +kernel)
  have checked290 : impossible state290 := replay [] True.intro (fun _ => none) state290 (by decide +kernel)
  have checked291 : impossible state291 := replay [state290] ⟨checked290,True.intro⟩ (fun _ => none) state291 (by decide +kernel)
  have checked292 : impossible state292 := replay [state291] ⟨checked291,True.intro⟩ pick292 state292 (by decide +kernel)
  have checked293 : impossible state293 := replay [] True.intro (fun _ => none) state293 (by decide +kernel)
  have checked294 : impossible state294 := replay [] True.intro (fun _ => none) state294 (by decide +kernel)
  have checked295 : impossible state295 := replay [state292,state293,state294] ⟨checked292,checked293,checked294,True.intro⟩ pick295 state295 (by decide +kernel)
  have checked296 : impossible state296 := replay [state295] ⟨checked295,True.intro⟩ pick296 state296 (by decide +kernel)
  have checked297 : impossible state297 := replay [state271,state272,state277,state281,state282,state289,state296] ⟨checked271,checked272,checked277,checked281,checked282,checked289,checked296,True.intro⟩ (fun _ => none) state297 (by decide +kernel)
  have checked298 : impossible state298 := replay [] True.intro (fun _ => none) state298 (by decide +kernel)
  have checked299 : impossible state299 := replay [] True.intro pick299 state299 (by decide +kernel)
  have checked300 : impossible state300 := replay [state298,state299] ⟨checked298,checked299,True.intro⟩ (fun _ => none) state300 (by decide +kernel)
  have checked301 : impossible state301 := replay [] True.intro (fun _ => none) state301 (by decide +kernel)
  have checked302 : impossible state302 := replay [state301] ⟨checked301,True.intro⟩ pick302 state302 (by decide +kernel)
  have checked303 : impossible state303 := replay [state302] ⟨checked302,True.intro⟩ pick303 state303 (by decide +kernel)
  have checked304 : impossible state304 := replay [state300,state303] ⟨checked300,checked303,True.intro⟩ pick304 state304 (by decide +kernel)
  have checked305 : impossible state305 := replay [] True.intro (fun _ => none) state305 (by decide +kernel)
  have checked306 : impossible state306 := replay [state305] ⟨checked305,True.intro⟩ pick306 state306 (by decide +kernel)
  have checked307 : impossible state307 := replay [] True.intro (fun _ => none) state307 (by decide +kernel)
  have checked308 : impossible state308 := replay [state307] ⟨checked307,True.intro⟩ pick308 state308 (by decide +kernel)
  have checked309 : impossible state309 := replay [state308] ⟨checked308,True.intro⟩ pick309 state309 (by decide +kernel)
  have checked310 : impossible state310 := replay [state309] ⟨checked309,True.intro⟩ pick310 state310 (by decide +kernel)
  have checked311 : impossible state311 := replay [] True.intro pick311 state311 (by decide +kernel)
  have checked312 : impossible state312 := replay [state310,state311] ⟨checked310,checked311,True.intro⟩ pick312 state312 (by decide +kernel)
  have checked313 : impossible state313 := replay [] True.intro (fun _ => none) state313 (by decide +kernel)
  have checked314 : impossible state314 := replay [state313] ⟨checked313,True.intro⟩ pick314 state314 (by decide +kernel)
  have checked315 : impossible state315 := replay [] True.intro (fun _ => none) state315 (by decide +kernel)
  have checked316 : impossible state316 := replay [state315] ⟨checked315,True.intro⟩ (fun _ => none) state316 (by decide +kernel)
  have checked317 : impossible state317 := replay [] True.intro (fun _ => none) state317 (by decide +kernel)
  have checked318 : impossible state318 := replay [state316,state317] ⟨checked316,checked317,True.intro⟩ pick318 state318 (by decide +kernel)
  have checked319 : impossible state319 := replay [state306,state312,state314,state318] ⟨checked306,checked312,checked314,checked318,True.intro⟩ (fun _ => none) state319 (by decide +kernel)
  have checked320 : impossible state320 := replay [] True.intro pick320 state320 (by decide +kernel)
  have checked321 : impossible state321 := replay [state297,state304,state319,state320] ⟨checked297,checked304,checked319,checked320,True.intro⟩ pick321 state321 (by decide +kernel)
  have checked322 : impossible state322 := replay [] True.intro pick322 state322 (by decide +kernel)
  have checked323 : impossible state323 := replay [] True.intro pick323 state323 (by decide +kernel)
  have checked324 : impossible state324 := replay [] True.intro (fun _ => none) state324 (by decide +kernel)
  have checked325 : impossible state325 := replay [] True.intro pick325 state325 (by decide +kernel)
  have checked326 : impossible state326 := replay [state325] ⟨checked325,True.intro⟩ (fun _ => none) state326 (by decide +kernel)
  have checked327 : impossible state327 := replay [state324,state326] ⟨checked324,checked326,True.intro⟩ pick327 state327 (by decide +kernel)
  have checked328 : impossible state328 := replay [state322,state323,state327] ⟨checked322,checked323,checked327,True.intro⟩ pick328 state328 (by decide +kernel)
  have checked329 : impossible state329 := replay [] True.intro pick329 state329 (by decide +kernel)
  have checked330 : impossible state330 := replay [] True.intro (fun _ => none) state330 (by decide +kernel)
  have checked331 : impossible state331 := replay [] True.intro (fun _ => none) state331 (by decide +kernel)
  have checked332 : impossible state332 := replay [state331] ⟨checked331,True.intro⟩ pick332 state332 (by decide +kernel)
  have checked333 : impossible state333 := replay [state263,state266,state267,state268,state270,state321,state328,state329,state330,state332] ⟨checked263,checked266,checked267,checked268,checked270,checked321,checked328,checked329,checked330,checked332,True.intro⟩ pick333 state333 (by decide +kernel)
  have checked334 : impossible state334 := replay [] True.intro pick334 state334 (by decide +kernel)
  have checked335 : impossible state335 := replay [state334] ⟨checked334,True.intro⟩ pick335 state335 (by decide +kernel)
  have checked336 : impossible state336 := replay [] True.intro (fun _ => none) state336 (by decide +kernel)
  have checked337 : impossible state337 := replay [state336] ⟨checked336,True.intro⟩ (fun _ => none) state337 (by decide +kernel)
  have checked338 : impossible state338 := replay [state333,state335,state337] ⟨checked333,checked335,checked337,True.intro⟩ (fun _ => none) state338 (by decide +kernel)
  have checked339 : impossible state339 := replay [] True.intro (fun _ => none) state339 (by decide +kernel)
  have checked340 : impossible state340 := replay [state338,state339] ⟨checked338,checked339,True.intro⟩ (fun _ => none) state340 (by decide +kernel)
  have checked341 : impossible state341 := replay [] True.intro (fun _ => none) state341 (by decide +kernel)
  have checked342 : impossible state342 := replay [] True.intro (fun _ => none) state342 (by decide +kernel)
  have checked343 : impossible state343 := replay [state341,state342] ⟨checked341,checked342,True.intro⟩ (fun _ => none) state343 (by decide +kernel)
  have checked344 : impossible state344 := replay [] True.intro pick344 state344 (by decide +kernel)
  have checked345 : impossible state345 := replay [state343,state344] ⟨checked343,checked344,True.intro⟩ (fun _ => none) state345 (by decide +kernel)
  have checked346 : impossible state346 := replay [state345] ⟨checked345,True.intro⟩ (fun _ => none) state346 (by decide +kernel)
  have checked347 : impossible state347 := replay [] True.intro (fun _ => none) state347 (by decide +kernel)
  have checked348 : impossible state348 := replay [state346,state347] ⟨checked346,checked347,True.intro⟩ (fun _ => none) state348 (by decide +kernel)
  have checked349 : impossible state349 := replay [state221,state252,state253,state340,state348] ⟨checked221,checked252,checked253,checked340,checked348,True.intro⟩ (fun _ => none) state349 (by decide +kernel)
  have checked350 : impossible state350 := replay [state208,state213,state220,state349] ⟨checked208,checked213,checked220,checked349,True.intro⟩ pick350 state350 (by decide +kernel)
  have checked351 : impossible state351 := replay [] True.intro (fun _ => none) state351 (by decide +kernel)
  have checked352 : impossible state352 := replay [state351] ⟨checked351,True.intro⟩ (fun _ => none) state352 (by decide +kernel)
  have checked353 : impossible state353 := replay [] True.intro pick353 state353 (by decide +kernel)
  have checked354 : impossible state354 := replay [] True.intro pick354 state354 (by decide +kernel)
  have checked355 : impossible state355 := replay [state353,state354] ⟨checked353,checked354,True.intro⟩ (fun _ => none) state355 (by decide +kernel)
  have checked356 : impossible state356 := replay [state352,state355] ⟨checked352,checked355,True.intro⟩ pick356 state356 (by decide +kernel)
  have checked357 : impossible state357 := replay [] True.intro (fun _ => none) state357 (by decide +kernel)
  have checked358 : impossible state358 := replay [state357] ⟨checked357,True.intro⟩ (fun _ => none) state358 (by decide +kernel)
  have checked359 : impossible state359 := replay [] True.intro (fun _ => none) state359 (by decide +kernel)
  have checked360 : impossible state360 := replay [state358,state359] ⟨checked358,checked359,True.intro⟩ pick360 state360 (by decide +kernel)
  have checked361 : impossible state361 := replay [state360] ⟨checked360,True.intro⟩ (fun _ => none) state361 (by decide +kernel)
  have checked362 : impossible state362 := replay [] True.intro pick362 state362 (by decide +kernel)
  have checked363 : impossible state363 := replay [state362] ⟨checked362,True.intro⟩ pick363 state363 (by decide +kernel)
  have checked364 : impossible state364 := replay [state361,state363] ⟨checked361,checked363,True.intro⟩ (fun _ => none) state364 (by decide +kernel)
  have checked365 : impossible state365 := replay [state364] ⟨checked364,True.intro⟩ pick365 state365 (by decide +kernel)
  have checked366 : impossible state366 := replay [] True.intro pick366 state366 (by decide +kernel)
  have checked367 : impossible state367 := replay [state366] ⟨checked366,True.intro⟩ pick367 state367 (by decide +kernel)
  have checked368 : impossible state368 := replay [] True.intro (fun _ => none) state368 (by decide +kernel)
  have checked369 : impossible state369 := replay [] True.intro (fun _ => none) state369 (by decide +kernel)
  have checked370 : impossible state370 := replay [state368,state369] ⟨checked368,checked369,True.intro⟩ pick370 state370 (by decide +kernel)
  have checked371 : impossible state371 := replay [] True.intro (fun _ => none) state371 (by decide +kernel)
  have checked372 : impossible state372 := replay [] True.intro pick372 state372 (by decide +kernel)
  have checked373 : impossible state373 := replay [] True.intro pick373 state373 (by decide +kernel)
  have checked374 : impossible state374 := replay [state373] ⟨checked373,True.intro⟩ pick374 state374 (by decide +kernel)
  have checked375 : impossible state375 := replay [state371,state372,state374] ⟨checked371,checked372,checked374,True.intro⟩ pick375 state375 (by decide +kernel)
  have checked376 : impossible state376 := replay [state375] ⟨checked375,True.intro⟩ (fun _ => none) state376 (by decide +kernel)
  have checked377 : impossible state377 := replay [] True.intro (fun _ => none) state377 (by decide +kernel)
  have checked378 : impossible state378 := replay [] True.intro (fun _ => none) state378 (by decide +kernel)
  have checked379 : impossible state379 := replay [] True.intro pick379 state379 (by decide +kernel)
  have checked380 : impossible state380 := replay [state379] ⟨checked379,True.intro⟩ (fun _ => none) state380 (by decide +kernel)
  have checked381 : impossible state381 := replay [state380] ⟨checked380,True.intro⟩ (fun _ => none) state381 (by decide +kernel)
  have checked382 : impossible state382 := replay [] True.intro pick382 state382 (by decide +kernel)
  have checked383 : impossible state383 := replay [] True.intro pick383 state383 (by decide +kernel)
  have checked384 : impossible state384 := replay [state377,state378,state381,state382,state383] ⟨checked377,checked378,checked381,checked382,checked383,True.intro⟩ pick384 state384 (by decide +kernel)
  have checked385 : impossible state385 := replay [] True.intro (fun _ => none) state385 (by decide +kernel)
  have checked386 : impossible state386 := replay [state376,state384,state385] ⟨checked376,checked384,checked385,True.intro⟩ pick386 state386 (by decide +kernel)
  have checked387 : impossible state387 := replay [state386] ⟨checked386,True.intro⟩ pick387 state387 (by decide +kernel)
  have checked388 : impossible state388 := replay [state370,state387] ⟨checked370,checked387,True.intro⟩ (fun _ => none) state388 (by decide +kernel)
  have checked389 : impossible state389 := replay [] True.intro pick389 state389 (by decide +kernel)
  have checked390 : impossible state390 := replay [] True.intro (fun _ => none) state390 (by decide +kernel)
  have checked391 : impossible state391 := replay [state390] ⟨checked390,True.intro⟩ (fun _ => none) state391 (by decide +kernel)
  have checked392 : impossible state392 := replay [state391] ⟨checked391,True.intro⟩ pick392 state392 (by decide +kernel)
  have checked393 : impossible state393 := replay [state392] ⟨checked392,True.intro⟩ (fun _ => none) state393 (by decide +kernel)
  have checked394 : impossible state394 := replay [] True.intro (fun _ => none) state394 (by decide +kernel)
  have checked395 : impossible state395 := replay [state389,state393,state394] ⟨checked389,checked393,checked394,True.intro⟩ pick395 state395 (by decide +kernel)
  have checked396 : impossible state396 := replay [state388,state395] ⟨checked388,checked395,True.intro⟩ (fun _ => none) state396 (by decide +kernel)
  have checked397 : impossible state397 := replay [state199,state350,state356,state365,state367,state396] ⟨checked199,checked350,checked356,checked365,checked367,checked396,True.intro⟩ (fun _ => none) state397 (by decide +kernel)
  have checked398 : impossible state398 := replay [] True.intro (fun _ => none) state398 (by decide +kernel)
  have checked399 : impossible state399 := replay [state398] ⟨checked398,True.intro⟩ (fun _ => none) state399 (by decide +kernel)
  have checked400 : impossible state400 := replay [] True.intro (fun _ => none) state400 (by decide +kernel)
  have checked401 : impossible state401 := replay [state400] ⟨checked400,True.intro⟩ pick401 state401 (by decide +kernel)
  have checked402 : impossible state402 := replay [state401] ⟨checked401,True.intro⟩ pick402 state402 (by decide +kernel)
  have checked403 : impossible state403 := replay [state402] ⟨checked402,True.intro⟩ (fun _ => none) state403 (by decide +kernel)
  have checked404 : impossible state404 := replay [state403] ⟨checked403,True.intro⟩ (fun _ => none) state404 (by decide +kernel)
  have checked405 : impossible state405 := replay [] True.intro (fun _ => none) state405 (by decide +kernel)
  have checked406 : impossible state406 := replay [state405] ⟨checked405,True.intro⟩ pick406 state406 (by decide +kernel)
  have checked407 : impossible state407 := replay [state404,state406] ⟨checked404,checked406,True.intro⟩ (fun _ => none) state407 (by decide +kernel)
  have checked408 : impossible state408 := replay [state399,state407] ⟨checked399,checked407,True.intro⟩ pick408 state408 (by decide +kernel)
  have checked409 : impossible state409 := replay [] True.intro (fun _ => none) state409 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state76,state89,state107,state111,state397,state408,state409] ⟨checked76,checked89,checked107,checked111,checked397,checked408,checked409,True.intro⟩ (fun _ => none) initial (by decide +kernel) C ha Q fit

end OMA.Suppliers103.Search

namespace OMA.Suppliers103.Search

/-- This prime alternative contradicts the exact product balance. -/
theorem branch_impossible {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h19 : 19∈P) (h31 : 31∈P)
    (h37 : 37∉P)
    (h47 : 47∈P) (h61 : 61∈P) (primeChoice : 103∈P) (other : 127∉P) : False := by
  have known : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact base (by decide)
  let C : Conditions a P := ⟨pr,known,ends,eqn,h13,h37,other⟩
  exact checkedInitial C ha core (start C)

end OMA.Suppliers103.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1.H2 := by
  intro a P
  exact @OMA.Suppliers103.Search.branch_impossible a P
