import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SeparateSuppliers.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Finset ℕ := {5,7,11,13,19,23,31,43,137,257,547}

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
  noNine : ∀ p ∈ P, p ∉ core → ¬9 ∣ p+1
  missing : ¬(47∈P ∧ 61∈P ∧ (103∈P ∨ 127∈P))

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

def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ×ℕ) :=
  (subsetProducts F).flatMap fun d =>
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

theorem shift_complete {P Q F x b K p} (D : Divisors P) (S : Prefix P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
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
  refine ⟨_,subset_complete F U sub,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,above_complete (by omega : 0<u) (by omega : x+1<2^e*u) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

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
  decide (s.cut<q ∧ q≠13 ∧ q∉core ∧ q≠37 ∧ ¬9∣q+1) && !(smallFactors.any (properFactor q)) &&
    !(properFactor q (factor q))

theorem keep_prime {a P Q s p} {C : Conditions a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core := fun hh => pQ (H.pref.init hh)
  have h : s.cut<p ∧ p≠13 ∧ p∉core ∧ p≠37 ∧ ¬9∣p+1 :=
    ⟨H.pref.cut p hp,fun eq => pQ (eq ▸ H.pref.init (by decide : 13∈core)),pc,
      fun eq => C.no37 (eq ▸ pP), C.noNine p pP pc⟩
  simp [keep,h,no]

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

def initial : State := ⟨3,[13,19,31],2,∏ p ∈ core, (p+1),∏ p ∈ core, p⟩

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
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
      · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
      · decide
      · decide
      · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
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
  (47 ∣ s.den ∧ 61 ∣ s.den ∧ (103 ∣ s.den ∨ 127 ∣ s.den))

theorem stop_sound (s : State) (hit : reached s=true) : impossible s := by
  intro a P C _ Q H
  obtain ⟨a47,a61,alt⟩ := of_decide_eq_true hit
  have member (p : ℕ) (pr : p.Prime) (hd : p ∣ s.den) : p∈P := by
    rw [H.product] at hd
    obtain ⟨q,hq,dv⟩ := (pr.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp hd
    have qP := H.pref.sub hq
    have eq := (Nat.prime_dvd_prime_iff_eq pr (C.primes q qP).1).mp dv
    exact eq ▸ qP
  apply C.missing
  exact ⟨member 47 (by decide) a47,member 61 (by decide) a61,
    alt.imp (member 103 (by decide)) (member 127 (by decide))⟩

/- Any returned value is checked for proper divisibility before skipping a number. -/

private def factorBlock0 (n : ℕ) : ℕ :=
  (if n < 80482813 then (if n < 48833023 then (if n < 2096767 then 337 else (if n < 26968063 then 233 else 643)) else (if n < 67096573 then (if n < 59054143 then 281 else 5851) else (if n < 79113343 then 397 else 8419))) else (if n < 198713341 then (if n < 129892351 then 307 else (if n < 193823743 then 227 else 2749)) else (if n < 633208831 then (if n < 536870911 then 1699 else 233) else (if n < 1574960887 then 1571 else 7607))))

private def factorBlock1 (n : ℕ) : ℕ :=
  1123

def witness (n : ℕ) : ℕ :=
  (if n < 3149921791 then factorBlock0 n else factorBlock1 n)

def savedStates : List State → Prop
  | [] => True
  | s::ss => impossible s ∧ savedStates ss

theorem saved_mem (front : List State) (saved : savedStates front) (t : State) (hm : t∈front) :
    impossible t := by
  induction front with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with eq|hr
    · subst t; exact @saved.1
    · exact @ih saved.2 hr

theorem replay (front : List State) (saved : savedStates front) (s : State)
    (completed : walk witness (fun t => (reached t || front.contains t)) 30 s = true) : impossible s := by
  intro a P C h Q fit
  exact walk_sound witness (fun t => (reached t || front.contains t))
    (fun t ht => by
      rcases Bool.or_eq_true_iff.mp ht with h|h
      · exact @stop_sound t h
      · exact @saved_mem front saved t (List.contains_iff_mem.mp h)) 30 s completed C h Q fit


private def state0 : State := ⟨4831,[191,487,751,1663,4831],0,27250182539882450492807141565860413440,13642465916221311014792669482249294805⟩

private def state1 : State := ⟨751,[13,151,191,487,751],0,3389137339098822664210643681280,1698101285409724330574583829685⟩

private def state2 : State := ⟨383,[13,47,61,151,383],0,18470621180125254317506560,9310223339354708088883565⟩

private def state3 : State := ⟨151,[13,47,61,151],1,48100575989909516451840,24308677126252501537555⟩

private def state4 : State := ⟨191,[13,19,47,61,191],0,60758622303043599728640,30748061795458462209755⟩

private def state5 : State := ⟨61,[13,19,47,61],1,316451157828352081920,160984616730149016805⟩

private def state6 : State := ⟨16777183,[127,191,823,991,4831,6152191,16777183],0,318717302452495574244762326480214808824637168189621445591040,159431527975866280665608969543413805243547840564019925591615⟩

private def state7 : State := ⟨6152191,[127,191,823,991,4831,524287,6152191],0,18997067830483087879632382077958661526549221144002560,9502878282716847081277528506627948520532191880127905⟩

private def state8 : State := ⟨4831,[127,191,751,823,991,4831],0,5889613223046069299953595973841044111360,2946159583091505874000288394233709954465⟩

private def state9 : State := ⟨1685503,[991,16381,115363,131071,190753,1048573,1685503],0,437189165466205590090985558383183118016352392391030716911356910568451940024320,218694764893180708589702109141370024309114453838854159489871316289875423535205⟩

private def state10 : State := ⟨190753,[823,991,16381,115363,131071,190753],0,471813757864469437468115486338096160306511376207870521507840,236015810611571727699626706610579678961638382121962644750985⟩

private def state11 : State := ⟨115363,[127,751,823,991,16381,115363],0,18870656992879283291055517251073659970323669319680,9439806832928175322505061449056343635254584499095⟩

private def state12 : State := ⟨388111,[151,751,823,991,16381,131071,388111],0,8321156918624517199462358997506127111868702678245703680,4162546814221041924797256447269527029923185428329390765⟩

private def state13 : State := ⟨131071,[127,151,191,751,823,991,16381,131071],0,21440091825618680173409631749356183554924100976640,10725145162649453184262379698770524488930191178115⟩

private def state14 : State := ⟨16381,[127,151,191,751,823,991,16381],0,163574919323872987162854246134614437522309120,81826988141155962678719012586846247369213565⟩

private def state15 : State := ⟨991,[127,151,191,751,823,991],0,1218876908742977918036754133659156480,609844666340613925481326515055622015⟩

private def state16 : State := ⟨4831,[127,191,751,823,3967,4831],0,23558452892184277199814383895364176445440,11793557079842587085932536891952701704705⟩

private def state17 : State := ⟨4831,[31,127,191,751,823,4831],0,5937110103877085987856447554275246080,2972915825521196643794438339287295615⟩

private def state18 : State := ⟨823,[31,127,151,191,751,823],0,1228706561232840643182211828285440,615383114369943416227372870893665⟩

private def state19 : State := ⟨6007,[103,127,191,991,4831,6007],0,42942713888423281983156801712180816773120,21503743153864733639270634731666944953185⟩

private def state20 : State := ⟨4831,[103,127,191,751,991,4831],0,7147588862919987014506791230389616640,3579780781399156590522829154597460455⟩

private def state21 : State := ⟨751,[31,103,127,151,191,751],0,1491148739360243499007538626560,747731609197987140008958530855⟩

private def state22 : State := ⟨823,[31,47,127,151,191,823],0,1633918299511756174444430622720,819418261477953949703559082415⟩

private def state23 : State := ⟨6121,[127,823,991,4831,6007,6121],0,2032375597467683226393157287475150395290582262459924480,1017982250699612627056687104253975903337675311345973465⟩

private def state24 : State := ⟨4831,[127,751,823,991,3061,4831],0,55256162790995084697947038911505512939367956480,27685998712432093044872663650670794853525739095⟩

private def state25 : State := ⟨3061,[127,151,751,823,991,3061],0,11435464153765539051727450105857929002352640,5730904308100205556794175874698984651940745⟩

private def state26 : State := ⟨823,[31,127,151,383,751,823],0,2457413122465681286364423656570880,1233988129862242557147035652106145⟩

private def state27 : State := ⟨383,[31,47,103,127,151,383],0,3965821115319796539913666560,1996508713149162893617801865⟩

private def state28 : State := ⟨751,[31,103,127,151,751],1,7766399684167934890664263680,3914825179047053089052138905⟩

private def state29 : State := ⟨151,[31,47,103,127,151],1,10327659154478636822691840,5212816483418179878897655⟩

private def state30 : State := ⟨191,[19,31,47,103,127,191],0,13045464195130909670768640,6593695022072002363373855⟩

private def state31 : State := ⟨281,[19,31,103,127,281],0,19160525536598523578941440,9700671734043102953445305⟩

private def state32 : State := ⟨607,[31,47,103,127,383,607],0,15863284461279186159654666240,8025700588619482625337786305⟩

private def state33 : State := ⟨751,[31,103,127,607,751],1,31065598736671739562657054720,15737078699877888907646677585⟩

private def state34 : State := ⟨607,[31,47,103,127,607],1,41310636617914547290767360,20954831824071756201926335⟩

private def state35 : State := ⟨127,[19,31,47,103,127],1,67945126016306821201920,34521963466345562111905⟩

private def state36 : State := ⟨151,[31,47,103,151],1,80684837144364350177280,41045799082032912432265⟩

private def state37 : State := ⟨103,[19,31,47,103],1,530821297002397040640,271826483986972930015⟩

private def state38 : State := ⟨151,[13,31,47,127,151],1,99304414946909969448960,50609868771050290086385⟩

private def state39 : State := ⟨47,[13,19,31,47],1,5104050932715356160,2639092077543426505⟩

private def state40 : State := ⟨127,[61,103,113,127],1,10004919805901179421982720,5062976471777020417816195⟩

private def state41 : State := ⟨4831,[127,191,487,823,3061,4831],0,8964430665560372783443535568089990131120865280,4490977801725346400290953392055289251800488445⟩

private def state42 : State := ⟨383,[61,103,127,151,191,383],0,983523636599309541898589306880,494921766317040359011510841045⟩

private def state43 : State := ⟨191,[61,103,127,151,191],1,2561259470310701932027576320,1292223932942664122745459115⟩

private def state44 : State := ⟨383,[61,103,127,151,383],1,5122518940621403864055152640,2591213436214870989589061995⟩

private def state45 : State := ⟨383,[19,61,103,127,191,383],0,6470550240784931196701245440,3277627591503578536500071795⟩

private def state46 : State := ⟨487,[19,103,127,191,487],1,8222990930997516729141166080,4167636128099850515079725755⟩

private def state47 : State := ⟨191,[19,61,103,127,191],1,16850391252044091658076160,8557774390348769024804365⟩

private def state48 : State := ⟨227,[61,103,127,227],1,20009839611802358843965440,10170758045074191458798905⟩

private def state49 : State := ⟨383,[19,61,103,127,383],1,33700782504088183316152320,17160353882217688672775245⟩

private def state50 : State := ⟨127,[19,61,103,127],2,87762454437729644052480,44805101520150623166515⟩

private def state51 : State := ⟨151,[61,103,151],2,104217914644803952312320,53272207319234205497195⟩

private def state52 : State := ⟨103,[19,61,103],2,685644175294762844160,352796074961815930445⟩

private def state53 : State := ⟨151,[13,61,127,151],2,128268202639758710538240,65685148830512078622755⟩

private def state54 : State := ⟨127,[13,19,61,127],2,843869754208938885120,435000985632530322005⟩

private def state55 : State := ⟨61,[13,19,61],2,6592732454757335040,3425204611279766315⟩

private def state56 : State := ⟨103,[19,31,103],2,11058777020883271680,5783542212488785745⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 60000000 in
theorem checkedInitial : impossible initial := by
  have checked0 : impossible state0 := replay [] True.intro state0 (by decide +kernel)
  have checked1 : impossible state1 := replay [state0] ⟨checked0,True.intro⟩ state1 (by decide +kernel)
  have checked2 : impossible state2 := replay [] True.intro state2 (by decide +kernel)
  have checked3 : impossible state3 := replay [state1,state2] ⟨checked1,checked2,True.intro⟩ state3 (by decide +kernel)
  have checked4 : impossible state4 := replay [] True.intro state4 (by decide +kernel)
  have checked5 : impossible state5 := replay [state3,state4] ⟨checked3,checked4,True.intro⟩ state5 (by decide +kernel)
  have checked6 : impossible state6 := replay [] True.intro state6 (by decide +kernel)
  have checked7 : impossible state7 := replay [state6] ⟨checked6,True.intro⟩ state7 (by decide +kernel)
  have checked8 : impossible state8 := replay [state7] ⟨checked7,True.intro⟩ state8 (by decide +kernel)
  have checked9 : impossible state9 := replay [] True.intro state9 (by decide +kernel)
  have checked10 : impossible state10 := replay [state9] ⟨checked9,True.intro⟩ state10 (by decide +kernel)
  have checked11 : impossible state11 := replay [state10] ⟨checked10,True.intro⟩ state11 (by decide +kernel)
  have checked12 : impossible state12 := replay [] True.intro state12 (by decide +kernel)
  have checked13 : impossible state13 := replay [state12] ⟨checked12,True.intro⟩ state13 (by decide +kernel)
  have checked14 : impossible state14 := replay [state11,state13] ⟨checked11,checked13,True.intro⟩ state14 (by decide +kernel)
  have checked15 : impossible state15 := replay [state8,state14] ⟨checked8,checked14,True.intro⟩ state15 (by decide +kernel)
  have checked16 : impossible state16 := replay [] True.intro state16 (by decide +kernel)
  have checked17 : impossible state17 := replay [] True.intro state17 (by decide +kernel)
  have checked18 : impossible state18 := replay [state15,state16,state17] ⟨checked15,checked16,checked17,True.intro⟩ state18 (by decide +kernel)
  have checked19 : impossible state19 := replay [] True.intro state19 (by decide +kernel)
  have checked20 : impossible state20 := replay [state19] ⟨checked19,True.intro⟩ state20 (by decide +kernel)
  have checked21 : impossible state21 := replay [state18,state20] ⟨checked18,checked20,True.intro⟩ state21 (by decide +kernel)
  have checked22 : impossible state22 := replay [] True.intro state22 (by decide +kernel)
  have checked23 : impossible state23 := replay [] True.intro state23 (by decide +kernel)
  have checked24 : impossible state24 := replay [state23] ⟨checked23,True.intro⟩ state24 (by decide +kernel)
  have checked25 : impossible state25 := replay [state24] ⟨checked24,True.intro⟩ state25 (by decide +kernel)
  have checked26 : impossible state26 := replay [state25] ⟨checked25,True.intro⟩ state26 (by decide +kernel)
  have checked27 : impossible state27 := replay [state26] ⟨checked26,True.intro⟩ state27 (by decide +kernel)
  have checked28 : impossible state28 := replay [] True.intro state28 (by decide +kernel)
  have checked29 : impossible state29 := replay [state21,state22,state27,state28] ⟨checked21,checked22,checked27,checked28,True.intro⟩ state29 (by decide +kernel)
  have checked30 : impossible state30 := replay [] True.intro state30 (by decide +kernel)
  have checked31 : impossible state31 := replay [] True.intro state31 (by decide +kernel)
  have checked32 : impossible state32 := replay [] True.intro state32 (by decide +kernel)
  have checked33 : impossible state33 := replay [] True.intro state33 (by decide +kernel)
  have checked34 : impossible state34 := replay [state33] ⟨checked33,True.intro⟩ state34 (by decide +kernel)
  have checked35 : impossible state35 := replay [state29,state30,state31,state32,state34] ⟨checked29,checked30,checked31,checked32,checked34,True.intro⟩ state35 (by decide +kernel)
  have checked36 : impossible state36 := replay [] True.intro state36 (by decide +kernel)
  have checked37 : impossible state37 := replay [state35,state36] ⟨checked35,checked36,True.intro⟩ state37 (by decide +kernel)
  have checked38 : impossible state38 := replay [] True.intro state38 (by decide +kernel)
  have checked39 : impossible state39 := replay [state5,state37,state38] ⟨checked5,checked37,checked38,True.intro⟩ state39 (by decide +kernel)
  have checked40 : impossible state40 := replay [] True.intro state40 (by decide +kernel)
  have checked41 : impossible state41 := replay [] True.intro state41 (by decide +kernel)
  have checked42 : impossible state42 := replay [state41] ⟨checked41,True.intro⟩ state42 (by decide +kernel)
  have checked43 : impossible state43 := replay [state42] ⟨checked42,True.intro⟩ state43 (by decide +kernel)
  have checked44 : impossible state44 := replay [] True.intro state44 (by decide +kernel)
  have checked45 : impossible state45 := replay [] True.intro state45 (by decide +kernel)
  have checked46 : impossible state46 := replay [] True.intro state46 (by decide +kernel)
  have checked47 : impossible state47 := replay [state45,state46] ⟨checked45,checked46,True.intro⟩ state47 (by decide +kernel)
  have checked48 : impossible state48 := replay [] True.intro state48 (by decide +kernel)
  have checked49 : impossible state49 := replay [] True.intro state49 (by decide +kernel)
  have checked50 : impossible state50 := replay [state43,state44,state47,state48,state49] ⟨checked43,checked44,checked47,checked48,checked49,True.intro⟩ state50 (by decide +kernel)
  have checked51 : impossible state51 := replay [] True.intro state51 (by decide +kernel)
  have checked52 : impossible state52 := replay [state40,state50,state51] ⟨checked40,checked50,checked51,True.intro⟩ state52 (by decide +kernel)
  have checked53 : impossible state53 := replay [] True.intro state53 (by decide +kernel)
  have checked54 : impossible state54 := replay [state53] ⟨checked53,True.intro⟩ state54 (by decide +kernel)
  have checked55 : impossible state55 := replay [state52,state54] ⟨checked52,checked54,True.intro⟩ state55 (by decide +kernel)
  have checked56 : impossible state56 := replay [] True.intro state56 (by decide +kernel)
  intro a P C ha Q fit
  exact replay [state39,state55,state56] ⟨checked39,checked55,checked56,True.intro⟩ initial (by decide +kernel) C ha Q fit

end OMA.SeparateSuppliers.Search

namespace OMA.SeparateSuppliers.Search

/-- In the two-supplier case with 37 absent, both 47 and 61 are compulsory.
Exactly one of the shift 103 = 8·13−1 and the Mersenne prime 127 occurs. -/
theorem small_prime_alternatives {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : ({11,23,43,137,257,547} : Finset ℕ) ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h19 : 19∈P) (h31 : 31∈P)
    (h37 : 37∉P)
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) :
    47∈P ∧ 61∈P ∧ ((103∈P ∧ 127∉P) ∨ (127∈P ∧ 103∉P)) := by
  have known : core⊆P := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact base (by decide)
  have noNine : ∀ p∈P, p∉core → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  have yes : 47∈P ∧ 61∈P ∧ (103∈P ∨ 127∈P) := by
    by_contra miss
    let C : Conditions a P := ⟨pr,known,ends,eqn,h13,h37,noNine,miss⟩
    exact checkedInitial C ha core (start C)
  have excl (h103 : 103∈P) (h127 : 127∈P) : False := by
    let V : Finset ℕ := insert 47 (insert 61 (insert 103 (insert 127 core)))
    have sub : V⊆P := Finset.insert_subset yes.1 (Finset.insert_subset yes.2.1
      (Finset.insert_subset h103 (Finset.insert_subset h127 known)))
    have big : upper ≤ ∏ p∈V, ab p := by decide +kernel
    have comp := Finset.prod_le_prod_of_subset_of_one_le (f := ab) sub
      (fun p _ => by unfold ab; positivity) (fun p hp _ => by
        have pos : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
        unfold ab
        apply (le_div_iff₀ pos).2
        linarith)
    exact (not_lt_of_ge (big.trans comp)) (mass_interval_basic pr eqn ha).2
  tauto

end OMA.SeparateSuppliers.Search


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1.H1 := by
  intro a P
  exact @OMA.SeparateSuppliers.Search.small_prime_alternatives a P
