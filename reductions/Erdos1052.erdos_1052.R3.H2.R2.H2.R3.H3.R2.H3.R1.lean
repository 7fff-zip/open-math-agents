import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2

/-! For large binary exponent, four simple odd primes force the support 3,5,7,13 and one of three exact squares. A rational product bound controls every ordered tail when more simple primes occur. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula)

/-- Bound the four-simple-prime case with the forced square and its prime divisor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 12≤n.factorization 2 →
    Even (n.factorization 2) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    (∃ r : ℕ, ((r=11 ∧ 2≤n.factorization 61) ∨ (r=19 ∧ 2≤n.factorization 181)) ∧
      n.factorization r=2 ∧ ∃ q ∈ n.primeFactors, q≠2 ∧ q∉({3,5,7,13}:Finset ℕ) ∧
        3≤n.factorization q ∧ Odd (n.factorization q) ∧ r∣1+q^n.factorization q) →
    (n.factorization 17=2 → 4∣n.factorization 2) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    n.primeFactors.card≤K

/-- Bound the case with at least five simple odd primes subject to every ordered-tail inequality. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 12≤n.factorization 2 →
    let S := ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))
    5≤S.card →
    (∀ h : S.Nonempty, 4*(S.min' h-1)<5*S.card) →
    (∀ b : ℕ, Odd b → 2≤b →
      (((8192/4097)/(307/250):ℚ)^2)*((b:ℚ)-1) ≤
        (∏ p ∈ S.filter (fun p => p<b),(((p:ℚ)^2+p)/((p:ℚ)^2+1)))^2 *
        (((b:ℚ)-1)+2*(S.filter (fun p => b≤p)).card)) →
    n.primeFactors.card≤K

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2.H3 := by
  let squareWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let envelope (p : ℕ) : ℚ := 1+1/(2*(p:ℚ))

  have jump {b p : ℕ} (bpos : 0<b) (h : b+2≤p) :
      squareWeight p * envelope p ≤ envelope b := by
    have b' : (0:ℚ)<b := by exact_mod_cast bpos
    have p' : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have le : (b:ℚ)+2≤p := by exact_mod_cast h
    dsimp only [squareWeight, envelope]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sq_nonneg (p:ℚ)),
      mul_nonneg (sub_nonneg.mpr le) p'.le, sq_nonneg ((p:ℚ)-b)]

  have tail {T : Finset ℕ} {b : ℕ} (bo : Odd b) (bp : 0<b)
      (hs : ∀ p ∈ T, Odd p ∧ b<p) : (∏ p ∈ T,squareWeight p) ≤ envelope b := by
    induction T using Finset.induction_on_min generalizing b with
    | empty => simp only [Finset.prod_empty]; exact le_add_of_nonneg_right (by positivity)
    | insert p T lt ih =>
      have np : p∉T := fun h => (lt_irrefl p) (lt p h)
      rw [Finset.prod_insert np]
      obtain ⟨op,bp'⟩ := hs p (Finset.mem_insert_self ..)
      have rest := ih op (show 0<p by omega) (fun q hq => ⟨(hs q (Finset.mem_insert_of_mem hq)).1,lt q hq⟩)
      refine (mul_le_mul_of_nonneg_left rest (by dsimp only [squareWeight]; positivity)).trans (jump bp ?_)
      obtain ⟨i,hi⟩ := bo
      obtain ⟨k,hk⟩ := op
      omega

  have split_le {P L : Finset ℕ} {b : ℕ} {f : ℕ → ℚ}
      (bo : Odd b) (bp : 0<b) (np : ∀ p ∈ P,Odd p) (small : ∀ p ∈ P,p≤b → p ∈ L)
      (nn : ∀ p, 1≤f p) (big : ∀ p ∈ P,b<p → f p ≤ squareWeight p) :
      (∏ p ∈ P,f p) ≤ (∏ p ∈ L,f p)*envelope b := by
    classical
    have inc : P∩L ⊆ P := Finset.inter_subset_left
    have large (p : ℕ) (hp : p∈P\(P∩L)) : p∈P ∧ b<p := by
      obtain ⟨h,m⟩ := Finset.mem_sdiff.mp hp
      exact ⟨h,lt_of_not_ge (fun z => m (Finset.mem_inter.mpr ⟨h,small p h z⟩))⟩
    rw [←Finset.prod_sdiff (f:=f) inc,mul_comm]
    apply mul_le_mul
    · exact Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right) (fun p _ => zero_le_one.trans (nn p)) (fun p _ _ => nn p)
    · exact (Finset.prod_le_prod (fun p _ => zero_le_one.trans (nn p))
        (fun p hp => big p (large p hp).1 (large p hp).2)).trans
        (tail bo bp (fun p hp => ⟨np p (large p hp).1,(large p hp).2⟩))
    · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (nn p))
    · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (nn p))

  let small : Finset ℕ := {3,5,7,11,13,17,19,23,29,31}
  let bonus (p : ℕ) : ℚ := ((p:ℚ)^2+p)/((p:ℚ)^2+1)
  let Q (S : Finset ℕ) : ℚ := (307/250:ℚ)*(∏ p ∈ S,bonus p)*(32/31)^(4-S.card)
  have include_small (p : ℕ) (pr : p.Prime) (ne : p≠2) (bound : p≤31) : p∈small := by
    have check : ∀ t : Fin 32,t.val.Prime → t.val≠2 → t.val∈small := by decide +kernel
    exact check ⟨p,by omega⟩ pr ne

  have finite_cases (T : Finset ℕ) (sub : T⊆small) (hc : T.card≤4) (h : 8192/4097 ≤ Q T) :
      T={3,5,7,11} ∨ T={3,5,7,13} ∨ T={3,5,7,17} := by
    have cert : ∀ t ∈ small.powerset,t.card≤4 → 8192/4097 ≤ Q t →
      t={3,5,7,11} ∨ t={3,5,7,13} ∨ t={3,5,7,17} := by decide +kernel
    exact cert T (Finset.mem_powerset.mpr sub) hc h

  have base : ((∏ p ∈ small,(1+1/(p:ℚ)^2))*(1+1/(2*31))) ≤ (307/250:ℚ) := by decide +kernel

  let abundance (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have full (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
      (∏ p ∈ n.primeFactors,abundance n p)=2 := by
    have f := congrArg (fun m : ℕ => (m:ℚ)) (ucnt1052_formula n hn)
    push_cast at f
    have prod : (∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p) = n := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn.2.ne'
    have div (p : ℕ) (h : p ∈ n.primeFactors) :
        abundance n p = (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      have pp : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
      dsimp only [abundance]
      field_simp
      ring
    rw [Finset.prod_congr rfl div,Finset.prod_div_distrib,f,prod]
    have nn : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp

  have odd_lower (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2) :
      8192/4097 ≤ ∏ p ∈ n.primeFactors.erase 2,abundance n p := by
    have mem : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
    have eq := full n hn
    rw [←Finset.mul_prod_erase n.primeFactors (abundance n) mem] at eq
    have lb : (4096:ℚ) ≤ 2^n.factorization 2 :=
      (by norm_num : (4096:ℚ)≤2^12).trans (pow_le_pow_right₀ (by norm_num) a)
    have wb : abundance n 2 ≤ 1+1/(4096:ℚ) := by
      dsimp only [abundance]
      exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4096) lb)
    have non : 0≤∏ p ∈ n.primeFactors.erase 2,abundance n p :=
      Finset.prod_nonneg (fun p _ => by dsimp only [abundance]; positivity)
    have b := mul_le_mul_of_nonneg_right wb non
    rw [eq] at b
    linarith

  let oddPrimes (n : ℕ) := n.primeFactors.erase 2
  let simple (n : ℕ) := (oddPrimes n).filter (fun p => n.factorization p=1)

  have bonus_nonneg (p : ℕ) : 0≤bonus p := by dsimp only [bonus]; positivity

  have exact_bonus {p : ℕ} (pp : 0<p) : squareWeight p * bonus p = 1+1/(p:ℚ) := by
    have pos : (0:ℚ)<p := by exact_mod_cast pp
    dsimp only [squareWeight, bonus]
    field_simp


  have decompose (n : ℕ) :
      (∏ p ∈ oddPrimes n,abundance n p) ≤ (∏ p ∈ oddPrimes n,squareWeight p)*(∏ p ∈ simple n,bonus p) := by
    have eq : (∏ p ∈ simple n,bonus p) =
      ∏ p ∈ oddPrimes n,if n.factorization p=1 then bonus p else 1 := by simp only [simple,Finset.prod_filter]
    rw [eq,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun p _ => by dsimp [abundance]; positivity)
    intro p h
    have pf := Finset.mem_of_mem_erase (show p∈n.primeFactors.erase 2 from h)
    have pr := Nat.prime_of_mem_primeFactors pf
    have pp : (0:ℚ)<p := by exact_mod_cast pr.pos
    by_cases one : n.factorization p=1
    · simp only [one,if_true,exact_bonus pr.pos,abundance,pow_one,le_refl]
    · rw [if_neg one,mul_one]
      have ne : n.factorization p≠0 := Finsupp.mem_support_iff.mp pf
      have ee : 2≤n.factorization p := by omega
      dsimp [squareWeight,abundance]
      exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity : (0:ℚ)<(p:ℚ)^2)
        (pow_le_pow_right₀ (by exact_mod_cast pr.one_le) ee))

  have base_bound (n : ℕ) : (∏ p ∈ oddPrimes n,squareWeight p) ≤ 307/250 := by
    have hp (p : ℕ) (m : p∈oddPrimes n) := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase m)
    refine (split_le (P:=oddPrimes n) (L:=small) (b:=31) (f:=squareWeight) (by decide) (by decide)
      (fun p m => (hp p m).odd_of_ne_two (Finset.ne_of_mem_erase m))
      (fun p m h => include_small p (hp p m) (Finset.ne_of_mem_erase m) h)
      (fun p => le_add_of_nonneg_right (by positivity)) (fun _ _ _ => le_rfl)).trans base

  have screen (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) :
      simple n={3,5,7,11} ∨ simple n={3,5,7,13} ∨ simple n={3,5,7,17} := by
    let S := simple n
    change S.card≤4 at hc
    let T := S∩small
    have sub : T⊆S := Finset.inter_subset_left
    have ct := (Finset.card_le_card sub).trans hc
    have bound {p : ℕ} (m : p∈S\T) : bonus p ≤ 32/31 := by
      obtain ⟨ms,mt⟩ := Finset.mem_sdiff.mp m
      obtain ⟨hp,_⟩ := Finset.mem_filter.mp (show p∈simple n from ms)
      have pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have above : 31<p := lt_of_not_ge (fun le => mt (Finset.mem_inter.mpr
        ⟨ms,include_small p pr (Finset.ne_of_mem_erase hp) le⟩))
      have pos : (31:ℚ)<p := by exact_mod_cast above
      dsimp [bonus]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr pos.le) (show (0:ℚ)≤p by positivity)]
    have c : (S\T).card≤4-T.card := by rw [Finset.card_sdiff_of_subset sub]; omega
    have pro : (∏ p ∈ S\T,bonus p) ≤ (32/31:ℚ)^(4-T.card) := by
      calc
        _ ≤ ∏ _p ∈ S\T,(32/31:ℚ) := Finset.prod_le_prod (fun p _ => bonus_nonneg p) (fun _ m => bound m)
        _ = (32/31:ℚ)^(S\T).card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) c
    have h := (odd_lower n hn a).trans (decompose n)
    change _ ≤ _*(∏ p ∈ S,bonus p) at h
    rw [←Finset.prod_sdiff (f:=bonus) sub] at h
    have lo : 8192/4097 ≤ Q T := by
      dsimp only [Q]
      rw [mul_assoc,mul_comm (∏ p ∈ T,bonus p)]
      exact h.trans (mul_le_mul (base_bound n) (mul_le_mul_of_nonneg_right pro
        (Finset.prod_nonneg (fun p _ => bonus_nonneg p)))
        (mul_nonneg (Finset.prod_nonneg (fun p _ => bonus_nonneg p))
          (Finset.prod_nonneg (fun p _ => bonus_nonneg p))) (by norm_num))
    have opts := finite_cases T Finset.inter_subset_right ct lo
    have four : T.card=4 := by rcases opts with z|z|z <;> rw [z] <;> decide
    have eq : S=T := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    rwa [show simple n=T from eq]

  have collapse (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) : simple n={3,5,7,13} := by
    have m {p : ℕ} (hp : p∈simple n) : p∈n.primeFactors ∧ n.factorization p=1 := by
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_of_mem_erase hm,he⟩
    have exclude (p : ℕ) (ne : 5≠p) (dp : 3∣1+p)
        (t : 3∈simple n) (f : 5∈simple n) (u : p∈simple n) : False := by
      let F := fun q : ℕ => 1+q^n.factorization q
      have eq := ucnt1052_formula n hn
      have incl : ({5,p}:Finset ℕ) ⊆ n.primeFactors := by
        intro q h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact (m f).1
        · exact Finset.mem_singleton.mp h ▸ (m u).1
      have div : (1+5)*(1+p) ∣ 2*n := by
        rw [←eq]
        have hd := Finset.prod_dvd_prod_of_subset ({5,p}:Finset ℕ) n.primeFactors F incl
        simpa [Finset.prod_pair ne,F,(m f).2,(m u).2] using hd
      have nine : 3^2∣2*n := ((Nat.mul_dvd_mul (by decide : 3∣1+5) dp)).trans div
      have v := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp nine
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,(m t).2] at v
      norm_num at v
    rcases screen n hn a hc with z|z|z
    · exact (exclude 11 (by decide) (by decide) (z ▸ by decide) (z ▸ by decide) (z ▸ by decide)).elim
    · exact z
    · exact (exclude 17 (by decide) (by decide) (z ▸ by decide) (z ▸ by decide) (z ▸ by decide)).elim

  let core : Finset ℕ := {3,5,7,13}
  let suspects : Finset ℕ := {11,17,19}
  let initial : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
  let suspectsB : Finset ℕ := {11,19,23}
  let initialB : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199}
  let weighted (suspects : Finset ℕ) (p : ℕ) : ℚ :=
    if p∈core then 1+1/(p:ℚ) else if p∈suspects then 1+1/(p:ℚ)^3 else squareWeight p

  have square_sieve (suspects initial : Finset ℕ) (b : ℕ) (bo : Odd b) (bp : 0<b)
      (subcore : ∀ p ∈ core,p≤b) (subsus : ∀ p ∈ suspects,p≤b)
      (covers : ∀ p : ℕ, p.Prime → p≠2 → p≤b → p∈initial)
      (certificate : (∏ p ∈ initial,weighted suspects p)*envelope b < 8192/4097)
      (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) :
      simple n=core ∧ ∃ p ∈ suspects,n.factorization p=2 := by
    have eq : simple n=core := collapse n hn a hc
    refine ⟨eq,?_⟩
    by_contra! no
    have cap (p : ℕ) (hp : p∈oddPrimes n) : abundance n p ≤ weighted suspects p := by
      have pf := Finset.mem_of_mem_erase (show p∈n.primeFactors.erase 2 from hp)
      have pr := Nat.prime_of_mem_primeFactors pf
      have pp : (0:ℚ)<p := by exact_mod_cast pr.pos
      have one : (1:ℚ)≤p := by exact_mod_cast pr.one_le
      have nz : n.factorization p≠0 := Finsupp.mem_support_iff.mp pf
      by_cases h : p∈core
      · have mem : p∈simple n := eq ▸ h
        have ee := (Finset.mem_filter.mp mem).2
        simp [weighted,h,abundance,ee]
      · have x : n.factorization p≠1 := fun e => h (eq ▸ (Finset.mem_filter.mpr ⟨hp,e⟩ : p∈simple n))
        dsimp only [weighted, abundance]
        rw [if_neg h]
        split_ifs with ht
        · have ne := no p ht
          exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by omega : 3≤n.factorization p)))
        · exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by omega : 2≤n.factorization p)))
    have pos (p : ℕ) : 1≤weighted suspects p := by
      dsimp only [weighted]
      split_ifs <;> exact le_add_of_nonneg_right (by positivity)
    have pr (p : ℕ) (m : p∈oddPrimes n) := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase m)
    have sub (p : ℕ) (m : p∈oddPrimes n) (h : p≤b) : p∈initial :=
      covers p (pr p m) (Finset.ne_of_mem_erase m) h
    have tail_eq (p : ℕ) (_ : p∈oddPrimes n) (h : b<p) : weighted suspects p ≤ squareWeight p := by
      have h1 : p∉core := fun m => (not_le_of_gt h) (subcore p m)
      have h2 : p∉suspects := fun m => (not_le_of_gt h) (subsus p m)
      simp [weighted,h1,h2]
    have upper := split_le bo bp
      (fun p m => (pr p m).odd_of_ne_two (Finset.ne_of_mem_erase m)) sub pos tail_eq
    have total := (odd_lower n hn a).trans ((Finset.prod_le_prod
      (fun p _ => by dsimp [abundance]; positivity) cap).trans upper)
    exact (not_lt_of_ge total) certificate

  have must_square (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) :
      simple n=core ∧ ∃ p ∈ suspects,n.factorization p=2 := by
    apply square_sieve suspects initial 97 (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) n hn a hc
    intro p pr ne hp
    have table : ∀ q : Fin 98,q.val.Prime → q.val≠2 → q.val∈initial := by decide +kernel
    exact table ⟨p,by omega⟩ pr ne

  have must_squareB (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) :
      simple n=core ∧ ∃ p ∈ suspectsB,n.factorization p=2 := by
    apply square_sieve suspectsB initialB 199 (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) n hn a hc
    intro p pr ne hp
    have table : ∀ q : Fin 200,q.val.Prime → q.val≠2 → q.val∈initialB := by decide +kernel
    exact table ⟨p,by omega⟩ pr ne

  have exclude_supplier {n c f p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime)
      (two : ¬c∣2) (ec : n.factorization c=1) (fm : f∈n.primeFactors)
      (pm : p∈n.primeFactors) (ne : f≠p) (df : c∣1+f^n.factorization f) :
      ¬c∣1+p^n.factorization p := by
    intro dp
    let g (t : ℕ) := 1+t^n.factorization t
    have sub : ({f,p}:Finset ℕ)⊆n.primeFactors := by
      intro q h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact fm
      · exact Finset.mem_singleton.mp h ▸ pm
    have dv := Finset.prod_dvd_prod_of_subset ({f,p}:Finset ℕ) n.primeFactors g sub
    rw [Finset.prod_pair ne] at dv
    have d : c^2∣2*n := by
      rw [←ucnt1052_formula n hn,pow_two]
      exact (Nat.mul_dvd_mul df dp).trans dv
    have v := (pc.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.2.ne')).mp d
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,ec,
      Nat.factorization_eq_zero_of_not_dvd two] at v
    omega

  have flags (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (eq : simple n=core) :
      Even (n.factorization 2) ∧ (∀ q ∈ n.primeFactors, q∉core →
        ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) := by
    have simple_mem {p : ℕ} (hp : p∈core) : p∈n.primeFactors ∧ n.factorization p=1 := by
      obtain ⟨m,v⟩ := Finset.mem_filter.mp (show p∈simple n from eq ▸ hp)
      exact ⟨Finset.mem_of_mem_erase m,v⟩
    have three := simple_mem (p:=3) (by decide)
    have five := simple_mem (p:=5) (by decide)
    have seven := simple_mem (p:=7) (by decide)
    have thirteen := simple_mem (p:=13) (by decide)
    have restrictions (q : ℕ) (m : q∈n.primeFactors) (h : q∉core) :
        ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q := by
      constructor
      · exact exclude_supplier hn (by decide) (by decide) three.2 five.1 m
          (by rintro rfl; exact h (by decide)) (by rw [five.2]; decide)
      · exact exclude_supplier hn (by decide) (by decide) seven.2 thirteen.1 m
          (by rintro rfl; exact h (by decide)) (by rw [thirteen.2]; decide)
    refine ⟨?_,restrictions⟩
    have m : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2≠0)
    have nx := (restrictions 2 m (by decide)).1
    by_contra bad
    have odd := Nat.not_even_iff_odd.mp bad
    have d := odd.nat_add_dvd_pow_add_pow 2 1
    apply nx
    simpa [add_comm] using d

  have forced_next {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (eq : simple n=core) (pm : n.factorization p=2)
      (pq : q.Prime) (two : ¬q∣2) (ne : q∉core) (d : q∣1+p^2) : 2≤n.factorization q := by
    have mp : p∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization p≠0)
    have dn : q∣2*n := by
      rw [←ucnt1052_formula n hn,←pm] at *
      exact d.trans (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) mp)
    have qn := (pq.dvd_mul.mp dn).resolve_left two
    have mq := Nat.mem_primeFactors.mpr ⟨pq,qn,hn.2.ne'⟩
    have nz : n.factorization q≠0 := Finsupp.mem_support_iff.mp mq
    have q2 : q≠2 := by rintro rfl; exact two (dvd_refl _)
    have no : n.factorization q≠1 := fun h => ne (eq ▸ (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨q2,mq⟩,h⟩ : q∈simple n))
    omega

  have adjacent {b : ℕ} (h : 2≤b) :
      (1+1/(b:ℚ))^2 ≤ ((b:ℚ)+1)/(b-1) := by
    have hb : (1:ℚ)<b := by exact_mod_cast (show 1<b by omega)
    have hsub : (0:ℚ)<b-1 := sub_pos.mpr hb
    have bp : (0:ℚ)<b := by linarith
    field_simp [hsub,bp]
    <;> nlinarith

  have ranked {T : Finset ℕ} {b : ℕ} (bo : Odd b) (hb : 2≤b) (hp : ∀ p ∈ T,Odd p ∧ b≤p) :
      (∏ p ∈ T,bonus p)^2 ≤ ((b:ℚ)-1+2*T.card)/(b-1) := by
    induction T using Finset.induction_on_min generalizing b with
    | empty =>
      simp only [Finset.prod_empty,one_pow,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero]
      exact (div_self (sub_ne_zero.mpr (ne_of_gt (show (1:ℚ)<b by exact_mod_cast (show 1<b by omega))))).symm.le
    | insert p T lt ih =>
      obtain ⟨po,le⟩ := hp p (Finset.mem_insert_self ..)
      have bp : (0:ℚ)<b := by exact_mod_cast (show 0<b by omega)
      have rb : (1:ℚ)<b := by exact_mod_cast (show 1<b by omega)
      have lp : (b:ℚ)≤p := by exact_mod_cast le
      have rp : (0:ℚ)<p := bp.trans_le lp
      have gap (q : ℕ) (hq : q∈T) : p+2≤q := by
        have op := (hp q (Finset.mem_insert_of_mem hq)).1
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := op
        have := lt q hq
        omega
      have rest := ih (b:=b+2) (by obtain ⟨v,hv⟩ := bo; exact ⟨v+1,by omega⟩) (by omega)
        (fun q hq => ⟨(hp q (Finset.mem_insert_of_mem hq)).1,by have := gap q hq; omega⟩)
      have rbonus : bonus p ≤ 1+1/(p:ℚ) := by
        rw [←exact_bonus (show 0<p by omega)]
        exact le_mul_of_one_le_left (bonus_nonneg _) (le_add_of_nonneg_right (by positivity))
      have comp : (1:ℚ)+1/p ≤ 1+1/b :=
        add_le_add (le_refl _) (one_div_le_one_div_of_le bp lp)
      have m := (pow_le_pow_left₀ (bonus_nonneg p) (rbonus.trans comp) 2).trans (adjacent hb)
      have nm : p∉T := fun h => (lt_irrefl p) (lt p h)
      rw [Finset.prod_insert nm,mul_pow,Finset.card_insert_of_notMem nm]
      refine (mul_le_mul m rest (sq_nonneg _) (div_nonneg (by linarith) (by linarith))).trans ?_
      push_cast
      have one : (b:ℚ)+2-1=b+1 := by ring
      rw [one]
      have hsub : (0:ℚ)<b-1 := sub_pos.mpr rb
      field_simp [hsub]
      <;> ring_nf <;> rfl

  let floorRatio : ℚ := (8192/4097)/(307/250)
  have quantiles (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (b : ℕ) (bo : Odd b) (hb : 2≤b) :
      floorRatio^2*((b:ℚ)-1) ≤
        (∏ p ∈ (simple n).filter (fun p => p<b),bonus p)^2 *
        (((b:ℚ)-1)+2*((simple n).filter (fun p => b≤p)).card) := by
    let S := simple n
    have non := Finset.prod_nonneg (s:=S) (f:=bonus) (fun p _ => bonus_nonneg p)
    have raw := (odd_lower n hn a).trans ((decompose n).trans (mul_le_mul_of_nonneg_right (base_bound n) non))
    have fb : floorRatio ≤ ∏ p ∈ S,bonus p := (div_le_iff₀ (by norm_num : (0:ℚ)<307/250)).mpr (by linarith only [raw])
    let A := S.filter (fun p => p<b)
    let B := S.filter (fun p => b≤p)
    have union : A∪B=S := by
      ext q
      by_cases h : q<b <;> simp [A,B,h,show b≤q ↔ ¬q<b from not_lt.symm]
    have dis : Disjoint A B := Finset.disjoint_left.mpr (by intro p u v; exact (not_lt_of_ge (Finset.mem_filter.mp v).2) (Finset.mem_filter.mp u).2)
    have hh := pow_le_pow_left₀ (by norm_num [floorRatio]) fb 2
    rw [←union,Finset.prod_union dis,mul_pow] at hh
    have ord (p : ℕ) (m : p∈B) : Odd p ∧ b≤p := by
      obtain ⟨hp,le⟩ := Finset.mem_filter.mp m
      have pn := (Finset.mem_filter.mp (show p∈simple n from hp)).1
      exact ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase pn)).odd_of_ne_two
        (Finset.ne_of_mem_erase pn),le⟩
    have num := hh.trans (mul_le_mul_of_nonneg_left (ranked bo hb ord) (sq_nonneg _))
    have den : (0:ℚ)<b-1 := sub_pos.mpr (by exact_mod_cast (show 1<b by omega))
    rw [←mul_div_assoc] at num
    exact (le_div_iff₀ den).mp num

  have first (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (ne : (simple n).Nonempty) :
      4*((simple n).min' ne-1) < 5*(simple n).card := by
    let p := (simple n).min' ne
    have m : p∈simple n := Finset.min'_mem _ _
    have pm := (Finset.mem_filter.mp m).1
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase pm)
    have po := pr.odd_of_ne_two (Finset.ne_of_mem_erase pm)
    have lower (q : ℕ) (hq : q∈simple n) : p≤q := Finset.min'_le _ q hq
    have bound := quantiles n hn a p po pr.two_le
    have nil : (simple n).filter (fun q => q<p)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q h
      have z := Finset.mem_filter.mp h
      exact (not_lt_of_ge (lower q z.1)) z.2
    have all : (simple n).filter (fun q => p≤q)=simple n := Finset.filter_true_of_mem lower
    rw [nil,all,Finset.prod_empty,one_pow,one_mul] at bound
    have pos : (1:ℚ)<p := by exact_mod_cast pr.one_lt
    have gt : (13:ℚ)/5 < floorRatio^2 := by norm_num [floorRatio]
    have strict := (mul_lt_mul_of_pos_right gt (sub_pos.mpr pos)).trans_le bound
    have res : (4:ℚ)*((p:ℚ)-1)<5*(simple n).card := by linarith
    have cp : ((p-1:ℕ):ℚ)=(p:ℚ)-1 := by rw [Nat.cast_sub pr.one_le]; norm_num
    rw [←cp] at res
    exact_mod_cast res

  let rest (n : ℕ) := oddPrimes n \ core

  have split_product (n : ℕ) (a : 12≤n.factorization 2) (eq : simple n=core)
      (f : ℕ → ℚ) :
      (∏ p ∈ n.primeFactors,f p) = f 2*(∏ p ∈ core,f p)*(∏ p ∈ rest n,f p) := by
    have m : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2≠0)
    have sub : core ⊆ oddPrimes n := eq ▸ (Finset.filter_subset _ _)
    rw [←Finset.mul_prod_erase n.primeFactors f m]
    change f 2*(∏ p ∈ oddPrimes n,f p)=_
    rw [←Finset.prod_sdiff (f:=f) sub]
    dsimp only [rest]
    ring

  have fixed_ratio (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (eq : simple n=core) :
      64*((2:ℚ)^n.factorization 2+1)*(∏ p ∈ rest n,abundance n p) =
        65*(2:ℚ)^n.factorization 2 := by
    have equality := full n hn
    rw [split_product n a eq] at equality
    have each (p) (hp : p∈core) : abundance n p=1+1/(p:ℚ) := by
      have h := (Finset.mem_filter.mp (show p∈simple n from eq ▸ hp)).2
      simp [abundance,h]
    have coreval : (∏ p ∈ core,abundance n p) = (128:ℚ)/65 := by
      rw [Finset.prod_congr rfl each]
      decide +kernel
    rw [coreval] at equality
    set t : ℚ := ∏ p ∈ rest n,abundance n p with ht
    change (1+1/(2:ℚ)^n.factorization 2)*(128/65)*t=2 at equality
    have pp : (0:ℚ)<2^n.factorization 2 := by positivity
    field_simp at equality
    linarith only [equality]

  have branch17 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (eq : simple n=core) (sq17 : n.factorization 17=2) : 4∣n.factorization 2 := by
    have e5 := (Finset.mem_filter.mp (show 5∈simple n from eq ▸ (by decide))).2
    have m17 : 17∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 17≠0)
    have m2 : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2≠0)
    have no := exclude_supplier hn (by decide : Nat.Prime 5) (by decide) e5 m17 m2
      (by decide) (by rw [sq17]; decide)
    have even := (flags n hn a eq).1
    obtain ⟨k,hk⟩ := even
    by_contra h
    have ok : Odd k := Nat.odd_iff.mpr (by omega)
    have dv := ok.nat_add_dvd_pow_add_pow (2^2) 1
    apply no
    rw [show n.factorization 2=2*k by omega,pow_mul]
    simpa [add_comm] using dv

  have pair (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (hc : (simple n).card≤4) : simple n=core ∧ (n.factorization 11=2 ∨ n.factorization 19=2) := by
    obtain ⟨eq,p,mp,ep⟩ := must_square n hn a hc
    obtain ⟨_,q,mq,eq'⟩ := must_squareB n hn a hc
    refine ⟨eq,?_⟩
    simp only [suspects,Finset.mem_insert,Finset.mem_singleton] at mp
    simp only [suspectsB,Finset.mem_insert,Finset.mem_singleton] at mq
    by_contra! no
    have p17 : p=17 := by rcases mp with rfl|rfl|rfl <;> simp_all
    have q23 : q=23 := by rcases mq with rfl|rfl|rfl <;> simp_all
    subst p; subst q
    have e5 := (Finset.mem_filter.mp (show 5∈simple n from eq ▸ (by decide))).2
    have m17 : 17∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 17≠0)
    have m23 : 23∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 23≠0)
    exact exclude_supplier hn (by decide : Nat.Prime 5) (by decide) e5 m17 m23 (by decide)
      (by rw [ep]; decide) (by rw [eq']; decide)

  have odd_source {r n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : 12≤n.factorization 2)
      (eq : simple n=core) (choices : r=11 ∨ r=19) (er : n.factorization r=2) :
      ∃ q ∈ n.primeFactors, q≠2 ∧ q∉core ∧ 3≤n.factorization q ∧ Odd (n.factorization q) ∧
        r ∣ 1+q^n.factorization q := by
    have pr : r.Prime := by rcases choices with rfl|rfl <;> decide
    have : Fact r.Prime := ⟨pr⟩
    have rm : r%4=3 := by rcases choices with rfl|rfl <;> decide
    have nr (x : ℕ) : ¬r∣1+x^2 := by
      intro h
      have hz := (ZMod.natCast_eq_zero_iff (1+x^2) r).mpr h
      push_cast at hz
      exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (x:ZMod r)^2= -1 by linear_combination hz)) rm
    have mr : r∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization r≠0)
    have dp := (Nat.dvd_of_mem_primeFactors mr).mul_left 2
    rw [←ucnt1052_formula n hn] at dp
    obtain ⟨q,mq,supply⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp dp
    have odd : Odd (n.factorization q) := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨k,hk⟩
      rw [show n.factorization q=k*2 by omega,pow_mul] at supply
      exact nr (q^k) supply
    have q2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (flags n hn a eq).1
    have out : q∉core := by
      intro m
      have e := (Finset.mem_filter.mp (show q∈simple n from eq ▸ m)).2
      simp only [e,pow_one] at supply
      have check : ∀ t ∈ core, ¬r ∣ 1+t := by rcases choices with rfl|rfl <;> decide +kernel
      exact check q m supply
    have nz : n.factorization q≠0 := Finsupp.mem_support_iff.mp mq
    have ne : n.factorization q≠1 := fun h => out (eq ▸ (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨q2,mq⟩,h⟩ : q∈simple n))
    obtain ⟨k,hk⟩ := odd
    refine ⟨q,mq,q2,out,by omega,⟨k,hk⟩,supply⟩
  intro h1 h2 _ hcount
  obtain ⟨ks,hs⟩ := h1
  obtain ⟨kd,hd⟩ := h2
  refine ⟨max 13 (max ks kd),?_⟩
  intro n hn
  dsimp only
  intro _ _ _
  by_cases a : 12≤n.factorization 2
  · by_cases c : (simple n).card≤4
    · obtain ⟨eq,cases⟩ := pair n hn a c
      obtain ⟨even,restFlags⟩ := flags n hn a eq
      have stored (r : ℕ) (choice : r=11 ∨ r=19) (er : n.factorization r=2) :=
        odd_source hn a eq choice er
      have witness :
          ∃ r : ℕ, ((r=11 ∧ 2≤n.factorization 61) ∨ (r=19 ∧ 2≤n.factorization 181)) ∧
          n.factorization r=2 ∧ ∃ q ∈ n.primeFactors, q≠2 ∧ q∉core ∧ 3≤n.factorization q ∧
            Odd (n.factorization q) ∧ r∣1+q^n.factorization q := by
        rcases cases with l|r
        · exact ⟨11,Or.inl ⟨rfl,forced_next hn eq l (by decide) (by decide) (by decide) (by decide)⟩,
            l,stored 11 (Or.inl rfl) l⟩
        · exact ⟨19,Or.inr ⟨rfl,forced_next hn eq r (by decide) (by decide) (by decide) (by decide)⟩,
            r,stored 19 (Or.inr rfl) r⟩
      exact (hs n hn a even eq witness (branch17 n hn a eq) restFlags (fixed_ratio n hn a eq)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hd n hn a (by change 5≤(simple n).card; omega) (first n hn a) (quantiles n hn a)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have ct := hcount n hn.2 (ucnt1052_formula n hn)
    have small : n.primeFactors.card≤13 := by
      by_cases m : 2∈n.primeFactors
      · have k := Finset.card_erase_of_mem m
        omega
      · rw [Finset.erase_eq_of_notMem m] at ct
        omega
    exact small.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1
