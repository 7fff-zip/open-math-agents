import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9

/-! A unitary-perfect integer with exact odd powerful core 3⁷·11² or 3⁵·181²
has binary exponent different from 2 modulo 4. The raw finite-support
tests are excluded as well. The parent already handles the core 3⁷·139².

The odd-demand census, divisor-5 cancellation and interval path estimate
follow @ubuwaits, Erdős1052-core-bounds.txt, section 2 and its companion
solver, commit 3956165e. That solver already verifies the large-exponent
cases when invoked with seed 5. Here one common kernel-checked interval
calculation and the explicit small-exponent arguments supply the formal
residue reductions. The underlying unitary-divisor formulas in the
parent development are due to @adammcarter.
-/

namespace SeedFiveInterval

open Core19181Capacity Core19181Reflection Core19181MersenneTail

/- The Boolean selects the fixed prime support, exact target, and dyadic precision. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem sound (core181 : Bool) (extra : ℕ → Bool) (extra_sound : ∀q:ℕ,q.Prime → extra q=true) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ (if core181 then {3,5,31,61,181,8191,16381} else {3,5,11,23,31,61,137,547} : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let precision : ℕ := if core181 then 12 else 15
  let initialL : List ℕ := if core181 then [3,3,3,3,181,181] else [3,3,3,3,11,11]
  let target : ℚ := if core181 then 13268205/2^23 else 49005/2^15
  let coefficient : ℕ := if core181 then 2^35 else 2^30
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := 5*(2^precision-1)*D
  let high (D : ℕ) := 5*2^precision*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q)) && extra q
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let _roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let _mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let _lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  let _StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  (∃ fuel, accepted fuel (3,initialL,0) = true) →
  ∀ {R : Finset ℕ} (_hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (_he : ∀ q ∈ R,Eligible q) (_hc : Capacity R initialL.prod)
      (_hlo : target*(1-1/2^precision) ≤ gain R) (_hhi : gain R < target), False := by
  intro gain Eligible oddPart Capacity precision initialL target coefficient lin low high invariant Hit St Step proper trialPrimes screen subProducts start row hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted roots mass lowerStep StateBalance calculation
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

  have take_interval {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D') :
      invariant (B+b) (D'*q) (R.erase q) := by
    have EQ (f : ℕ) : t*((f*(D'*q))*(∏ p ∈ R.erase q,p)) = f*D*(∏ p ∈ R,p) := by
      rw [hD,← Finset.mul_prod_erase R (fun r : ℕ => r) hq]
      ac_rfl
    have EC : t*(lin (B+b)*(∏ p ∈ R.erase q,(p+1))) = lin B*(∏ p ∈ R,(p+1)) := by
      rw [← Finset.mul_prod_erase R (fun r : ℕ => r+1) hq,hform]
      simp only [lin,pow_add]
      ac_rfl
    constructor
    · exact Nat.le_of_mul_le_mul_left (c := t) (by rw [EC]; exact (EQ _).trans_le E.1) ht
    · apply Nat.lt_of_mul_lt_mul_left (a := t)
      rw [EC]
      exact E.2.trans_eq (EQ _).symm
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  have cutoff_floor {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R) :
      (lin B)/(high D-lin B)+1 ≤ p := by
    have hd := state_head E
    have e := E.2
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at e
    have h : lin B*(p+1) < high D*p := by
      by_contra! hn
      apply (not_lt_of_ge ?_) e
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hn (residual_le (R.erase p))
    have hg : lin B*(p+1) = lin B*p+lin B := by ring
    have hg' : high D*p = lin B*p + p*(high D-lin B) := by
      have hsum : lin B+(high D-lin B) = high D := by omega
      calc _ = (lin B+(high D-lin B))*p := congrArg (·*p) hsum.symm
           _ = _ := by ring
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by cases core181 <;> decide : 0<5*((2:ℕ)^precision-1)) hD)
    have hP : (0:ℚ)<∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have h1 : (low D:ℚ)*(∏ p ∈ R,(p:ℚ)) ≤ (lin B:ℚ)*(∏ p ∈ R,((p:ℚ)+1)) := by
      have z := (Nat.cast_le (α := ℚ)).mpr E.1
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using z
    rw [← gain_cross hp] at h1
    have hx : (low D:ℚ) ≤ (lin B:ℚ)*gain R := by
      apply le_of_mul_le_mul_right ?_ hP
      simpa only [mul_assoc] using h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  have checked_below {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)) :
      m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at E
      omega
    have hd : 0 < low D := by
      by_contra! h
      rw [show low D = 0 by omega,zero_mul] at E
      omega
    have hq : (lin B:ℚ)*(scale:ℚ)<(low D:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have h := (show ((lin B*scale:ℕ):ℚ)<((low D*(scale-m):ℕ):ℚ) from by exact_mod_cast E)
      simpa only [Nat.cast_mul,Nat.cast_sub hm.le] using h
    refine ⟨hm,?_⟩
    have hd' : 0<(low D:ℚ) := by exact_mod_cast hd
    have hs' : 0<(scale:ℚ) := by exact_mod_cast hs
    apply (div_lt_iff₀ hd').mpr
    apply (lt_of_mul_lt_mul_right _ hs'.le)
    field_simp [hs'.ne']
    linarith
  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring
  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)
  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)
  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simp [hprod], ?_⟩
        · exact .cons_cons p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,extra_sound q hq,Bool.not_false,Bool.and_self]
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [Nat.add_comm]
      · simp [h, Ne.symm h]
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [Nat.add_mul, Nat.add_comm]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))
  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simp only [he] at hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  have first_is_root {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega
  have present_model {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_interval M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 3 ≤ v.1+1
      omega
  have fork_model {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬high (den s) ≤ lin s.2.2 := not_le_of_gt (state_head M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp only [step,if_neg habove,if_pos hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using fork_model M hf
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hdv
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hdv
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      obtain ⟨hscale,hchk⟩ := checked_below (by decide : 0 < scale) hn
      exact Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (by positivity)
        (lower_gain M.1 (donor_pos M) (fun p hp => (M.2.2.1 p hp).1.pos)) hmass
        ((div_lt_one hspos).mpr (by exact_mod_cast hscale)) hchk)
    cases he : step s with
    | inl _ => simp only [he] at sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model v R ∨ Model w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  have unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hR p hp q hq hd he
    by_contra hne
    have hprime := (hr r hR).1
    have h2 : ¬2 ∣ r := fun h =>
      (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    have hsub : ({p,q} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
      have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
      simpa only [Finset.prod_pair hne] using h
    have rr : r*r ∣ D*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 h
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)) : invariant 0 D R := by
    have pos : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have l' := mul_le_mul_of_nonneg_right l pos.le
    have u' := mul_lt_mul_of_pos_right u pos
    rw [mul_assoc,gain_cross hp] at l' u'
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l'
    · apply (Nat.cast_lt (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u'
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/2^precision) ≤ gain R)
      (hhi : gain R < target) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      cases core181 <;> simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      cases core181 <;> simp [initialL] at hP <;>
        rcases hP with rfl|rfl <;> exact he _ hR (by decide)
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      cases core181 <;> norm_num [low,lin,coefficient,initialL,target,precision] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      cases core181 <;> norm_num [high,lin,coefficient,initialL,target,precision] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root

end SeedFiveInterval
namespace Census264627Interval

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem gap {R : Finset ℕ} (hp : ∀q∈R,q.Prime ∧ q≠2)
    (he : ∀q∈R,q∉({3,5,11,23,31,61,137,547}:Finset ℕ))
    (hc : (∏ q ∈ R,ordCompl[2] (q+1)) ∣ [3,3,3,3,11,11].prod*(∏q∈R,q))
    (lo : (49005/2^15:ℚ)*(1-1/2^15) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (49005/2^15:ℚ)) : False := by
  apply SeedFiveInterval.sound false (fun _ => true) (fun _ _ => rfl) _ hp he hc lo hi
  exact ⟨8, by decide +kernel⟩

end Census264627Interval
namespace FiveSeed796Interval
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem excluded {R : Finset ℕ} (hp : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (he : ∀ q ∈ R, q ∉ ({3,5,31,61,181,8191,16381} : Finset ℕ))
    (hc : (∏q∈R,ordCompl[2](q+1)) ∣ [3,3,3,3,181,181].prod * ∏q∈R,q)
    (lo : (13268205/2^23:ℚ)*(1-1/2^12) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (13268205/2^23:ℚ)) : False := by
  apply SeedFiveInterval.sound true (fun _ => true) (fun _ _ => rfl) _ hp he hc lo hi
  exact ⟨18, by decide +kernel⟩
end FiveSeed796Interval
namespace Census264627

/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^7*11^2 : ℕ).primeFactors, (1+q^(3^7*11^2 : ℕ).factorization q)) = ((1+3^7)*(1+11^2) : ℕ) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have h3 : (3:ℕ)^7 ≠ 0 := by decide
  have h11 : (11:ℕ)^2 ≠ 0 := by decide
  have hs : (3^7*11^2 : ℕ).primeFactors = ({3,11} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h11, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p11, Finset.singleton_union]
  have hf : (3^7*11^2 : ℕ).factorization =
      Finsupp.single 3 7 + Finsupp.single 11 2 := by
    rw [Nat.factorization_mul h3 h11,p3.factorization_pow,p11.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠11)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 11), if_neg (by decide : (11:ℕ) ≠ 3), add_zero,zero_add]

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*11^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*11^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*11^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*11^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,11} : Finset ℕ)) ∧
    (2^a+1)*((1+3^7)*(1+11^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*11^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^7*11^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,11} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^7*11^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^7*11^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2*(2^a*(3^7*11^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

theorem seed_five {a : ℕ} (hm : a%4=2) : 5∣2^a+1 := by
  obtain ⟨j,eq⟩ : ∃ j,a=4*j+2 := ⟨a/4,by omega⟩
  have u := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j).mul_right (2^2)
  have rem : 2^a%5=4 := by
    rw [eq,pow_add,pow_mul]
    exact (show _=2^2%5 from by simpa only [Nat.ModEq,one_pow,one_mul] using u)
  omega

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hm : a%4=2)
    (E : (2^a+1)*((1+3^7)*(1+11^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*11^2)*(∏ p ∈ S,p)) :
    ({5,23,31,61,137,547} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*11^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+3^7)*(1+11^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*11^2 : ℕ))
      (hd : q ∣ ((1+3^7)*(1+11^2) : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^7*11^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h547 := source 547 (by norm_num1) (by decide) (by decide) (by decide)
  have h137 := shift 547 137 h547 (by norm_num1) (by decide) (by decide) (by decide)
  have h23 := shift 137 23 h137 (by norm_num1) (by decide) (by decide) (by decide)
  have h61 := source 61 (by norm_num1) (by decide) (by decide) (by decide)
  have h31 := shift 61 31 h61 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := force 5 (by norm_num) (by decide) (by decide)
    (((seed_five hm).mul_right _).mul_right _)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h23,h31,h61,h137,h547⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+3^7)*(1+11^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*11^2)*(∏ p ∈ S,p))
    (hf : ({5,23,31,61,137,547} : Finset ℕ) ⊆ S) :
    let P := S \ {5,23,31,61,137,547}
    (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^a*49005*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,23,31,61,137,547}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+3^7)*(1+11^2))*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^7*11^2)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 21605474304 by decide,
      show (∏ p ∈ F,p) = 16296609635 by decide] at E
  change (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^a*49005*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 176003384058)
  calc
    _ = (2^a+1)*((1+3^7)*(1+11^2))*((∏ p ∈ P, (p+1))*21605474304) := by ring
    _ = 2^(a+1)*(3^7*11^2)*((∏ p ∈ P,p)*16296609635) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ring

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^a*49005*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 49005*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (49005 : ℕ) = 49005 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^15*(∏ q ∈ P,(q+1)) = 2^a*49005*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (49005/((2:ℚ)^15))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^15*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^a*49005*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem exponent_floor {a : ℕ} {P : Finset ℕ} (hp : ∀ q∈P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*2^15*(∏ q ∈ P, (q+1)) = 2^a*49005*(∏ q∈P,q)) : 15≤a := by
  have hcop : Nat.Coprime 2 (49005*(∏ q ∈ P, q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hd | hd
    · exact (by decide : ¬ 2 ∣ (49005 : ℕ)) hd
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp hdiv).symm
  have hnum : (2:ℕ)^15 ∣ 2^a*(49005*(∏ q ∈ P, q)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (dvd_mul_left (2^15) (2^a+1)).mul_right _
  have hpow := (hcop.pow_left 15).dvd_of_dvd_mul_right hnum
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_dvd (Nat.two_pow_pos _) hpow)


theorem support_of_interval
    (gap : ∀ {R : Finset ℕ}, (∀q∈R,q.Prime ∧ q≠2) →
      (∀q∈R,q∉({3,5,11,23,31,61,137,547}:Finset ℕ)) →
      ((∏q∈R,ordCompl[2](q+1))∣[3,3,3,3,11,11].prod*(∏q∈R,q)) →
      (49005/2^15:ℚ)*(1-1/2^15)≤(∏q∈R,(1+1/(q:ℚ))) →
      (∏q∈R,(1+1/(q:ℚ)))<(49005/2^15:ℚ) → False)
    {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*11^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*11^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*11^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*11^2 : ℕ)))*(∏ p ∈ S,p)) : a%4≠2 := by
  intro hm
  obtain ⟨pr,other,eq⟩ := balance_of_test ha hp E
  let F : Finset ℕ := {5,23,31,61,137,547}
  let P := S \ F
  have sub := block_subset (fun q h => (pr q h).1) hm eq
  have natbal := nat_balance eq sub
  change (2^a+1)*2^15*(∏ q∈P, (q+1))=2^a*49005*(∏ q∈P,q) at natbal
  have pP : ∀q∈P,q.Prime ∧ q ≠ 2 := fun q h => pr q (Finset.mem_sdiff.mp h).1
  apply gap pP
  · intro q h
    obtain ⟨hs,hF⟩ := Finset.mem_sdiff.mp h
    have hcore := other q hs
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hcore hF ⊢
    tauto
  · have hod := residual_odd ha pP natbal
    obtain ⟨m,hmul⟩ := seed_five hm
    rw [hmul] at hod
    have hx : m*(∏q∈P,ordCompl[2](q+1))=9801*(∏q∈P,q) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
      calc _ = (5*m)*(∏q∈P,ordCompl[2](q+1)) := by ring
           _ = 49005*(∏q∈P,q) := hod
           _ = _ := by ring
    change (∏ q∈P,ordCompl[2](q+1)) ∣ 9801*(∏q∈P,q)
    rw [←hx]
    exact dvd_mul_left _ _
  all_goals
    have hp0 : ∀q∈P,0<q := fun q h => (pP q h).1.pos
    rw [mass_add_inv hp0,residual_mass_exact hp0 natbal]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hl := exponent_floor pP natbal
    have hl2 : (2:ℚ)^15≤2^a := pow_le_pow_right₀ (by norm_num) hl
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num at hl2 ⊢
    linarith
  · have lt1 : (2:ℚ)^a/((2:ℚ)^a+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left lt1 (by norm_num : (0:ℚ)<49005/2^15)


theorem from_interval
    (gap : ∀ {R : Finset ℕ}, (∀q∈R,q.Prime ∧ q≠2) →
      (∀q∈R,q∉({3,5,11,23,31,61,137,547}:Finset ℕ)) →
      ((∏q∈R,ordCompl[2](q+1))∣[3,3,3,3,11,11].prod*(∏q∈R,q)) →
      (49005/2^15:ℚ)*(1-1/2^15)≤(∏q∈R,(1+1/(q:ℚ))) →
      (∏q∈R,(1+1/(q:ℚ)))<(49005/2^15:ℚ) → False)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),
      p^n.factorization p) = (3^7*11^2 : ℕ)) : n.factorization 2%4≠2 := by
  intro hm
  let a := n.factorization 2
  change a%4=2 at hm
  have ha : 0<a := by omega
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [core] at de
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := de
  exact support_of_interval @gap ha hp E hm

end Census264627
theorem Census264627.test_excluded
    {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*11^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*11^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*11^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*11^2 : ℕ)))*(∏ p ∈ S,p)) : a%4≠2 :=
  Census264627.support_of_interval @Census264627Interval.gap ha hp E

/-- The residue exclusion from the divisor-5 census of @ubuwaits at core 3⁷·11². -/
theorem Census264627.excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏ p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p)
      = (3^7*11^2:ℕ)) : n.factorization 2 % 4 ≠ 2 :=
  Census264627.from_interval @Census264627Interval.gap hn core
namespace Census7960923

/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^5*181^2 : ℕ).primeFactors, (1+q^(3^5*181^2 : ℕ).factorization q)) = ((1+3^5)*(1+181^2) : ℕ) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have h3 : (3:ℕ)^5 ≠ 0 := by decide
  have h181 : (181:ℕ)^2 ≠ 0 := by decide
  have hs : (3^5*181^2 : ℕ).primeFactors = ({3,181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h181, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p181, Finset.singleton_union]
  have hf : (3^5*181^2 : ℕ).factorization =
      Finsupp.single 3 5 + Finsupp.single 181 2 := by
    rw [Nat.factorization_mul h3 h181,p3.factorization_pow,p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 181), if_neg (by decide : (181:ℕ) ≠ 3), add_zero,zero_add]

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^5*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^5*181^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^5*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^5*181^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,181} : Finset ℕ)) ∧
    (2^a+1)*((1+3^5)*(1+181^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^5*181^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^5*181^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^5*181^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^5*181^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2*(2^a*(3^5*181^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

theorem seed_five {a : ℕ} (hm : a%4=2) : 5∣2^a+1 := by
  obtain ⟨j,eq⟩ : ∃ j,a=4*j+2 := ⟨a/4,by omega⟩
  have u := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j).mul_right (2^2)
  have rem : 2^a%5=4 := by
    rw [eq,pow_add,pow_mul]
    exact (show _=2^2%5 from by simpa only [Nat.ModEq,one_pow,one_mul] using u)
  omega

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hm : a%4=2)
    (E : (2^a+1)*((1+3^5)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^5*181^2)*(∏ p ∈ S,p)) :
    ({5,31,61,8191,16381} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^5*181^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+3^5)*(1+181^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^5*181^2 : ℕ))
      (hd : q ∣ ((1+3^5)*(1+181^2) : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^5*181^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h16381 := source 16381 (by norm_num1) (by decide) (by decide) (by decide)
  have h8191 := shift 16381 8191 h16381 (by norm_num1) (by decide) (by decide) (by decide)
  have h61 := source 61 (by norm_num1) (by decide) (by decide) (by decide)
  have h31 := shift 61 31 h61 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := force 5 (by norm_num) (by decide) (by decide)
    (((seed_five hm).mul_right _).mul_right _)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h31,h61,h8191,h16381⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+3^5)*(1+181^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^5*181^2)*(∏ p ∈ S,p))
    (hf : ({5,31,61,8191,16381} : Finset ℕ) ⊆ S) :
    let P := S \ {5,31,61,8191,16381}
    (2^a+1)*2^23*(∏ q ∈ P,(q+1)) = 2^a*13268205*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,31,61,8191,16381}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+3^5)*(1+181^2))*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^5*181^2)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1597532798976 by decide,
      show (∏ p ∈ F,p) = 1268641369805 by decide] at E
  change (2^a+1)*2^23*(∏ p ∈ P, (p+1)) = 2^a*13268205*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1522369643766)
  calc
    _ = (2^a+1)*((1+3^5)*(1+181^2))*((∏ p ∈ P, (p+1))*1597532798976) := by ring
    _ = 2^(a+1)*(3^5*181^2)*((∏ p ∈ P,p)*1268641369805) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ring

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^23*(∏ q ∈ P,(q+1)) = 2^a*13268205*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 13268205*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (13268205 : ℕ) = 13268205 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^23*(∏ q ∈ P,(q+1)) = 2^a*13268205*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (13268205/((2:ℚ)^23))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^23*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^a*13268205*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem exponent_floor {a : ℕ} {P : Finset ℕ} (hp : ∀ q∈P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*2^23*(∏ q ∈ P, (q+1)) = 2^a*13268205*(∏ q∈P,q)) : 23≤a := by
  have hcop : Nat.Coprime 2 (13268205*(∏ q ∈ P, q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hd | hd
    · exact (by decide : ¬ 2 ∣ (13268205 : ℕ)) hd
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp hdiv).symm
  have hnum : (2:ℕ)^23 ∣ 2^a*(13268205*(∏ q ∈ P, q)) := by
    rw [← Nat.mul_assoc, ← E]
    exact (dvd_mul_left (2^23) (2^a+1)).mul_right _
  have hpow := (hcop.pow_left 23).dvd_of_dvd_mul_right hnum
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    (Nat.le_of_dvd (Nat.two_pow_pos _) hpow)


theorem support_of_interval
    (gap : ∀ {R : Finset ℕ}, (∀q∈R,q.Prime ∧ q≠2) →
      (∀q∈R,q∉({3,5,31,61,181,8191,16381}:Finset ℕ)) →
      ((∏q∈R,ordCompl[2](q+1))∣[3,3,3,3,181,181].prod*(∏q∈R,q)) →
      (13268205/2^23:ℚ)*(1-1/2^12)≤(∏q∈R,(1+1/(q:ℚ))) →
      (∏q∈R,(1+1/(q:ℚ)))<(13268205/2^23:ℚ) → False)
    {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^5*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^5*181^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^5*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^5*181^2 : ℕ)))*(∏ p ∈ S,p)) : a%4≠2 := by
  intro hm
  obtain ⟨pr,other,eq⟩ := balance_of_test ha hp E
  let F : Finset ℕ := {5,31,61,8191,16381}
  let P := S \ F
  have sub := block_subset (fun q h => (pr q h).1) hm eq
  have natbal := nat_balance eq sub
  change (2^a+1)*2^23*(∏ q∈P, (q+1))=2^a*13268205*(∏ q∈P,q) at natbal
  have pP : ∀q∈P,q.Prime ∧ q ≠ 2 := fun q h => pr q (Finset.mem_sdiff.mp h).1
  apply gap pP
  · intro q h
    obtain ⟨hs,hF⟩ := Finset.mem_sdiff.mp h
    have hcore := other q hs
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hcore hF ⊢
    tauto
  · have hod := residual_odd ha pP natbal
    obtain ⟨m,hmul⟩ := seed_five hm
    rw [hmul] at hod
    have hx : m*(∏q∈P,ordCompl[2](q+1))=2653641*(∏q∈P,q) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
      calc _ = (5*m)*(∏q∈P,ordCompl[2](q+1)) := by ring
           _ = 13268205*(∏q∈P,q) := hod
           _ = _ := by ring
    change (∏ q∈P,ordCompl[2](q+1)) ∣ 2653641*(∏q∈P,q)
    rw [←hx]
    exact dvd_mul_left _ _
  all_goals
    have hp0 : ∀q∈P,0<q := fun q h => (pP q h).1.pos
    rw [mass_add_inv hp0,residual_mass_exact hp0 natbal]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hl := exponent_floor pP natbal
    have hl2 : (2:ℚ)^23≤2^a := pow_le_pow_right₀ (by norm_num) hl
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num at hl2 ⊢
    linarith
  · have lt1 : (2:ℚ)^a/((2:ℚ)^a+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left lt1 (by norm_num : (0:ℚ)<13268205/2^23)


theorem from_interval
    (gap : ∀ {R : Finset ℕ}, (∀q∈R,q.Prime ∧ q≠2) →
      (∀q∈R,q∉({3,5,31,61,181,8191,16381}:Finset ℕ)) →
      ((∏q∈R,ordCompl[2](q+1))∣[3,3,3,3,181,181].prod*(∏q∈R,q)) →
      (13268205/2^23:ℚ)*(1-1/2^12)≤(∏q∈R,(1+1/(q:ℚ))) →
      (∏q∈R,(1+1/(q:ℚ)))<(13268205/2^23:ℚ) → False)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),
      p^n.factorization p) = (3^5*181^2 : ℕ)) : n.factorization 2%4≠2 := by
  intro hm
  let a := n.factorization 2
  change a%4=2 at hm
  have ha : 0<a := by omega
  have de := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at de
  rw [core] at de
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := de
  exact support_of_interval @gap ha hp E hm

end Census7960923

theorem Census7960923.test_excluded
    {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^5*181^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^5*181^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^5*181^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^5*181^2 : ℕ)))*(∏ p ∈ S,p)) : a%4≠2 :=
  Census7960923.support_of_interval @FiveSeed796Interval.excluded ha hp E

/-- The residue exclusion from the divisor-5 census of @ubuwaits at core 3⁵·181². -/
theorem Census7960923.excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (∏ p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p)
      = (3^5*181^2:ℕ)) : n.factorization 2 % 4 ≠ 2 :=
  Census7960923.from_interval @FiveSeed796Interval.excluded hn core
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1

/-- The positive multiples of four in the even-exponent finiteness problem. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
      4 ∣ a ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬p∣b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

/-- The remaining even residue after the three fixed core exclusions. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
      (a%4=2 ∧ c≠3^7*139^2 ∧ c≠3^7*11^2 ∧ c≠3^5*181^2) ∧ 5 ≤ a ∧
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S,p.Prime ∧ ¬p∣b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

/-- Split the even branch into its two residues modulo four. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H1 := by
  intro four two c ho powerful
  apply ((four c ho powerful).union (two c ho powerful)).subset
  rintro a ⟨⟨ev,prior⟩,ha,S,hs,hin,hp,E⟩
  by_cases h4 : 4 ∣ a
  · exact Or.inl ⟨h4,ha,S,hs,hin,hp,E⟩
  · have hm : a%4=2 := by have := Nat.even_iff.mp ev; omega
    refine Or.inr ⟨⟨hm,fun hc => h4 (prior hc),?_,?_⟩,ha,S,hs,hin,hp,E⟩
    · rintro rfl
      exact Census264627.test_excluded (by omega) hp E hm
    · rintro rfl
      exact Census7960923.test_excluded (by omega) hp E hm

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R1
