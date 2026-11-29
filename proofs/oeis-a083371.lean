import OMAStatements.S_oeis_a083371
import Mathlib

-- Credit: @jsnider3

/-!
Refutation of `F(n) = n/2 + O(log n)` (start `s = 2`). Every `F 2 n` is prime, being the largest
prime factor of a running total. The bound would put a prime within `C log n` of `n/2` for all large
`n`. But for every `L` there are runs of `L x` consecutive composites below some `T` with
`log (2 T) <= 8 x` (a sieve by the primes from `y` to `x`, a greedy residue for each prime below `y`,
and the Chinese remainder theorem for the remaining offsets), i.e. prime gaps longer than any constant
multiple of the logarithm (Westzynthius). Taking `n` at twice the middle of such a run gives a contradiction.
-/

namespace OMAproof
open Finset Filter Real Topology
open OMA.S_oeis_a083371

lemma sieve_one (s : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ b < p, ((s.filter (fun i => i%p ≠ b)).card : ℝ) ≤ s.card * (1-1/(p:ℝ)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨b,hb,hh⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := s) (t := range p) (f := fun i => i%p) (b := (s.card : ℝ)/p)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hp)) (nonempty_range_iff.mpr hp.ne')
    (by rw [card_range,nsmul_eq_mul]; field_simp; rfl)
  refine ⟨b,mem_range.mp hb,?_⟩
  have he := card_filter_add_card_filter_not (s := s) (fun i => i%p=b)
  have he' : ((s.filter (fun i => i%p=b)).card : ℝ) +
      ((s.filter (fun i => i%p≠b)).card : ℝ) = s.card := by exact_mod_cast he
  linarith [show (s.card:ℝ)/p = s.card*(1/(p:ℝ)) by ring]

lemma sieve (s P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p) :
    ∃ (b : ℕ → ℕ) (t : Finset ℕ), t ⊆ s ∧
      (∀ i ∈ s, i ∉ t → ∃ p ∈ P, i ≡ b p [MOD p]) ∧
      (t.card : ℝ) ≤ s.card * ∏ p ∈ P, (1-1/(p:ℝ)) := by
  classical
  induction P using Finset.induction_on generalizing s with
  | empty => exact ⟨0,s,Subset.rfl,by simp,by simp⟩
  | @insert p P hpn ih =>
    obtain ⟨d,hd,hdc⟩ := sieve_one s p (hp p (mem_insert_self ..))
    let t := s.filter fun i => i%p≠d
    obtain ⟨b,v,hv,hcover,hbound⟩ := ih t (fun q hq => hp q (mem_insert_of_mem hq))
    refine ⟨Function.update b p d,v,hv.trans (filter_subset ..),?_,?_⟩
    · intro i hi hiv
      by_cases hit : i ∈ t
      · obtain ⟨q,hq,he⟩ := hcover i hit hiv
        exact ⟨q,mem_insert_of_mem hq,by simpa [Function.update_of_ne (ne_of_mem_of_not_mem hq hpn)] using he⟩
      · refine ⟨p,mem_insert_self ..,?_⟩
        have he : i%p=d := by simpa [t,hi] using hit
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hd] using he
    · rw [prod_insert hpn,← mul_assoc]
      exact hbound.trans (mul_le_mul_of_nonneg_right hdc (prod_nonneg fun q hq => by
        have hq' : (1:ℝ) ≤ q := by exact_mod_cast hp q (mem_insert_of_mem hq)
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<q)).mpr hq')))

lemma small_product {u : ℝ} (hu : 0 < u) :
    ∃ y : ℕ, (∏ p ∈ y.primesBelow, (1-1/(p:ℝ))) < u := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p : ℕ | p.Prime} (fun p => 1/(p:ℝ)))
    (fun p => Set.indicator_nonneg (fun _ _ => by positivity) _)).mp not_summable_one_div_on_primes
  obtain ⟨y,hy⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).eventually_lt_const hu).exists
  refine ⟨y,lt_of_le_of_lt ?_ hy⟩
  change _ ≤ exp (- ∑ i ∈ range y, Set.indicator {p : ℕ | p.Prime} (fun p => 1/(p:ℝ)) i)
  have eq : (∑ i ∈ range y, Set.indicator {p : ℕ | p.Prime} (fun p => 1/(p:ℝ)) i) =
      ∑ p ∈ y.primesBelow, 1/(p:ℝ) := by simp [Nat.primesBelow,sum_filter,Set.indicator]
  rw [eq,← sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr hp')
  · intro p hp; linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]

def remSet (L y x : ℕ) : Finset ℕ :=
  (Icc 1 (L*x)).filter fun i => ∀ p ∈ x.primesLE, y ≤ p → ¬ p ∣ i

lemma rem_bound (L y x : ℕ) :
    (remSet L y x).card ≤ ((L*x).smoothNumbersUpTo y).card + (L+1)*(L*x).primeCounting := by
  let v := (range (L+1) ×ˢ (L*x).primesLE).image (fun ij : ℕ × ℕ => ij.1*ij.2)
  have hsub : remSet L y x ⊆ (L*x).smoothNumbersUpTo y ∪ v := by
    intro i hi
    obtain ⟨hi',hf⟩ := mem_filter.mp hi
    obtain ⟨hip,hib⟩ := mem_Icc.mp hi'
    by_cases hs : i ∈ y.smoothNumbers
    · exact mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨hib,hs⟩)
    · simp only [Nat.mem_smoothNumbers',not_forall,not_lt,exists_prop] at hs
      obtain ⟨p,hp,hpi,hyp⟩ := hs
      have hxp : x < p := lt_of_not_ge fun hx => hf p (Nat.mem_primesLE.mpr ⟨hx,hp⟩) hyp hpi
      obtain ⟨d,hd⟩ := hpi
      have hdle : d ≤ L := by
        by_contra! h
        nlinarith [Nat.mul_le_mul (show x+1 ≤ p by omega) (show L+1 ≤ d by omega)]
      refine mem_union_right _ (mem_image.mpr ⟨(d,p),mem_product.mpr ⟨mem_range.mpr (by omega),
        Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hip (hd ▸ dvd_mul_right p d)).trans hib,hp⟩⟩,?_⟩)
      simpa [mul_comm] using hd.symm
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add_left (card_image_le (s := range (L+1) ×ˢ (L*x).primesLE) (f := fun ij => ij.1*ij.2)) _
    _ = _ := by simp [card_product,Nat.primesLE_card_eq_primeCounting]

lemma log_small : Tendsto (fun x : ℕ => log (x:ℝ)/√(x:ℝ)) atTop (𝓝 0) := by
  simpa [Real.sqrt_eq_rpow, Function.comp_def] using
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma smooth_bound (L y : ℕ) :
    ∀ᶠ x : ℕ in atTop, (((L*x).smoothNumbersUpTo y).card : ℝ)*log x ≤ x := by
  let B := (2:ℝ)^y.primesBelow.card * √(L:ℝ)
  have hlim := log_small.const_mul B
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 2] with x h hx
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hs := sqrt_pos.mpr (by linarith : (0:ℝ)<x)
  have hh : B * log x ≤ √(x:ℝ) := by
    change B*(log x/√(x:ℝ)) < 1 at h
    rw [← mul_div_assoc, div_lt_iff₀ hs, one_mul] at h
    exact h.le
  have hcard := Nat.smoothNumbersUpTo_card_le (L*x) y
  have hcard' : (((L*x).smoothNumbersUpTo y).card : ℝ) ≤ (2:ℝ)^y.primesBelow.card * (L*x).sqrt := by exact_mod_cast hcard
  have hsr := Real.nat_sqrt_le_real_sqrt (a := L*x)
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity)] at hsr
  have h1 := hcard'.trans (mul_le_mul_of_nonneg_left hsr (by positivity))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (log_pos hx').le
    _ = B*log x * √(x:ℝ) := by dsimp [B]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh hs.le).trans_eq (Real.mul_self_sqrt (by positivity))

lemma pi_upper (L : ℕ) (hL : 1 ≤ L) :
    ∀ᶠ x : ℕ in atTop, ((L*x).primeCounting : ℝ)*log x ≤ 4*L*x := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : (0:ℝ)<L)
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 2] with x h hx
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hlarge : (x:ℝ) ≤ (L:ℝ)*x := by nlinarith
  change (Nat.primeCounting ⌊(L:ℝ)*x⌋₊ : ℝ) ≤ _ at h
  rw [← Nat.cast_mul, Nat.floor_natCast,Nat.cast_mul] at h
  have hh := (le_div_iff₀ (Real.log_pos (hx'.trans_le hlarge))).mp h
  have hl := Real.log_le_log (by linarith) hlarge
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hnn : (0:ℝ) ≤ (L:ℝ)*x := by positivity
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ _ := hh
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : log 4+1 ≤ 4) hnn]

lemma pi_pool : ∀ᶠ x : ℕ in atTop, 2*x ≤ (x^2).primeCounting := by
  have hlim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hl2 := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [hlim.eventually_lt_const (by linarith : (0:ℝ)<log 2/10),
    eventually_ge_atTop 2] with x h hx
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  change log (x:ℝ)/(x:ℝ) < _ at h
  rw [div_lt_iff₀ (by linarith)] at h
  have hpi := Chebyshev.pi_ge (x^2)
  push_cast at hpi
  rw [Real.log_pow] at hpi
  have hlogx := log_pos hx'
  have hpi' := (div_le_iff₀ (by positivity : (0:ℝ)< (2:ℕ)*log (x:ℝ))).mp hpi
  have hlog : log ((x:ℝ)^2+1) ≤ 4*log x := by
    have he := Real.log_pow (x:ℝ) 4; norm_num only [Nat.cast_ofNat] at he
    rw [← he]; apply log_le_log (by positivity)
    have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hxx : (2:ℝ) ≤ (x:ℝ)^2 := by nlinarith
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hxx, mul_nonneg (sub_nonneg.mpr hxx) (sq_nonneg (x:ℝ))]
  have hp : (2*x:ℝ) ≤ (x^2).primeCounting := by
    by_contra! hbad
    have hbig := mul_lt_mul_of_pos_right hbad (show 0<2*log (x:ℝ) by positivity)
    push_cast at hpi'
    nlinarith [mul_le_mul_of_nonneg_right h.le (by linarith : (0:ℝ) ≤ x),
      mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ x) (by positivity : (0:ℝ) ≤ (x:ℝ)*log 2)]
  exact_mod_cast hp

lemma leftover (L : ℕ) (hL : 1 ≤ L) : ∀ᶠ x : ℕ in atTop,
    ∃ (b : ℕ → ℕ) (t : Finset ℕ), (t.card : ℝ) * log x ≤ x ∧
      ∀ i ∈ Icc 1 (L*x), i ∉ t → ∃ p ∈ x.primesLE, i ≡ b p [MOD p] := by
  classical
  let B : ℝ := 1 + (L+1 : ℝ)*(4*L)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨y,hy⟩ := small_product (one_div_pos.mpr hB)
  filter_upwards [eventually_ge_atTop y, eventually_ge_atTop 2, smooth_bound L y,pi_upper L hL]
    with x hxy hx hsm hpi
  obtain ⟨b,t,ht,hcover,hsize⟩ := sieve (remSet L y x) y.primesBelow
    (fun _ hp => (Nat.prime_of_mem_primesBelow hp).pos)
  refine ⟨fun p => if p < y then b p else 0,t,?_,?_⟩
  · have hl := log_pos (show (1:ℝ)<x by exact_mod_cast hx)
    have hm := rem_bound L y x
    have hm' : ((remSet L y x).card : ℝ) ≤ ((L*x).smoothNumbersUpTo y).card +
      (L+1:ℝ)*((L*x).primeCounting:ℝ) := by exact_mod_cast hm
    have H : ((remSet L y x).card : ℝ)*log x ≤ B*x := by
      have h := mul_le_mul_of_nonneg_right hm' hl.le
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_left hpi (show (0:ℝ) ≤ L+1 by positivity)]
    have he := hsize.trans (mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg _))
    have he' : (t.card : ℝ) ≤ (remSet L y x).card/B := by simpa [div_eq_mul_inv] using he
    have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).mp he') hl.le
    apply le_of_mul_le_mul_right (a := B) _ hB
    linarith
  · intro i hi hit
    by_cases hm : i ∈ remSet L y x
    · obtain ⟨p,hp,hh⟩ := hcover i hm hit
      have hpy := Nat.lt_of_mem_primesBelow hp
      exact ⟨p,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primesBelow hp⟩,by simpa [hpy] using hh⟩
    · simp only [remSet,mem_filter,hi,true_and,not_forall,not_not] at hm
      obtain ⟨p,hp,hyp,hpi⟩ := hm
      exact ⟨p,hp,by simpa [Nat.not_lt.mpr hyp] using Nat.modEq_zero_iff_dvd.mpr hpi⟩

lemma fill (L x : ℕ) (hx : 2 ≤ x) (hpool : 2*x ≤ (x^2).primeCounting)
    (b : ℕ → ℕ) (t : Finset ℕ) (ht : t.card ≤ x)
    (hc : ∀ i ∈ Icc 1 (L*x), i ∉ t → ∃ p ∈ x.primesLE, i ≡ b p [MOD p]) :
    ∃ (P : Finset ℕ) (v : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ x^2) ∧
      (∏ p ∈ P, p) ≤ primorial x * (x^2)^t.card ∧
      ∀ i ∈ Icc 1 (L*x), ∃ p ∈ P, i ≡ v p [MOD p] := by
  classical
  let f (i : t) := Nat.nth Nat.Prime (x+(Fintype.equivFin t i).val)
  have inj : Function.Injective f := by
    intro i j h
    apply (Fintype.equivFin t).injective
    apply Fin.ext
    have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have hlarge (i : t) : x < f i := by
    have := Nat.add_two_le_nth_prime (x+(Fintype.equivFin t i).val)
    dsimp [f]; omega
  have hsmall (i : t) : f i ≤ x^2 := by
    have hi := (Fintype.equivFin t i).isLt
    have he : Fintype.card t = t.card := Fintype.card_coe _
    have h := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x^2+1) (k := x+(Fintype.equivFin t i).val)
      (by change x+_ < (x^2).primeCounting; omega)
    exact Nat.le_of_lt_succ h
  let S := (univ : Finset t).image f
  let v (p : ℕ) := if h : ∃ i : t, f i = p then h.choose.val else b p
  refine ⟨x.primesLE ∪ S,v,?_,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact ⟨Nat.prime_of_mem_primesLE hp,(Nat.le_of_mem_primesLE hp).trans (by nlinarith)⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact ⟨Nat.prime_nth_prime _,hsmall _⟩
  · have hd : Disjoint x.primesLE S := by
      apply disjoint_left.mpr
      intro p hp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hlarge i).not_ge (Nat.le_of_mem_primesLE hp)
    rw [prod_union hd,← primorial_eq_prod_primesLE]
    apply Nat.mul_le_mul_left
    change (∏ p ∈ univ.image f, p) ≤ _
    rw [prod_image (fun i _ j _ h => inj h)]
    calc
      _ ≤ ∏ _i : t, x^2 := Finset.prod_le_prod (by intros; omega) (fun i _ => hsmall i)
      _ = _ := by simp
  · intro i hi
    by_cases hit : i ∈ t
    · let j : t := ⟨i,hit⟩
      have he : ∃ k : t, f k=f j := ⟨j,rfl⟩
      refine ⟨f j,mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩),?_⟩
      rw [show v (f j) = i by simp only [v,dif_pos he]; rw [inj he.choose_spec]]
    · obtain ⟨p,hp,hh⟩ := hc i hi hit
      have he : ¬ ∃ k : t, f k=p := by
        rintro ⟨k,rfl⟩; exact (hlarge k).not_ge (Nat.le_of_mem_primesLE hp)
      exact ⟨p,mem_union_left _ hp,by unfold v; rw [dif_neg he]; exact hh⟩

lemma make_gap (L x : ℕ) (hx : 8 ≤ x) (hL : L ≤ x)
    (P : Finset ℕ) (v : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ x^2)
    (hQ : log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ 5*x)
    (hc : ∀ i ∈ Icc 1 (L*x), ∃ p ∈ P, i ≡ v p [MOD p]) :
    ∃ T : ℕ, x^2+L*x < T ∧ log (2*T:ℝ) ≤ 8*x ∧
      ∀ i ∈ Icc 1 (L*x), ¬ (T-i).Prime := by
  let Q := ∏ p ∈ P, p
  have hp0 (p) (hp : p ∈ P) : p ≠ 0 := (hP p hp).1.ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hn
    exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hn
  let c := Nat.chineseRemainderOfFinset v id P hp0 pp
  have hcr : c.val < Q := Nat.chineseRemainderOfFinset_lt_prod v id hp0 pp
  have hQpos : 0 < Q := prod_pos fun p hp => (hP p hp).1.pos
  let T := (x^2+L*x+1)*Q+c.val
  have hb : x^2+L*x < T := by
    dsimp [T]; nlinarith [Nat.mul_le_mul_left (x^2+L*x+1) (show 1 ≤ Q by omega)]
  refine ⟨T,hb,?_,?_⟩
  · have hT : 2*T ≤ (8*x^2)*Q := by
      dsimp [T]
      nlinarith [Nat.mul_le_mul_right Q (Nat.mul_le_mul_right x hL),
        Nat.mul_le_mul_right Q (show 2 ≤ x^2 by nlinarith)]
    have hR : (2*T:ℝ) ≤ (8*(x:ℝ)^2)*(Q:ℝ) := by exact_mod_cast hT
    have hlog := log_le_log (by positivity : (0:ℝ) < 2*T) hR
    have hxp : (0:ℝ) < x := by exact_mod_cast (show 0<x by omega)
    rw [log_mul (x := 8*(x:ℝ)^2) (by positivity) (by positivity),
      log_mul (x := (8:ℝ)) (by norm_num) (by positivity),log_pow] at hlog
    have h8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    have hxx := log_le_sub_one_of_pos (show (0:ℝ)<x by exact_mod_cast (show 0<x by omega))
    change log (Q:ℝ) ≤ 5*x at hQ
    have hx' : (8:ℝ) ≤ x := by exact_mod_cast hx
    push_cast at hlog
    linarith
  · intro i hi hprime
    obtain ⟨p,hp,hpi⟩ := hc i hi
    have hd : p ∣ Q := dvd_prod_of_mem id hp
    have hTc : T ≡ c.val [MOD p] :=
      Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_right hd _)
    have he := hpi.trans ((c.property p hp).symm.trans hTc.symm)
    have hi' := (mem_Icc.mp hi).2
    have hdiv := (Nat.modEq_iff_dvd' (by omega : i ≤ T)).mp he
    have hpp := (hP p hp).1
    have hps := (hP p hp).2
    exact ((Nat.prime_dvd_prime_iff_eq hpp hprime).mp hdiv).not_lt (by omega)

lemma long_gaps (L : ℕ) (hL : 1 ≤ L) : ∀ᶠ x : ℕ in atTop, ∃ T : ℕ,
    x^2+L*x < T ∧ log (2*T:ℝ) ≤ 8*x ∧ ∀ i ∈ Icc 1 (L*x), ¬ (T-i).Prime := by
  filter_upwards [leftover L hL,pi_pool,eventually_ge_atTop L,eventually_ge_atTop 8] with x h hpool hxL hx
  obtain ⟨b,t,ht,hc⟩ := h
  have hx' : (8:ℝ) ≤ x := by exact_mod_cast hx
  have hl : 1 ≤ log (x:ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have hcard : t.card ≤ x := by
    exact_mod_cast (show (t.card:ℝ) ≤ x by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t.card)])
  obtain ⟨P,v,hP,hQ,hcov⟩ := fill L x (by omega) hpool b t hcard hc
  apply make_gap L x hx hxL P v hP _ hcov
  have hpp : 0 < ∏ p ∈ P, p := prod_pos fun p hp => (hP p hp).1.pos
  have hb := hQ.trans (Nat.mul_le_mul_right _ (primorial_le_four_pow x))
  have hh := log_le_log (by exact_mod_cast hpp : (0:ℝ) < ((∏ p ∈ P, p : ℕ):ℝ))
    (by exact_mod_cast hb : ((∏ p ∈ P, p : ℕ):ℝ) ≤ (4:ℝ)^x * ((x:ℝ)^2)^t.card)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hh
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) x)]

lemma prime_F (n : ℕ) : (F 2 n).Prime := by
  have h (j : ℕ) : 1 < (step 2 j).2 := by
    induction j with
    | zero => decide
    | succ j ih => simp only [step]; omega
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨p,hp,he⟩ := Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr (h n))
    change ((step 2 n).2.primeFactors.sup id).Prime
    rw [← he]
    exact Nat.prime_of_mem_primeFactors hp

end OMAproof
open OMAproof OMA.S_oeis_a083371 Filter Real Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083371.main) := by
  intro H
  obtain ⟨C,hC,he⟩ := (H 2 (by decide)).exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp he.bound
  obtain ⟨K,hK⟩ := exists_nat_gt (8*C+2)
  have hK0 : 0<K := by exact_mod_cast (show (0:ℝ)<K by linarith)
  obtain ⟨x,hx,hN',T,hT,hl,hgap⟩ := ((eventually_ge_atTop 8).and
    ((eventually_ge_atTop N).and (long_gaps (2*K) (by omega)))).exists
  let m := T-K*x
  have hml : m+K*x=T := Nat.sub_add_cancel (by nlinarith)
  have hmx : x ≤ m := by nlinarith
  have hbig := hN (2*m) (by omega)
  have hn : (1:ℝ) ≤ 2*m := by exact_mod_cast (show 1≤2*m by omega)
  change ‖(F 2 (2*m) : ℝ) - ((2*m : ℕ) : ℝ)/2‖ ≤ C * ‖log ((2*m : ℕ) : ℝ)‖ at hbig
  push_cast at hbig
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (log_nonneg hn),abs_le] at hbig
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<2*m)
    (by exact_mod_cast (show 2*m≤2*T by omega) : (2*m:ℝ)≤2*T)
  have hh := mul_le_mul_of_nonneg_left (hlog.trans hl) hC.le
  have hx' : (8:ℝ) ≤ x := by exact_mod_cast hx
  have hrad := mul_lt_mul_of_pos_right hK (by linarith : (0:ℝ)<x)
  have hlo : m < F 2 (2*m) + K*x := by
    exact_mod_cast (show (m:ℝ)<(F 2 (2*m):ℝ)+K*x by linarith)
  have hhi : F 2 (2*m) < m+K*x := by
    exact_mod_cast (show (F 2 (2*m) : ℝ) < (m : ℝ) + K*x by linarith)
  have hj := hgap (T - F 2 (2*m)) (mem_Icc.mpr ⟨by omega,by rw [(show 2*K*x = K*x+K*x by ring)]; omega⟩)
  rw [Nat.sub_sub_self (by omega)] at hj
  exact hj (prime_F _)
