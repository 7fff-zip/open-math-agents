import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib

/-! The least-prime reduction #56334 supplies the case where 23 follows 5 in the
normalized forest of #49794. The increasing-prime validity invariant adapts #61629.
At each step a charge bound excludes all sufficiently large next primes. The remaining
choices give a 1,052-state tree. The kernel checks the arithmetic, all proper-divisor
witnesses used to discard composite candidates, and the frontier between successive chunks. -/

open Finset
namespace TwoDonors
def prods : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | x :: xs, B => prods xs B ++ (if x ≤ B then (prods xs (B / x)).map (fun d => x * d) else [])

def upTo : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (n+1) :: upTo n

theorem prods_mem {s l : List ℕ} (h : s.Sublist l) :
    ∀ B, (∀ x ∈ s, 0 < x) → s.prod ≤ B → s.prod ∈ prods l B := by
  induction h with
  | slnil => intro B _ _; simp [prods]
  | cons x h ih =>
    intro B hp hB
    simp only [prods, List.mem_append]
    exact Or.inl (ih B hp hB)
  | cons_cons x h ih =>
    intro B hp hB
    rename_i s' l'
    have hx : 0 < x := hp x (by simp)
    have hs : ∀ y ∈ s', 0 < y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hpos : 0 < s'.prod := List.prod_pos hs
    rw [List.prod_cons] at hB ⊢
    have hxB : x ≤ B := le_trans (Nat.le_mul_of_pos_right x hpos) hB
    simp only [prods, List.mem_append, if_pos hxB, List.mem_map]
    right
    refine ⟨s'.prod, ih (B / x) hs ?_, rfl⟩
    exact (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hB)

theorem mem_upTo : ∀ n j : ℕ, j ≤ n → j ∈ upTo n := by
  intro n
  induction n with
  | zero => intro j hj; simp [upTo]; omega
  | succ n ih =>
    intro j hj
    simp only [upTo, List.mem_cons]
    rcases Nat.lt_or_ge j (n+1) with h | h
    · exact Or.inr (ih j (by omega))
    · exact Or.inl (by omega)

structure Hyp (T : Finset ℕ) : Prop where
  pr : ∀q∈T,q.Prime ∧ q≠2 ∧ q≠3
  dis : Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ)
  cl : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈T
  un : ∀ q ∈ T, ∀ r ∈ T, ∀ t ∈ T, q ∣ r+1 → q ∣ t+1 → r = t
  sq : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1
  lo : 187353/131072-1/(2:ℚ)^65≤(∏q∈T,(((q:ℚ)+1)/q))
  hi : (∏q∈T,(((q:ℚ)+1)/q))≤187353/131072

structure Valid (T : Finset ℕ) (O : List ℕ) (b pn pd L : ℕ) : Prop where
  opn : ∀ c ∈ T, c ≤ L → (∀ r ∈ T, r ≤ L → ¬ c ∣ r+1) → c ∈ O
  bud : ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 ≤ b
  prd : ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) = (pn:ℚ)/pd

theorem split_odd (n : ℕ) (hn : n ≠ 0) :
    ∃ m, (3^(n.factorization 3) * m) * 2^(n.factorization 2) = n ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ m ∣ n := by
  have hu : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  refine ⟨ordCompl[3] (ordCompl[2] n), ?_, ?_, ?_, ?_⟩
  · have e1 := Nat.ordProj_mul_ordCompl_eq_self n 2
    have e2 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] n) 3
    have hf : (ordCompl[2] n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_ordCompl]
      exact Finsupp.erase_ne (by norm_num)
    rw [← hf, e2, mul_comm]
    exact e1
  · intro h2
    exact Nat.not_dvd_ordCompl Nat.prime_two hn (dvd_trans h2 (Nat.ordCompl_dvd _ _))
  · exact Nat.not_dvd_ordCompl Nat.prime_three hu
  · exact dvd_trans (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _)

theorem inc_valid {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t : ℕ} (V : Valid T O b pn pd L)
    (ht : t ∈ T) (hL : L < t) (hmin : ∀ q ∈ T, L < q → t ≤ q) :
    Valid T (t :: O.filter (fun x => decide ((t+1) % x ≠ 0))) (b - (t+1).factorization 3)
      (pn*(t+1)) (pd*t) t := by
  have ht0 : t ≠ 0 := (H.pr t ht).1.ne_zero
  have e1 : T.filter (fun q => L < q) = insert t (T.filter (fun q => t < q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hLq⟩
      have := hmin q hq hLq
      rcases Nat.eq_or_lt_of_le this with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, hL⟩
      · exact ⟨hq, by omega⟩
  have e2 : T.filter (fun q => q ≤ t) = insert t (T.filter (fun q => q ≤ L)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqt⟩
      by_cases h : q = t
      · exact Or.inl h
      · right
        refine ⟨hq, ?_⟩
        by_contra hc
        have := hmin q hq (by omega)
        omega
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hq, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hct hno
    by_cases h : c = t
    · subst h; exact List.mem_cons_self
    · have hcL : c ≤ L := by
        by_contra hh
        have := hmin c hc (by omega)
        omega
      have hcO := V.opn c hc hcL (fun r hr hrL => hno r hr (by omega))
      have hnd : ¬ c ∣ t+1 := hno t ht le_rfl
      apply List.mem_cons_of_mem
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hcO, fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)⟩
  · have hb := V.bud
    rw [e1, Finset.sum_insert (by simp)] at hb
    omega
  · rw [e2, Finset.prod_insert (by simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hL), V.prd]
    push_cast
    ring

theorem prod_ge {T : Finset ℕ} (H : Hyp T) (L : ℕ) :
    ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) ≤ ∏ q ∈ T, (((q:ℚ)+1)/q) := by
  have hpos : ∀ q ∈ T, (0:ℚ) ≤ ((q:ℚ)+1)/q := fun q _ => by positivity
  have hone : ∀ q ∈ T, (1:ℚ) ≤ ((q:ℚ)+1)/q := by
    intro q hq
    have : (0:ℚ) < q := by exact_mod_cast (H.pr q hq).1.pos
    rw [le_div_iff₀ this]; linarith
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q ≤ L)]
  have h1 : (1:ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q ≤ L), (((q:ℚ)+1)/q) := by
    have := Finset.prod_le_prod (s := T.filter (fun q : ℕ => ¬ q ≤ L)) (f := fun _ : ℕ => (1:ℚ))
      (g := fun q : ℕ => ((q:ℚ)+1)/q) (fun _ _ => zero_le_one)
      (fun q hq => hone q (Finset.mem_filter.mp hq).1)
    simpa using this
  have h0 : (0:ℚ) ≤ ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) :=
    Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
  exact le_mul_of_one_le_right h0 h1




/-- A sum of positive charges below one controls the multiplicative path corrections. -/
theorem product_charge {ι : Type*} (S : Finset ι) (u : ι → ℚ)
    (hu : ∀ p ∈ S, 0 ≤ u p) (hs : ∑ p ∈ S,u p < 1) :
    ∏ p ∈ S, (1 + u p) ≤ 1 / (1 - ∑ p ∈ S, u p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h : 0 ≤ u p := hu p (mem_insert_self ..)
    have hrest : ∀ q ∈ S, 0 ≤ u q := fun q hq => hu q (mem_insert_of_mem hq)
    have hsum := sum_nonneg hrest
    rw [sum_insert hp] at hs ⊢
    rw [prod_insert hp]
    have hs' : (∑ q ∈ S,u q) < 1 := by linarith
    have h0 : 0 < 1 - (∑ q ∈ S, u q) := by linarith
    have h1 : 0 < 1 - (u p + ∑ q ∈ S, u q) := by linarith
    calc
      _ ≤ (1 + u p) * (1 / (1 - ∑ q ∈ S, u q)) := mul_le_mul_of_nonneg_left (ih hrest hs') (by linarith)
      _ ≤ _ := by
        rw [mul_one_div, div_le_div_iff₀ h0 h1]
        nlinarith [mul_nonneg h hsum, sq_nonneg (u p)]

/-- The combination of the ordinary paths and the Mersenne paths cannot reach the required mass. -/
theorem combined_charge {pref target cap tail mers : ℚ} (hp : 0 ≤ pref) (ht : 0 < target)
    (hc : 0 ≤ cap) (hm : 0 ≤ mers) (hm1 : mers < 1)
    (hmB : tail ≤ 1 / (1-mers)) (hroom : cap+mers < 1-pref/target) :
    pref * ((1/(1-cap)) * tail) < target := by
  have hcomp : 0 ≤ pref/target := div_nonneg hp ht.le
  have h0 : 0 < 1-cap := by linarith
  have h1 : 0 < 1-mers := by linarith
  have hplus : pref/target < (1-cap)*(1-mers) := by nlinarith [mul_nonneg hc hm]
  have hnum : pref < target*((1-cap)*(1-mers)) := by
    simpa [mul_comm target] using (div_lt_iff₀ ht).mp hplus
  calc
    _ ≤ pref * ((1/(1-cap)) * (1/(1-mers))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmB (by positivity)) hp
    _ = pref / ((1-cap)*(1-mers)) := by simp [div_eq_mul_inv, mul_comm]
    _ < _ := (div_lt_iff₀ (mul_pos h0 h1)).mpr hnum




/-- For primes of the form 2^j-1 below 2^61-1 the possible exponents form a short list. -/
private def compositeDivisor : ℕ → ℕ
  | 4 => 3
  | 6 => 3
  | 8 => 3
  | 9 => 7
  | 10 => 3
  | 11 => 23
  | 12 => 3
  | 14 => 3
  | 15 => 7
  | 16 => 3
  | 18 => 3
  | 20 => 3
  | 21 => 7
  | 22 => 3
  | 23 => 47
  | 24 => 3
  | 25 => 31
  | 26 => 3
  | 27 => 7
  | 28 => 3
  | 29 => 233
  | 30 => 3
  | 32 => 3
  | 33 => 7
  | 34 => 3
  | 35 => 31
  | 36 => 3
  | 37 => 223
  | 38 => 3
  | 39 => 7
  | 40 => 3
  | 41 => 13367
  | 42 => 3
  | 43 => 431
  | 44 => 3
  | 45 => 7
  | 46 => 3
  | 47 => 2351
  | 48 => 3
  | 49 => 127
  | 50 => 3
  | 51 => 7
  | 52 => 3
  | 53 => 6361
  | 54 => 3
  | 55 => 23
  | 56 => 3
  | 57 => 7
  | 58 => 3
  | 59 => 179951
  | 60 => 3
  | _ => 1

private theorem short_table : ∀ e : Fin 61, let p := 2^e.val-1
    p ≤ 1 ∨ p ∈ ({3,7,31,127,8191,131071,524287,2147483647} : Finset ℕ) ∨
    (1 < compositeDivisor e ∧ compositeDivisor e < p ∧ p % compositeDivisor e = 0) := by
  decide +kernel

def mersenneLower (z : ℕ) : ℕ :=
  if z ≤ 31 then 31 else if z ≤ 127 then 127 else if z ≤ 8191 then 8191
  else if z ≤ 131071 then 131071 else if z ≤ 524287 then 524287
  else if z ≤ 2147483647 then 2147483647 else 2305843009213693951

theorem mersenneLower_ge (z : ℕ) : 31 ≤ mersenneLower z := by
  unfold mersenneLower
  split_ifs <;> omega

theorem mersenneLower_le {p e z : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7)
    (hpow : p+1 = 2^e) (hz : z ≤ p) : mersenneLower z ≤ p := by
  by_cases he : e < 61
  · have tab := short_table ⟨e,he⟩
    dsimp only at tab
    rw [← hpow, Nat.add_sub_cancel] at tab
    rcases tab with h | h | ⟨h,lt,md⟩
    · have := hp.two_le; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      unfold mersenneLower
      split_ifs <;> omega
    · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero md) with hh | hh <;> omega
  · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show 61 ≤ e by omega)
    rw [← hpow] at hl
    norm_num at hl
    unfold mersenneLower
    split_ifs <;> omega


/-- First exponent e with lo < w * 2^e - 1, when w is positive. -/
def windowExp (w lo : ℕ) : ℕ :=
  if lo+1 < w then 0 else ((lo+1)/w).log2+1

/-- Enumerate the successive values u*2^k-1 up to an inclusive upper cutoff. -/
def windowRay : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel+1, u, hi =>
    if u ≤ hi+1 then (u-1) :: windowRay fuel (2*u) hi else []

def windowCands (keep : ℕ → Bool) (O : List ℕ) (b lo hi : ℕ) : List (ℕ × ℕ × ℕ) :=
  (prods O (hi+1)).flatMap fun m =>
    (upTo b).flatMap fun j =>
      let w := 3^j*m
      let u := w * 2^(windowExp w lo)
      (windowRay ((hi+1).log2+1) u hi).filterMap fun t =>
        if lo < t ∧ keep t then some (t,j,m) else none

theorem windowRay_mem {e u t hi fuel : ℕ} (he : e < fuel) (ht : t≤hi)
    (hw : u*2^e=t+1) : t ∈ windowRay fuel u hi := by
  induction fuel generalizing e u with
  | zero => omega
  | succ fuel ih =>
    have hu : u ≤ hi+1 := by
      have h := Nat.le_mul_of_pos_right u (show 0 < 2^e by positivity)
      omega
    simp only [windowRay, if_pos hu, List.mem_cons]
    cases e with
    | zero => left; simp only [pow_zero, mul_one] at hw; omega
    | succ e =>
      right
      apply ih (e := e) (by omega)
      rw [← hw, pow_succ]
      ring

theorem windowCands_mem {keep : ℕ → Bool} {O : List ℕ} {m b e j lo hi t : ℕ}
    (hm : m ∈ prods O (hi+1)) (hj : j≤b) (hpos : 0 < m) (htlo : lo<t) (hthi : t≤hi)
    (he : (3^j*m)*2^e=t+1) (hp : keep t=true) :
    (t,j,m) ∈ windowCands keep O b lo hi := by
  let w := 3^j*m
  have hw : 0<w := by dsimp [w]; positivity
  have he' : w*2^e=t+1 := he
  let k := windowExp w lo
  have hk : k≤e := by
    dsimp [k,windowExp]
    split
    · omega
    · rename_i h
      have hd := Nat.div_pos (Nat.le_of_not_gt h) hw
      have hpow : (lo+1)/w < 2^e := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm,he']; omega)
      have := (Nat.log2_lt hd.ne').mpr hpow
      omega
  have hp2 : 2^e ≤ hi+1 := by
    have hh := Nat.le_mul_of_pos_left (2^e) hw
    omega
  have hlog := (Nat.le_log2 (n:=hi+1) (by omega)).mpr hp2
  have hmem := windowRay_mem (e:=e-k) (fuel:=(hi+1).log2+1)
    (u:=w*2^k) (by omega) hthi (by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hk,he'])
  apply List.mem_flatMap.mpr
  refine ⟨m, hm, List.mem_flatMap.mpr ⟨j, mem_upTo b j hj, List.mem_filterMap.mpr ⟨t,hmem,?_⟩⟩⟩
  simp [htlo,hp]

/-- A candidate with its exact ternary cost and its full squarefree open-root product. -/
structure WindowRecord (O : List ℕ) (t m : ℕ) : Prop where
  eqn : (3^(t+1).factorization 3*m)*2^(t+1).factorization 2=t+1
  coprime_two : ¬ 2 ∣ m
  coprime_three : ¬ 3 ∣ m
  dvd : m ∣ t+1
  squarefree : Squarefree m
  roots : ∀ q ∈ m.primeFactors, q ∈ O

/-- All nonbinary, nonternary factors have been exposed below L. This applies to both
the least remaining element and the heads of the forest remainder theorem. -/
theorem mem_window_of_support {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t∈T) (hL : L<t) (htlo : lo<t) (hthi : t≤hi)
    (hsupport : ∀ q, q.Prime → q≠2 → q≠3 → q∣t+1 → q≤L) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  classical
  obtain ⟨m, hm, m2, m3, mdvd⟩ := split_odd (t+1) (by omega)
  have hjb := (Finset.single_le_sum (f := fun q => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨ht, hL⟩)).trans V.bud
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos mdvd (by omega)
  have hsf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxm : x ∣ m := dvd_trans (Dvd.intro x rfl) hxx
    have hx2 : x ≠ 2 := by rintro rfl; exact m2 hxm
    have hx3 : x ≠ 3 := by rintro rfl; exact m3 hxm
    exact H.sq t ht x hx hx2 hx3 (dvd_trans hxm mdvd) (by rw [pow_two]; exact dvd_trans hxx mdvd)
  have hO : ∀ q ∈ m.primeFactors, q ∈ O := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by rintro rfl; exact m2 hqm
    have hq3 : q ≠ 3 := by rintro rfl; exact m3 hqm
    have hqt := hqm.trans mdvd
    have hqT := H.cl t ht q hqp hq2 hq3 hqt
    refine V.opn q hqT (hsupport q hqp hq2 hq3 hqt) ?_
    intro r hr hrL hdiv
    have := H.un q hqT t ht r hr hqt hdiv
    omega
  let s := O.dedup.filter (fun x => decide (x ∈ m.primeFactors))
  have hsub : s.Sublist O := List.Sublist.trans List.filter_sublist (List.dedup_sublist O)
  have hnd : s.Nodup := (List.nodup_dedup O).filter _
  have hsf' : s.toFinset = m.primeFactors := by
    ext x
    simp only [s, List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hO x h, h⟩⟩
  have hprod : s.prod = m := by
    have h1 := List.prod_toFinset (fun x : ℕ => x) hnd
    simp only [List.map_id'] at h1
    rw [← h1, hsf']
    exact Nat.prod_primeFactors_of_squarefree hsf
  have hmem : m ∈ prods O (hi+1) := by
    rw [← hprod]
    refine prods_mem hsub _ ?_ ?_
    · intro x hx
      have : x ∈ s.toFinset := List.mem_toFinset.mpr hx
      rw [hsf'] at this
      exact (Nat.prime_of_mem_primeFactors this).pos
    · rw [hprod]
      have := Nat.le_of_dvd (by omega) mdvd
      omega
  exact ⟨m, ⟨hm,m2,m3,mdvd,hsf,hO⟩, windowCands_mem hmem hjb hm0 htlo hthi hm hp⟩

theorem mem_window_of_head {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t ∈ T \ T.filter (fun q => q≤L)) (htlo : lo<t) (hthi : t≤hi)
    (hsupport : ∀ q, q.Prime → q≠2 → q∣t+1 → q∈insert 3 (T.filter fun q => q≤L)) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  obtain ⟨htT,htK⟩ := Finset.mem_sdiff.mp ht
  have hL : L<t := by
    by_contra! h
    exact htK (Finset.mem_filter.mpr ⟨htT,h⟩)
  apply mem_window_of_support H V hp htT hL htlo hthi
  intro q hq hq2 hq3 hd
  exact (Finset.mem_filter.mp ((Finset.mem_insert.mp (hsupport q hq hq2 hd)).resolve_left hq3)).2

theorem mem_window_of_least {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t∈T) (hL : L<t) (htlo : lo<t) (hthi : t≤hi)
    (hmin : ∀ q∈T, L<q → t≤q) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  apply mem_window_of_support H V hp ht hL htlo hthi
  intro q hq hq2 hq3 hd
  by_contra! h
  have hl := hmin q (H.cl t ht q hq hq2 hq3 hd) h
  have qt := Nat.le_of_dvd (show 0<t+1 by omega) hd
  have hoq := hq.eq_two_or_odd.resolve_left hq2
  have hot := (H.pr t ht).1.eq_two_or_odd.resolve_left (H.pr t ht).2.1
  have hqt : q=t := by omega
  subst q
  have := Nat.dvd_sub hd (dvd_refl t)
  simp only [Nat.add_sub_cancel_left] at this
  have := Nat.le_of_dvd (by decide : 0<1) this
  have := hq.two_le
  omega

/-- Among primes above 3, the prime divisors of the stored product are exactly the
prime divisors of t+1; no factor of the candidate can be hidden from its charge. -/
theorem WindowRecord.mem_primeFactors_iff {O : List ℕ} {t m q : ℕ}
    (r : WindowRecord O t m) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    q ∈ m.primeFactors ↔ q ∣ t+1 := by
  constructor
  · exact fun hm => (Nat.dvd_of_mem_primeFactors hm).trans r.dvd
  · intro hd
    have hm : m ≠ 0 := (Nat.pos_of_dvd_of_pos r.dvd (by omega)).ne'
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, hm⟩
    rw [←r.eqn] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have h3 := hq.dvd_of_dvd_pow h
        exact (hq3 (((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hq.ne_one)).elim
      · exact h
    · have h2 := hq.dvd_of_dvd_pow h
      exact (hq2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hq.ne_one)).elim

/-- Every head has a positive charge from its exact ternary exponent or a
nontrivial open-root divisor. -/
theorem WindowRecord.charged_of_head {T : Finset ℕ} {O : List ℕ} {t m L : ℕ}
    (r : WindowRecord O t m) (H : Hyp T)
    (hex : ∃ q ∈ insert 3 (T.filter fun q => q≤L), q ∣ t+1) :
    0 < (t+1).factorization 3 ∨ 1 < m := by
  obtain ⟨q, hq, hd⟩ := hex
  rcases Finset.mem_insert.mp hq with rfl | hle
  · exact Or.inl (Nat.prime_three.factorization_pos_of_dvd (by omega) hd)
  · obtain ⟨hqT, _⟩ := Finset.mem_filter.mp hle
    obtain ⟨hp, h2, h3⟩ := H.pr q hqT
    have hmem := (r.mem_primeFactors_iff hp h2 h3).mpr hd
    have hqle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos r.dvd (by omega)) (Nat.dvd_of_mem_primeFactors hmem)
    exact Or.inr (lt_of_lt_of_le hp.one_lt hqle)

/-- The open ordinary heads and Mersenne heads bound the entire remaining forest. -/
theorem forest_split {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L : ℕ}
    (V : Valid T O b pn pd L) :
    ∃ Hs M : Finset ℕ,
      Hs ⊆ T \ T.filter (fun q => q ≤ L) ∧ M ⊆ T \ T.filter (fun q => q ≤ L) ∧
      (∀ p ∈ Hs, (∃ q∈insert 3 (T.filter (fun q => q ≤ L)),q∣p+1) ∧
        ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 (T.filter (fun q => q ≤ L))) ∧
      (∀ p ∈ M, ∃ e : ℕ,p+1=2^e) ∧ Hs.card ≤ O.length+b ∧
      (∏ q ∈ T, (((q:ℚ)+1)/q)) ≤ (pn:ℚ)/pd *
        ((∏ p ∈ Hs, (((p:ℚ)+1)/(p-1))) * ∏ p ∈ M, (((p:ℚ)+1)/(p-1))) := by
  classical
  obtain ⟨Hs, M, hH, hM, hHp, hMp, hHu, hHo, hle⟩ :=
    E11EightMod48.E5RemainderLeaves.multi_remainder (Q := T) (K := T.filter (fun q => q ≤ L)) (Finset.filter_subset _ _) H.pr H.cl H.un
  beta_reduce at hle
  rw [V.prd] at hle
  have hbig : ∀ p ∈ T \ T.filter (fun q => q ≤ L), L+1 ≤ p ∧ p ∈ T := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hp
    exact ⟨hp.2 hp.1, hp.1⟩
  have hcard : Hs.card ≤ O.length + b := by
    have hsplit : Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card +
        (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
      calc Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) ∪
            Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
            apply Finset.card_le_card
            intro p hp
            by_cases h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hA : (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ O.length := by
      let f : ℕ → ℕ := fun p => if h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1 then h.choose else 0
      have hf : ∀ p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
          f p ∈ T.filter (fun q => q ≤ L) ∧ f p ∣ p+1 := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [f, dif_pos h]
        exact h.choose_spec
      calc _ ≤ O.toFinset.card := by
            apply Finset.card_le_card_of_injOn f
            · intro p hp
              have hp' : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              obtain ⟨hK, hd⟩ := hf p hp'
              have hpH := (Finset.mem_filter.mp hp').1
              have hK' := Finset.mem_filter.mp hK
              have := List.mem_toFinset.mpr (V.opn (f p) hK'.1 hK'.2 (fun r hr hrL =>
                hHo p hpH (f p) hK hd r (Finset.mem_filter.mpr ⟨hr, hrL⟩)))
              simpa using this
            · intro p hp p' hp' he
              have hp1 : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              have hp2 : p' ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp'
              obtain ⟨hK, hd⟩ := hf p hp1
              obtain ⟨hK', hd'⟩ := hf p' hp2
              rw [← he] at hd'
              exact hHu p (Finset.mem_filter.mp hp1).1 p' (Finset.mem_filter.mp hp2).1 (f p) hK hd hd'
        _ ≤ O.length := List.toFinset_card_le O
    have hB : (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ b := by
      calc _ = ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1), 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
              (p+1).factorization 3 := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hpH, hno⟩ := Finset.mem_filter.mp hp
            obtain ⟨⟨q, hq, hqd⟩, _⟩ := hHp p hpH
            rw [Finset.mem_insert] at hq
            rcases hq with rfl | hq
            · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hqd
            · exact absurd ⟨q, hq, hqd⟩ hno
        _ ≤ ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 := by
            apply Finset.sum_le_sum_of_subset
            intro p hp
            obtain ⟨h1, h2⟩ := hbig p (hH (Finset.mem_filter.mp hp).1)
            exact Finset.mem_filter.mpr ⟨h2, by omega⟩
        _ ≤ b := V.bud
    omega
  exact ⟨Hs,M,hH,hM,hHp,hMp,hcard,hle⟩

/-- The possible Mersenne heads are separated by doubling. -/
theorem mersenne_product {T : Finset ℕ} (H : Hyp T) (M : Finset ℕ) (z : ℕ)
    (sub : M ⊆ T) (hz : ∀ p ∈ M, z ≤ p) (hp : ∀ p ∈ M, ∃ e : ℕ, p+1=2^e) :
    (∏ p ∈ M, (((p:ℚ)+1)/(p-1))) ≤
      1 / (1 - 4 / ((mersenneLower z:ℚ) - 1)) := by
  let m := mersenneLower z
  have hm : 31 ≤ m := mersenneLower_ge z
  have hl (p : ℕ) (h : p ∈ M) : m ≤ p := by
    obtain ⟨e,he⟩ := hp p h
    exact mersenneLower_le (H.pr p (sub h)).1 (H.pr p (sub h)).2.2
      (fun hh => Finset.disjoint_left.mp H.dis (sub h) (by simp [hh])) he (hz p h)
  have sep (p : ℕ) (h : p ∈ M) (q : ℕ) (hq : q ∈ M) (hlt : p<q) : 2*p+1≤q := by
    obtain ⟨e,he⟩ := hp p h
    obtain ⟨e',he'⟩ := hp q hq
    have hpow : 2^e < 2^e' := by omega
    have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1≤e' by omega)
    rw [pow_succ] at hu
    omega
  have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound M.card M m rfl (by omega) hl sep
  apply ht.trans
  change ((m:ℚ)+1)/(m-3) ≤ 1/(1-4/((m:ℚ)-1))
  have hmm : (31:ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m:ℚ)-1 := by linarith
  have h3 : 0 < (m:ℚ)-3 := by linarith
  have hd : 0 < 1-4/((m:ℚ)-1) := by
    rw [sub_pos, div_lt_one h1]; linarith
  rw [div_le_div_iff₀ h3 hd]
  field_simp [h1.ne']
  nlinarith

/-- The numerator accumulator and denominator accumulator are kept unreduced. -/
structure AdaptiveState where
  roots : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  level : ℕ
  deriving Inhabited, Repr, DecidableEq

def adaptiveDen : ℕ := 2^65
def adaptiveHi : ℕ := 187353 * 2^48
def adaptiveLo : ℕ := adaptiveHi-1
def ceilRatio (a b : ℕ) : ℕ := (a+b-1)/b

/-- Adding y contributes (y+1)/y. The target upper endpoint therefore forces y≥lb. -/
def adaptiveLower (s : AdaptiveState) : ℕ :=
  max (s.level+1) (ceilRatio (adaptiveDen*s.num) (adaptiveHi*s.den-adaptiveDen*s.num))

def adaptiveHorizon (s : AdaptiveState) (lb : ℕ) : ℕ :=
  let a := adaptiveLo*s.den
  max lb (10*(s.roots.length+s.budget+1)*a/(a-adaptiveDen*s.num)+20)

/-- A power of two, 256 times the next power of two strictly above H+1. -/
def adaptiveScale (H : ℕ) : ℕ := 2^((H+1).log2+9)

def adaptiveInsert {α : Type} (key : α → ℕ) (v : α) : List α → List α
  | [] => [v]
  | x::xs => if key v ≤ key x then v::x::xs else x::adaptiveInsert key v xs

def adaptiveSort {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x::xs => adaptiveInsert key x (adaptiveSort key xs)

def adaptiveCandList (keep : ℕ → Bool) (s : AdaptiveState) (lb H : ℕ) : List (ℕ × ℕ × ℕ) :=
  adaptiveSort (fun q => q.1) (windowCands keep s.roots s.budget (lb-1) H)

theorem adaptiveInsert_perm {α : Type} (key : α → ℕ) (v : α) (xs : List α) :
    (adaptiveInsert key v xs).Perm (v::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [adaptiveInsert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap _ _ _)

theorem adaptiveSort_perm {α : Type} (key : α → ℕ) (xs : List α) :
    (adaptiveSort key xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (adaptiveInsert_perm key x _).trans (ih.cons x)

theorem mem_adaptiveCandList_iff {keep : ℕ → Bool} {s : AdaptiveState} {lb H : ℕ}
    {q : ℕ × ℕ × ℕ} :
    q ∈ adaptiveCandList keep s lb H ↔ q ∈ windowCands keep s.roots s.budget (lb-1) H :=
  (adaptiveSort_perm _ _).mem_iff

def adaptiveCost (scale base : ℕ) (q : ℕ × ℕ × ℕ) : ℕ :=
  if q.2.1 = 0 ∧ q.2.2 = 1 then 0 else ceilRatio (2*scale) (q.1-1) - base

def adaptiveChild (s : AdaptiveState) (q : ℕ × ℕ × ℕ) : AdaptiveState :=
  ⟨adaptiveSort id (q.1 :: s.roots.filter (fun x => decide ((q.1+1) % x ≠ 0))),
    s.budget-q.2.1, s.num*(q.1+1), s.den*q.1, q.1⟩

/-- Quantities computed once for the chosen arity. -/
structure AdaptiveWindow where
  lb : ℕ
  horizon : ℕ
  scale : ℕ
  base : ℕ
  cand : List (ℕ × ℕ × ℕ)
  pre : List (ℕ × ℕ × ℕ)
  rest : List (ℕ × ℕ × ℕ)
  z : ℕ
  mers : ℕ
  total : ℕ

def adaptiveData (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ) : AdaptiveWindow :=
  let lb := adaptiveLower s
  let H := adaptiveHorizon s lb
  let Q := adaptiveScale H
  let base := ceilRatio (2*Q) (H-1)
  let cs := adaptiveCandList keep s lb H
  let pre := cs.take arity
  let rest := cs.drop arity
  let z := (pre.getLast?.map (fun q => q.1+1)).getD lb
  ⟨lb,H,Q,base,cs,pre,rest,z,ceilRatio (4*Q) (mersenneLower z-1),
    (rest.map (adaptiveCost Q base)).sum⟩

def AdaptivePass (s : AdaptiveState) (arity : ℕ) (w : AdaptiveWindow) : Prop :=
  let a := adaptiveLo*s.den
  let v := adaptiveDen*s.num
  0 < s.den ∧ v < a ∧ w.pre.length = arity ∧ w.z ≤ w.horizon+1 ∧
    w.pre.all (fun q => decide (q.1 < w.z)) = true ∧
    w.rest.all (fun q => decide (w.z ≤ q.1)) = true ∧
    ((s.roots.length+s.budget)*w.base+w.total+w.mers)*a < (a-v)*w.scale

instance (s : AdaptiveState) (arity : ℕ) (w : AdaptiveWindow) : Decidable (AdaptivePass s arity w) := by
  unfold AdaptivePass
  infer_instance

/-- Supplied arities are accepted only when all arithmetic and both sides of the cutoff hold. -/
def adaptiveStep (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ) : Option (List AdaptiveState) :=
  let w := adaptiveData keep s arity
  if AdaptivePass s arity w then some (w.pre.map (adaptiveChild s)) else none

theorem adaptiveStep_some_iff (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ)
    (kids : List AdaptiveState) :
    adaptiveStep keep s arity = some kids ↔
      let w := adaptiveData keep s arity
      AdaptivePass s arity w ∧ w.pre.map (adaptiveChild s) = kids := by
  by_cases h : AdaptivePass s arity (adaptiveData keep s arity) <;> simp [adaptiveStep, h]

theorem ceilRatio_le {a b c : ℕ} (hb : 0 < b) : ceilRatio a b ≤ c ↔ a ≤ c*b := by
  rw [ceilRatio, Nat.div_le_iff_le_mul hb]
  omega

theorem ceilRatio_covers (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ceilRatio a b * b :=
  (ceilRatio_le hb).mp le_rfl

/-- The high endpoint forces a lower bound on each subsequent factor. -/
theorem lower_for_each {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState)
    (V : Valid T s.roots s.budget s.num s.den s.level)
    (pos : 0 < s.den) (gap : adaptiveDen*s.num < adaptiveLo*s.den)
    {p : ℕ} (hp : p ∈ T) (hl : s.level < p) : adaptiveLower s ≤ p := by
  classical
  have denpos : (0:ℚ)<s.den := by exact_mod_cast pos
  have ppos : (0:ℚ)<p := by exact_mod_cast (H.pr p hp).1.pos
  let K := T.filter (fun q => q ≤ s.level)
  have hk : p ∉ K := by simp [K,hl.not_ge]
  have small : insert p K ⊆ T := insert_subset hp (filter_subset _ _)
  have hprod : ∏ x ∈ insert p K, (((x:ℚ)+1)/x) ≤ ∏ x ∈ T, (((x:ℚ)+1)/x) := by
    apply prod_le_prod_of_subset_of_one_le small (fun x _ => by positivity)
    intro q hq _
    rw [one_le_div (by exact_mod_cast (H.pr q hq).1.pos)]
    linarith
  have hle := hprod.trans H.hi
  rw [prod_insert hk, show (∏ x ∈ K, (((x:ℚ)+1)/x)) = (s.num:ℚ)/s.den from V.prd] at hle
  have raw : adaptiveDen*s.num*(p+1) ≤ adaptiveHi*s.den*p := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos ppos denpos) (by norm_num)] at hle
    unfold adaptiveDen adaptiveHi
    exact_mod_cast (show (2^65:ℚ)*s.num*(p+1) ≤ (187353*2^48:ℚ)*s.den*p by
      nlinarith only [hle])
  have gpos : 0 < adaptiveHi*s.den-adaptiveDen*s.num := by
    have hhi : adaptiveLo ≤ adaptiveHi := Nat.sub_le _ _
    have := Nat.mul_le_mul_right s.den hhi
    omega
  apply max_le (by omega)
  apply (ceilRatio_le gpos).mpr
  rw [Nat.mul_sub, Nat.mul_comm p (adaptiveHi * s.den), Nat.mul_comm p (adaptiveDen*s.num)]
  rw [Nat.mul_add, Nat.mul_one] at raw
  omega

theorem rounded_le {n d Q : ℕ} (hd : 1 < d) (hQ : 0 < Q) :
    (n:ℚ)/((d:ℚ)-1) ≤ (ceilRatio (n*Q) (d-1):ℚ)/Q := by
  have hr : (0:ℚ) < (d:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hd)
  have hn := ceilRatio_covers (n*Q) (show 0<d-1 by omega)
  have hcast : ((n:ℚ)*Q) ≤ (ceilRatio (n*Q) (d-1):ℚ) * (((d-1:ℕ):ℚ)) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
  exact (div_le_div_iff₀ hr (by exact_mod_cast hQ)).mpr hcast

theorem integer_room {a v Q c m : ℕ} (ha : 0 < a) (hq : 0 < Q) (hv : v ≤ a)
    (h : (c+m)*a < (a-v)*Q) :
    (c:ℚ)/Q + (m:ℚ)/Q < 1 - (v:ℚ)/a := by
  have ia : (0:ℚ) < a := by exact_mod_cast ha
  have iq : (0:ℚ) < Q := by exact_mod_cast hq
  have hn : ((c:ℚ)+m)*a < (((a-v:ℕ):ℚ))*Q := by exact_mod_cast h
  rw [Nat.cast_sub hv] at hn
  rw [← add_div, show (1:ℚ) - v / a = (a-v)/a by field_simp]
  exact (div_lt_div_iff₀ iq ia).mpr hn


/-- A head pays the base price once. Every excess is witnessed by a record with
that head as its key. Repeated records are harmless in the upper bound. -/
theorem sum_head_prices {α : Type*} (heads : Finset ℕ) (records : List α)
    (key : α → ℕ) (cost : α → ℕ) (price : ℕ → ℕ) (base : ℕ)
    (covered : ∀ p ∈ heads, price p ≤ base ∨
      ∃ r ∈ records, key r = p ∧ price p ≤ base + cost r) :
    ∑ p ∈ heads, price p ≤ heads.card * base + (records.map cost).sum := by
  classical
  let row (rs : List α) (p : ℕ) := (rs.map fun r => if key r = p then cost r else 0).sum
  have one (p : ℕ) (hp : p ∈ heads) : price p ≤ base + row records p := by
    rcases covered p hp with small | ⟨r, hr, hk, h⟩
    · omega
    · have mem : cost r ∈ records.map (fun x => if key x = p then cost x else 0) :=
        List.mem_map.mpr ⟨r, hr, by simp [hk]⟩
      exact h.trans (Nat.add_le_add_left (List.le_sum_of_mem mem) base)
  have each_record : ∀ rs : List α, ∑ p ∈ heads, row rs p ≤ (rs.map cost).sum := by
    intro rs
    induction rs with
    | nil => simp [row]
    | cons r rs ih =>
      change (∑ p ∈ heads, ((if key r = p then cost r else 0) + row rs p)) ≤ cost r + (rs.map cost).sum
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      exact Nat.add_le_add (by split <;> omega) ih
  calc ∑ p ∈ heads, price p ≤ ∑ p ∈ heads, (base + row records p) := Finset.sum_le_sum one
       _ = heads.card * base + ∑ p ∈ heads, row records p := by simp [Finset.sum_add_distrib]
       _ ≤ heads.card * base + (records.map cost).sum := Nat.add_le_add_left (each_record records) _

/-- Integer surcharge accounting for the non-Mersenne heads in an adaptive state. -/
theorem sum_adaptive_prices (heads : Finset ℕ) (records : List (ℕ × ℕ × ℕ))
    (Q base : ℕ) (covered : ∀ p ∈ heads, base < ceilRatio (2*Q) (p-1) →
      ∃ r ∈ records, r.1 = p ∧ (0 < r.2.1 ∨ r.2.2 ≠ 1)) :
    ∑ p ∈ heads, ceilRatio (2*Q) (p-1) ≤ heads.card * base + (records.map (adaptiveCost Q base)).sum := by
  apply sum_head_prices heads records Prod.fst (adaptiveCost Q base) (fun p => ceilRatio (2*Q) (p-1)) base
  intro p hp
  by_cases small : ceilRatio (2*Q) (p-1) ≤ base
  · exact Or.inl small
  · obtain ⟨r, hr, hk, hn⟩ := covered p hp (by omega)
    refine Or.inr ⟨r, hr, hk, ?_⟩
    have nontrivial : ¬ (r.2.1 = 0 ∧ r.2.2 = 1) := by omega
    simp only [adaptiveCost, if_neg nontrivial, hk]
    omega

theorem head_prices_bound {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) (k : ℕ)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true)
    (V : Valid T s.roots s.budget s.num s.den s.level) (lev : 1 ≤ s.level)
    (pass : AdaptivePass s k (adaptiveData keep s k))
    (hz : ∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p)
    (heads : Finset ℕ) (headSub : heads ⊆ T \ T.filter (fun q => q ≤ s.level))
    (info : ∀ p ∈ heads, (∃ q∈insert 3 (T.filter (fun q => q ≤ s.level)),q∣p+1) ∧
      ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 (T.filter (fun q => q ≤ s.level))) :
    let w := adaptiveData keep s k
    ∑ p ∈ heads, ceilRatio (2*w.scale) (p-1) ≤ heads.card*w.base+w.total := by
  classical
  let w := adaptiveData keep s k
  obtain ⟨hd, gap, _, _, preCut, _, _⟩ := pass
  change w.pre.all _ = true at preCut
  have lb0 : s.level+1 ≤ w.lb := le_max_left _ _
  have lbH : w.lb ≤ w.horizon := le_max_left _ _
  have beyond {p : ℕ} (hp : p ∈ T \ T.filter (fun q => q ≤ s.level)) :
      p ∈ T ∧ s.level < p := by
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem, lt_of_not_ge (fun le => out (Finset.mem_filter.mpr ⟨mem,le⟩))⟩
  apply sum_adaptive_prices heads w.rest w.scale w.base
  intro p hp costly
  obtain ⟨pt, pl⟩ := beyond (headSub hp)
  have lower : w.lb ≤ p := lower_for_each H s V hd gap pt pl
  have upper : p ≤ w.horizon := by
    by_contra! outside
    have bound := ceilRatio_covers (2*w.scale) (show 0 < w.horizon-1 by omega)
    have denle : w.horizon-1 ≤ p-1 := by omega
    have bd : 2*w.scale ≤ w.base*(p-1) :=
      bound.trans (Nat.mul_le_mul_left w.base denle)
    exact (not_le_of_gt costly) ((ceilRatio_le (by omega)).mpr bd)
  obtain ⟨m, cert, mem⟩ := mem_window_of_head H V (good p pt) (headSub hp)
    (show w.lb-1<p by omega) upper (info p hp).2
  let r := (p,(p+1).factorization 3,m)
  have mc : r ∈ w.cand := mem_adaptiveCandList_iff.mpr mem
  have parts : w.pre ++ w.rest = w.cand := List.take_append_drop _ _
  rw [← parts, List.mem_append] at mc
  have outsidePre : r ∉ w.pre := by
    intro hin
    have cut := (List.all_eq_true.mp preCut) r hin
    have after := hz p pt pl
    change decide (p<w.z) = true at cut
    exact (not_lt_of_ge after) (of_decide_eq_true cut)
  refine ⟨r,mc.resolve_left outsidePre,rfl,?_⟩
  rcases cert.charged_of_head H (info p hp).1 with j | mpos
  · exact Or.inl j
  · exact Or.inr (by change m ≠ 1; omega)

theorem charge_sum_bound (heads : Finset ℕ) {Q c : ℕ} (scalePos : 0<Q)
    (pr : ∀ p∈heads,1<p) (capNat : ∑ p ∈ heads, ceilRatio (2*Q) (p-1) ≤ c) :
    (∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1)) ≤ (c:ℚ)/Q := by
  calc
    _ ≤ ∑ p ∈ heads, (ceilRatio (2*Q) (p-1):ℚ)/Q :=
      Finset.sum_le_sum (fun p hp => rounded_le (n := 2) (pr p hp) scalePos)
    _ = ((∑ p ∈ heads, ceilRatio (2*Q) (p-1):ℕ):ℚ)/Q := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast capNat) (by exact_mod_cast scalePos.le)

theorem ordinary_charge_bound (heads : Finset ℕ) (cap : ℚ)
    (hhead : ∀ p ∈ heads, (0:ℚ)<(p:ℚ)-1)
    (charge : ∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1) ≤ cap) (cap1 : cap<1) :
    (∏ p ∈ heads, (((p:ℚ)+1)/(p-1))) ≤ 1/(1-cap) := by
  calc
    _ = ∏ p ∈ heads, (1+(2:ℚ)/((p:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      field_simp [(hhead p hp).ne'] <;> ring
    _ ≤ _ := product_charge heads _ (fun p hp => div_nonneg (by norm_num) (hhead p hp).le)
      (charge.trans_lt cap1)
    _ ≤ _ := one_div_le_one_div_of_le (sub_pos.mpr cap1) (sub_le_sub_left charge _)

theorem forest_product_closes {heads : Finset ℕ} {pref target tail : ℚ}
    {z Q c m a v : ℕ} (hQ : 0<Q) (gap : v<a) (room : (c+m)*a<(a-v)*Q)
    (hhead : ∀ p∈heads, (0:ℚ)<(p:ℚ)-1)
    (charge : (∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1)) ≤ (c:ℚ)/Q)
    (mround : (4:ℚ)/((mersenneLower z:ℚ)-1) ≤ (m:ℚ)/Q)
    (mBound : tail ≤ 1/(1-4/((mersenneLower z:ℚ)-1)))
    (hp : 0≤pref) (ht : 0<target) (htail : 0≤tail)
    (hrel : pref/target = (v:ℚ)/a) :
    pref*((∏ p ∈ heads, (((p:ℚ)+1)/(p-1)))*tail) < target := by
  have combined := integer_room (show 0<a by omega) hQ gap.le room
  have cap0 : (0:ℚ) ≤ (c:ℚ)/Q := by positivity
  have m0 : (0:ℚ) ≤ (m:ℚ)/Q := by positivity
  have rel0 : (0:ℚ) ≤ (v:ℚ)/a := by positivity
  have cap1 : (c:ℚ)/Q < 1 := by linarith only [combined,m0,rel0]
  have m1 : (m:ℚ)/Q < 1 := by linarith only [combined,cap0,rel0]
  have ordinary := ordinary_charge_bound heads _ hhead charge cap1
  have mt : tail ≤ 1/(1-(m:ℚ)/Q) :=
    mBound.trans (one_div_le_one_div_of_le (sub_pos.mpr m1) (sub_le_sub_left mround _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ordinary htail) hp).trans_lt
    (combined_charge hp ht cap0 m0 m1 mt (by rwa [hrel]))

theorem adaptive_ratio (n d : ℕ) :
    ((n:ℚ)/d)/((adaptiveLo:ℚ)/adaptiveDen) =
      ((adaptiveDen*n:ℕ):ℚ)/((adaptiveLo*d:ℕ):ℚ) := by
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem terminal_exclusion {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) (k : ℕ)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true)
    (V : Valid T s.roots s.budget s.num s.den s.level) (lev : 1 ≤ s.level)
    (pass : AdaptivePass s k (adaptiveData keep s k))
    (hz : ∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p) : False := by
  classical
  let w := adaptiveData keep s k
  let a := adaptiveLo*s.den
  let v := adaptiveDen*s.num
  let c := (s.roots.length+s.budget)*w.base+w.total
  have ready := pass
  obtain ⟨hd, gap, _, _, preCut, _, room⟩ := ready
  change 0 < s.den at hd
  change v < a at gap
  change w.pre.all _ = true at preCut
  change (c+w.mers)*a < (a-v)*w.scale at room
  have scalePos : 0 < w.scale := Nat.pow_pos (by decide : 0<2)
  have lb0 : s.level+1 ≤ w.lb := le_max_left _ _
  have lbH : w.lb ≤ w.horizon := le_max_left _ _
  obtain ⟨heads, M, headSub, mSub, info, mersP, card, prodBound⟩ := forest_split H V
  have beyond {p : ℕ} (hp : p ∈ T \ T.filter (fun q => q ≤ s.level)) :
      p ∈ T ∧ s.level < p := by
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem, lt_of_not_ge (fun le => out (Finset.mem_filter.mpr ⟨mem,le⟩))⟩
  have prices := head_prices_bound H s k good V lev pass hz heads headSub info
  have capNat : ∑ p ∈ heads, ceilRatio (2*w.scale) (p-1) ≤ c :=
    prices.trans (Nat.add_le_add_right (Nat.mul_le_mul_right w.base card) _)
  have charge := charge_sum_bound heads scalePos
    (fun p hp => (H.pr p (beyond (headSub hp)).1).1.one_lt) capNat
  have mround : (4:ℚ)/((mersenneLower w.z:ℚ)-1) ≤ (w.mers:ℚ)/w.scale :=
    rounded_le (n := 4) (d := mersenneLower w.z) ((by decide : 1<31).trans_le (mersenneLower_ge w.z)) scalePos
  have hhead (p : ℕ) (hp : p ∈ heads) : (0:ℚ)<(p:ℚ)-1 :=
    sub_pos.mpr (by exact_mod_cast (H.pr p (beyond (headSub hp)).1).1.one_lt)
  have mersBound := mersenne_product H M w.z (fun _ hp => (beyond (mSub hp)).1)
    (fun p hp => hz p (beyond (mSub hp)).1 (beyond (mSub hp)).2) mersP
  have tail0 : (0:ℚ) ≤ ∏ p ∈ M, (((p:ℚ)+1)/(p-1)) := by
    apply Finset.prod_nonneg
    intro p hp
    apply div_nonneg (by positivity)
    have := (H.pr p (beyond (mSub hp)).1).1.one_lt
    exact sub_nonneg.mpr (by exact_mod_cast this.le)
  have targetPos : (0:ℚ)<(adaptiveLo:ℚ)/adaptiveDen := by norm_num [adaptiveLo,adaptiveHi,adaptiveDen]
  have contrad := prodBound.trans_lt (forest_product_closes scalePos gap room hhead charge mround
    mersBound (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) targetPos tail0 (adaptive_ratio _ _))
  have target : (adaptiveLo:ℚ)/adaptiveDen = 187353/131072-1/(2:ℚ)^65 := by
    norm_num [adaptiveLo,adaptiveDen,adaptiveHi]
  rw [target] at contrad
  exact (not_lt_of_ge H.lo) contrad

/-- A realizable state retains a positive cutoff and all three arithmetic invariants. -/
def AdaptiveReal (T : Finset ℕ) (s : AdaptiveState) : Prop :=
  1 ≤ s.level ∧ Valid T s.roots s.budget s.num s.den s.level

/-- The terminal calculation excludes a state in which every remaining prime lies past z. -/
def AdaptiveTerminal : Prop :=
  ∀ {T : Finset ℕ}, Hyp T → ∀ s : AdaptiveState, ∀ k : ℕ, ∀ {keep : ℕ → Bool},
  (∀ p∈T, keep p=true) → Valid T s.roots s.budget s.num s.den s.level → 1 ≤ s.level →
  AdaptivePass s k (adaptiveData keep s k) →
  (∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p) → False

theorem adaptiveChild_valid {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) {t m : ℕ}
    (V : Valid T s.roots s.budget s.num s.den s.level) (ht : t ∈ T) (hl : s.level < t)
    (least : ∀ q ∈ T, s.level < q → t ≤ q) :
    AdaptiveReal T (adaptiveChild s (t,(t+1).factorization 3,m)) := by
  obtain ⟨opn,bud,prd⟩ := inc_valid H V ht hl least
  refine ⟨by change 1 ≤ t; omega, ?_, bud, prd⟩
  intro c hc hct free
  exact (adaptiveSort_perm id _).mem_iff.mpr (opn c hc hct free)

theorem adaptiveStep_realizes_child (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) {s : AdaptiveState} {k : ℕ}
    {kids : List AdaptiveState} (checked : adaptiveStep keep s k = some kids)
    (real : AdaptiveReal T s) : ∃ c ∈ kids, AdaptiveReal T c := by
  classical
  let w := adaptiveData keep s k
  obtain ⟨pass,generated⟩ := (adaptiveStep_some_iff keep s k kids).mp checked
  change AdaptivePass s k w at pass
  change w.pre.map (adaptiveChild s) = kids at generated
  obtain ⟨lev, V⟩ := real
  by_contra bad
  apply terminal H s k good V lev pass
  intro y hy hly
  by_contra! early
  let remaining := T.filter (s.level < ·)
  have hn : remaining.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy,hly⟩⟩
  let t := remaining.min' hn
  obtain ⟨ht,hl⟩ := Finset.mem_filter.mp (remaining.min'_mem hn)
  change t ∈ T at ht
  change s.level < t at hl
  have least (q : ℕ) (hq : q∈T) (hLq : s.level<q) : t≤q :=
    remaining.min'_le q (Finset.mem_filter.mpr ⟨hq,hLq⟩)
  have htz : t < w.z := lt_of_le_of_lt (least y hy hly) early
  have ⟨positive,gap,_,zbound,_,rest,_⟩ := pass
  have lo := lower_for_each H s V positive gap ht hl
  change w.lb ≤ t at lo
  have loPos : 0<w.lb := by
    change 0 < max (s.level+1) _
    exact lt_of_lt_of_le (by omega : 0 < s.level+1) (le_max_left _ _)
  obtain ⟨m, _, hr⟩ := mem_window_of_least H V (good t ht) ht hl (by omega : w.lb-1<t)
    (by omega : t≤w.horizon) least
  let recd := (t,(t+1).factorization 3,m)
  have allMem : recd ∈ w.cand := mem_adaptiveCandList_iff.mpr hr
  have inParts : recd ∈ w.pre ++ w.rest := by
    change recd ∈ w.cand.take k ++ w.cand.drop k
    simpa using allMem
  have inPre : recd ∈ w.pre := (List.mem_append.mp inParts).resolve_right (fun h => by
    have r := List.all_eq_true.mp rest recd h
    exact (Nat.not_le.mpr htz) (of_decide_eq_true r))
  exact bad ⟨adaptiveChild s recd, generated ▸ List.mem_map.mpr ⟨recd,inPre,rfl⟩,
    adaptiveChild_valid H s V ht hl least⟩

/-- Consume exactly steps preorder arities in base 32. The pending DFS stack is retained. -/
def replayChunk (keep : ℕ → Bool) : ℕ → ℕ → List AdaptiveState → Option (List AdaptiveState)
  | 0, tags, todo => if tags = 0 then some todo else none
  | _+1, _, [] => none
  | steps+1, tags, s::ss =>
    match adaptiveStep keep s (tags % 32) with
    | none => none
    | some children => replayChunk keep steps (tags / 32) (children++ss)

/-- A checked partial preorder traversal transports any realizable initial node to
some realizable entry on its residual stack. -/
theorem replayChunk_sound (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) {steps tags : ℕ} {todo residual : List AdaptiveState}
    (checked : replayChunk keep steps tags todo = some residual)
    (alive : ∃ s ∈ todo, AdaptiveReal T s) : ∃ v ∈ residual, AdaptiveReal T v := by
  induction steps generalizing tags todo with
  | zero =>
    simp only [replayChunk] at checked
    split at checked
    · exact Option.some.inj checked ▸ alive
    · contradiction
  | succ n ih =>
    cases todo with
    | nil => simp [replayChunk] at checked
    | cons s ss =>
      simp only [replayChunk] at checked
      split at checked
      · contradiction
      next kids hs =>
        apply ih checked
        obtain ⟨v, hv, vr⟩ := alive
        rcases List.mem_cons.mp hv with eq | hss
        · subst v
          obtain ⟨c,hc,cr⟩ := adaptiveStep_realizes_child terminal H good hs vr
          exact ⟨c,List.mem_append_left _ hc,cr⟩
        · exact ⟨v,List.mem_append_right _ hss,vr⟩

private theorem original_window80 {a : ℕ} (large : 82≤a) (R : Finset ℕ)
    (positive : ∀q∈R,0<q)
    (balance : (2^a+1)*2^18*(∏q∈R,(q+1))=2^(a+1)*(3^6*257)*(∏q∈R,q)) :
    187353/131072-1/(2:ℚ)^80≤∏q∈R,(((q:ℚ)+1)/q) ∧
    (∏q∈R,(((q:ℚ)+1)/q))≤187353/131072 := by
  let X : ℚ:=(2:ℚ)^a
  let A : ℚ:=∏q∈R,(((q:ℚ)+1)/q)
  have denom : 0<(∏q∈R,(q:ℚ)) := prod_pos fun q hq=>by exact_mod_cast positive q hq
  have eq : ((2:ℚ)^a+1)*2^18*(∏q∈R,((q:ℚ)+1))=(2:ℚ)^(a+1)*(3^6*257)*(∏q∈R,(q:ℚ)) := by
    have h:=congrArg (fun x : ℕ=>(x:ℚ)) balance
    push_cast at h
    norm_num at h ⊢
    exact h
  have formula : A*(X+1)=187353/131072*X := by
    dsimp only [A,X]
    rw [prod_div_distrib]
    field_simp
    rw [pow_succ (2:ℚ) a] at eq
    norm_num at eq
    nlinarith only [eq]
  have xlarge : (2:ℚ)^82≤X := pow_le_pow_right₀ (by norm_num) large
  have xpos : 0<X+1 := by dsimp [X]; positivity
  have fraction : A=(187353/131072*X)/(X+1) := (eq_div_iff xpos.ne').mpr formula
  rw [show (∏q∈R,(((q:ℚ)+1)/q))=A from rfl,fraction]
  constructor
  · apply (le_div_iff₀ xpos).mpr
    norm_num at xlarge ⊢
    linarith
  · apply (div_le_iff₀ xpos).mpr
    linarith

/-- The simple prime 5 supplies one of the six allowed powers of 3. -/
theorem sixRoot_real {T : Finset ℕ} (H : Hyp T) (h5 : 5 ∈ T)
    (hbud : (∑ q ∈ T,(q+1).factorization 3) ≤ 6) :
    AdaptiveReal T ⟨[5],5,6,5,5⟩ := by
  have hpr := H.pr
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro c hc hc5 _
    obtain ⟨hp, h2, h3⟩ := hpr c hc
    have : c = 5 := by
      interval_cases c <;> first | rfl | omega | (norm_num at hp)
    simp [this]
  · change (∑ q ∈ T.filter (fun q => 5 < q), (q+1).factorization 3) ≤ 5
    have h6 : 1 ≤ (5+1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by norm_num) (by norm_num)
    have hs := Finset.sum_filter_add_sum_filter_not T (fun q => 5 < q) (fun q => (q+1).factorization 3)
    have hle : (5+1).factorization 3 ≤ ∑ q ∈ T.filter (fun q => ¬ 5 < q), (q+1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨h5, by norm_num⟩)
    omega
  · have e : T.filter (fun q => q ≤ 5) = {5} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hq5⟩
        obtain ⟨hp, h2, h3⟩ := hpr q hq
        interval_cases q <;> first | rfl | omega | (norm_num at hp)
      · rintro rfl
        exact ⟨h5, le_rfl⟩
    rw [e, Finset.prod_singleton]
    norm_num

/-- After five, include the least remaining prime and its exact ternary charge. -/
def siblingStart (q : ℕ) : AdaptiveState :=
  adaptiveChild ⟨[5],5,6,5,5⟩ (q,(q+1).factorization 3,1)

theorem eliminate_least {a C q : ℕ} {R : Finset ℕ} (ha : 82≤a) (hq : 5<q)
    (data : (∀ p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5∈R ∧ C*257=2^a+1 ∧
      C*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p) ∧ (∑p∈R,(p+1).factorization 3)≤6)
    (hqr : q ∈ R.erase 5) (least : ∀ r∈R.erase 5,q≤r)
    (forest : ∀ T : Finset ℕ, Hyp T → AdaptiveReal T (siblingStart q) → False) : False := by
  obtain ⟨_, closed, unique, _, _, simple, _⟩ := E11EightMod48.ElevenEight.forest_rules data
  have full : (2^a+1)*2^18*(∏r∈R,(r+1))=2^(a+1)*(3^6*257)*(∏r∈R,r) := by
    calc _ = 257*(C*2^18*(∏r∈R,(r+1))) := by rw [←data.2.2.2.1]; ring
         _ = _ := by rw [data.2.2.2.2.1]; ring
  obtain ⟨lo,hi⟩ := original_window80 ha R (fun r hr=>(data.1 r hr).1.pos) full
  have low : 187353/131072-1/(2:ℚ)^65 ≤ 187353/131072-1/(2:ℚ)^80 := by norm_num
  have H : Hyp R := ⟨data.1,data.2.1,closed,unique,simple,low.trans lo,hi⟩
  obtain ⟨_, root⟩ := sixRoot_real H data.2.2.1 data.2.2.2.2.2
  apply forest R H
  apply adaptiveChild_valid H _ root (Finset.mem_erase.mp hqr).2 hq
  intro r hr hl
  apply least r (Finset.mem_erase.mpr ⟨by change 5 < r at hl; omega,hr⟩)
def factorOffset (i : ℕ) : ℕ :=
  let row := i / 32
  let word : ℕ := (if row < 10 then (if row < 5 then (if row < 2 then (if row < 1 then 0x661c69f001d59208000270038009002c5080000080040451a0a00080 else 0x80c0006220a002a002830000181143c303060120514042800208200) else (if row < 3 then 0x26087050800001002c080062400b020411b42004020014080000000e else (if row < 4 then 0x860018ea40400484060da31262800e000190c02007250004300 else 0xc040880200281023800e0a0003c0c14283042c380003c0020204006))) else (if row < 7 then (if row < 6 then 0x81810e0040604500030a2c004000409a042c012042c021000c103 else 0xa4c202080090202580000428481005898202002b30008083028cc84) else (if row < 8 then 0x48409020444e0000086060c10a00000800004802040032b7000409 else (if row < 9 then 0x6481820608080081150000240060004f910009080022c0023810100 else 0x200102001c3801230103080000806384002d3882ca818f000e08f13)))) else (if row < 15 then (if row < 12 then (if row < 11 then 0xe0018500062010a24909341828216000a400140043600403040c009 else 0x2000070409402041c0010614385000c784002928018007012204881) else (if row < 13 then 0x2c100080089a160048003140030000402160c48106a02340000000 else (if row < 14 then 0x3069e0a3528600280800208088041480302000000814c022058005 else 0xf200380061c7820204b012c1c1000800aa236209a206140021c00080))) else (if row < 18 then (if row < 16 then 0x185860248b14001848f0004001006c100060800218f00080000289 else (if row < 17 then 0x1070a1c08c00180026c1c08a0c00a0108000890824c88026c300 else 0x40c18706115000c200003e000004e280070200483041c100000010f)) else (if row < 19 then 0x2040061e3c702000c400288c10f0000201003800706008841e00300 else (if row < 20 then 0x32440060000680260830402fc080601843d0804a8600002030024304 else 0x240008024440011ca0f850c00080007c981)))))
  (word >>> ((i % 32) * 7)) % 128

def factorValue (i : ℕ) : ℕ :=
  let row := i / 32
  let word : ℕ := (if row < 39 then (if row < 19 then (if row < 9 then (if row < 4 then (if row < 2 then (if row < 1 then 0xd0003000002dd0003000300070003000d0005000300050003000300030003000b004f000500030005000300000003000300030007000000e5000b00030003 else 0x1d000300110000000504c10003000000030003000500030003085900030011000300050003000000030003000300030005000300000005000500030003003b) else (if row < 3 then 0x7000300030003000500000000000000000003000500110011000b00030003000300030003000000070005000500000003002b000500070003000000000007 else 0x3000300050003000300030007000700030005000500050003000500070003001d000d0003000000030003000500030003000300470000000000000000000d)) else (if row < 6 then (if row < 5 then 0x300030003000d00030003000300030003000b000b000000030003004f0003000300110025000300ad00000003000502870000000500350005002500030003 else 0x3000300070003000b00000003000500030137000300000003000000030017000300070003000003ad00030000000300000000000300030007000300030003) else (if row < 7 then 0x500000003000300030000000300050000000300030000000300030000000d0000000300030003000300030067000300030003002500000005000b00050011 else (if row < 8 then 0x30003000b00050003000000000005000d0003000000030003003b0003000300000000000000170005000500030005000d0003000000070003000300050000 else 0x3df000500000cf7000500050003000d0003000300050003000300030007000301bb0003000000030000000000030003000b00050097000500050003)))) else (if row < 14 then (if row < 11 then (if row < 10 then 0x5000b00050003000303df0003000b00030000000300000003000500030003000b0003000300030049000300030007001f0000000500000000000700000000 else 0x3000300000000000700000000000000030000000500030007000000000003000300000000000300000005000000000005000300110003000700030005000b) else (if row < 12 then 0x3000b000300050003000300030003000300070007000500030003000700030007000300031ea100050003001f007f001d0005001100070003000000000000 else (if row < 13 then 0x7000000030000000500030000000300030003000b0003001100000003000d00030003000700050003036d002f002900030003001d000000c1000500df0007 else 0x3000b0005001100590003000300050fa30005000000030000000000070000000000050007000300000005000500030007000000030000002500110029))) else (if row < 16 then (if row < 15 then 0x300030003000300050003001d000300030003000300030003000300030017000300000000000b000000030000000300000000000500050005000700030003 else 0x70003000d00030003000300030003001d002b000d0000003b000300030017000300050003000300070011001d000b000300030003000300030005004f0007) else (if row < 17 then 0x3004f0000001f000500030005000300170c25000d000d002b00170003000300000005000000030000000300000000000700070003000300000000000b0000 else (if row < 18 then 0x300030003000500030003000300030003000000050003010f00030003000000050000006b00030000000500130003000300030003000300070007001d0007 else 0x300250003000300030003000300490000000000030029002b00000005000300350003000300030003000300050003002f000b00070005000500050011))))) else (if row < 29 then (if row < 24 then (if row < 21 then (if row < 20 then 0xb000000130000000500050025000d000300000000000300030005000000030007000000050000000300070003000500030003001100030003000000070000 else 0x5000500000005000300050003000d000000000000000300000000000000170007000000000000000000030005000500030000000500030003) else (if row < 22 then 0x3c70dc90003000b0003000700050003000300000003000000b5000300030003000300050003000d0003009700050a57001f00e9000300030003000300000003 else (if row < 23 then 0x300000003000300050005000301e70003000300030003002b0007000d000d000300030003000500050003000300030003000b000300030005000300050007 else 0xd0011001f000300070003000500000000000000030003000700030003000300000095000300030000000300610017000300030005000300000003000d0011))) else (if row < 26 then (if row < 25 then 0x2b000000000003000000030003000300000003016f00030035000300070003000300030005001f000300030003000d00050003000500950005000300030005 else 0x30005006d0000000500030000000000030003000300130005024b000000000007001100030003000000000000000000130005000000000000000300070003) else (if row < 27 then 0x30000000000000089000300000000000300000017003d00050007000300030007001f0007001d0029000300050000015d00030003cfcd000500250047002f else (if row < 28 then 0x3000000030003000300050003000300030003000300030007000d000300030000000300030003008b0003000300030000000000000003000300000005 else 0x50007000500e500030007000300000003000300110003001300000003000b000300050005016700070005002f00030007000d000300030000003500000025)))) else (if row < 34 then (if row < 31 then (if row < 30 then 0x500e5000000031db700e30007001d00050003000500070003000300170005000300030005000300030005000d00050003000300030000000b000300030005 else 0xd0003000300000000000d000300070000000300000000000000030007001d0000000300070007000000000003000000050029000500590000000300050003) else (if row < 32 then 0x4e10000000000030000000000030005000000000003000300050003000501b700000003000000000003000d0000000300000000006b00000000000000000000 else (if row < 33 then 0x30005000000000000000000050003125f00000017008b00070005000500030011000300070003001f00000003000500110000000000000003000300030003 else 0x30005000300050003000500030003000000030003000300030000001d00030005003b0003003b000b00000000000300050003000300070003000300030000))) else (if row < 36 then (if row < 35 then 0x13000500a3000700030000000300030000000300030003000000070000000300030003000d00030000010d00030003001f0003000000030003000300000003 else 0x5000b0003000000a70013000000050007000700030003000b0000000300030003000300030003000300050005) else (if row < 37 then 0x3000300030003000300030017000300110000000b000000030003000b000b0003000300050003003500130005000300030007000300030003000500050003 else (if row < 38 then 0x50003000b000d0003035500590003000500030003000b0005000d00130007000500030000000000030000000000070003000700000000000700050003000b else 0x110003002900030005000300030005000000070003009d000500000000000000170003000500050119000d0005000b026b00030003000b00030000)))))) else (if row < 58 then (if row < 48 then (if row < 43 then (if row < 41 then (if row < 40 then 0xd00030000000000000000000300000005000000050003000300030003000300000000000500030005000300000003000d00113215002b0003044f00030000 else 0x30000000000030007016f000b0003000000030005000300030000007100000005000000030003003b0005000300050003000000030003000300050000001f) else (if row < 42 then 0x300000000000b00030003005900030007001f0003002b000500070003002f000300070007000000030005001f000000e300030003000000030000000d else 0x300030005001d0013000300000007000b0003000500000005062f000302e7000500050007000700130005000b00ef00030003000b00000000000000000000)) else (if row < 45 then (if row < 44 then 0x3000500030089000300030007005300030005000500050003000d000b003d00030005001300070003001100030003000300050025000300000003 else 0x30000000000000000002f0509000d000300030005000500030003000300000011000500070007000d001300070005000300030003000000030000001f003d) else (if row < 46 then 0x50003000500070003094d0d8b000500030003000300000000001300030005000300050003000303ad00000003002f00050003000300070000000300030000 else (if row < 47 then 0x30011000300000000000300050049000300000003000322ed00000000001d00470003000300030fe90003001d00030003000702f900070007000300110005 else 0x5000700030000000000050003000500050013003b000300030000000300000000000500000000000300000000000000000000000000030000001300000003)))) else (if row < 53 then (if row < 50 then (if row < 49 then 0x3000d000000030005000500030000000300030003000000000003000500000003000000030335000000030003000300000007000000030005000500030049 else 0x3000300030003000b00030003bbf9000500030003009d0005000700030003000b00030003000300000003001d000b00030003000300030003001d00000005) else (if row < 51 then 0x3000300030003000700030003000b000300030005085f000300050003000700050007000300050003002f00070003000700030007000b0003001100050003 else (if row < 52 then 0x30000000300000005000b00030005000000050003000000170003000500030003000300030005001f00030000000300000003000300030000000700030003 else 0x300030005000700030003000000670007000b00050003000500000003000700030011000700030003000300050003000300070003003d000700bf00030000))) else (if row < 55 then (if row < 54 then 0xd0003000300030003000300050005001d00030003000300050003000300430007000324190005000d0007539f00030007001300170007 else 0x1f002b0003000300050003000300000000001132b3002f00070003002900000003000700000000000000000000000b00030003000500000003000000000000) else (if row < 56 then 0x3000500030000253d00030065000300110003000000030003001100030003000000000013000500070003005900000000000300030000008b000000000005 else (if row < 57 then 0x5002b00000003000d000000030125000300030000000000030000000500000000000000050003042700030003000300110003000500050000000000050003 else 0x5193300030003000d000300050003000700030003000300050013000301d3000500130005008b0003000000c100000000001f00030007000700030003000b))))) else (if row < 68 then (if row < 63 then (if row < 60 then (if row < 59 then 0x3000000050003000700030003000700000000000500030003002f00030000001d000300030003000d0005000b000300030005000300030003000300030003 else 0x4630003000300030003000300030003000000030017000d00030007000300000003000000bf0003002b000500030003000700000003005302f9000300030003) else (if row < 61 then 0x50003001f00030000000500000000000300c7000005a7000700030000000000030000000000030000000000130000000500000000000000000047 else (if row < 62 then 0x30005000500000003000b000300030005000300050003000300030003000000030003000000000043000000030000000d0000000300030000000000000000 else 0x500000007000500e5000500070000000300000003000300000000002500000000002900000003000700030003000000000003000000030000000000000007))) else (if row < 65 then (if row < 64 then 0x3000d00030003000500030011000000030003000305fb00030003000500030005000500050003000300030005000300050003000302a50003000700000003 else 0x300070003023300030000001d0005000300030005000500000003000500110011000300170003015d0007000000ef00030005000500000067000300030003) else (if row < 66 then 0x50000000500070000000301330007000000000000000500000000008900030003000300070007000500050003000300030003000500000003000700030005 else (if row < 67 then 0x50003000300000003000300000000008300050000000300e9000000030003001d000b00530000000000030003000300050017000000000007000000000000 else 0x300130003003b000300000007000300130003000500030035005900d3000d001100030003000300130003011500000003000500000029049d0003000300ef)))) else (if row < 73 then (if row < 70 then (if row < 69 then 0x3000000050003001f0000000000000029000000050003000300070000000000030005000b00000005000300030005000000050003000300130003 else 0x30005000002a50000000300000000000000000000011b0000000300030089006700070000002b000300050011000000070007000300030005000b00000000) else (if row < 71 then 0x30005000300030003000500030013001f0003000500030017000300050005000d0007000500070003000300030003000303c700000000000300050029000b else (if row < 72 then 0xb000d000000050007000300030005001d0003000300030003000300030003002b0005000300030003000300050003000700030011004f000300030003 else 0x2900000007000700057d8d0003000300000003001d00000007002b008900070003000300070003000300110003000700050003001700030017000300030000))) else (if row < 75 then (if row < 74 then 0x30005000300110011000300030003000000a70003000300030119000300050003000300050000000500000003000000710003000300000003000300030000 else 0x7001300050003000700030003000300030003000500070005000300e900030061000300030003000000030003000000030003000300070003003500070003) else (if row < 76 then 0x350003002b0003000300050003000500030003001d028100030007001300030d4f0005000300030000000000050003000d0003000d00030000001d00030003 else (if row < 77 then 0x5000700030003000500030013000300030003002b00110003000d000000030005000300030007000300050003000300030003000b00050067000300030005 else 0x500050005)))))))
  (word >>> ((i % 32) * 16)) % 65536

def factorHint (c : ℕ) : ℕ := factorValue ((c + factorOffset (c % 661)) % 2467)

def passHint (c : ℕ) : Bool :=
  let d := factorHint c
  decide (c = 2 ∨ c % 2 = 1) && !(decide (1 < d) && decide (d < c) && decide (c % d = 0))

theorem passHint_prime {c : ℕ} (hc : c.Prime) : passHint c = true := by
  simp only [passHint, hc.eq_two_or_odd, decide_true, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not]
  intro hp hmod
  obtain ⟨h1, hlt⟩ := Bool.and_eq_true_iff.mp hp
  simp only [decide_eq_true_eq] at h1 hlt
  rcases (Nat.dvd_prime hc).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

def ban : List ℕ := [3,7,11,17,43,67,83,257,331,661]
def keepPrime (c : ℕ) : Bool := ban.all (fun x => decide (x ≠ c)) && passHint c

theorem keepPrime_mem {T : Finset ℕ} (H : Hyp T) {p : ℕ} (hp : p∈T) : keepPrime p = true := by
  have notBanned := Finset.disjoint_left.mp H.dis hp
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_, passHint_prime (H.pr p hp).1⟩
  intro d h
  apply decide_eq_true
  rintro rfl
  apply notBanned
  simpa [ban] using h

private def stack0 : List AdaptiveState := [⟨[5,23],4,144,115,23⟩]
private def stack1 : List AdaptiveState := [⟨[751,1951,59263,71881,94207],0,294335055138774395865208546111248138240,205917304437031225338581527627844252135,94207⟩,⟨[23,751,1951,59263,71881,131071],0,409509641932207855116811890241736540160,286494496267433627398741276207810183655,131071⟩,⟨[23,751,59263,71881,249727],0,780227843173571802082910154161746083840,545852332471541359029880466949575525735,249727⟩,⟨[127,283,751,1951,59263,94207],0,4094697631378848611129469771448320,2864697269612710248029124909612335,94207⟩,⟨[23,127,283,751,1951,59263,131071],0,5696970617570571980701870986362880,3985677665411355259369531255934255,131071⟩,⟨[23,283,1951,59263,190753],0,8291015115234809017996251664220160,5800520112841225364806221022676465,190753⟩,⟨[23,463,751,1951,71881],0,52718524275305957968859627520,36882982963361693618969093735,71881⟩,⟨[127,283,463,751,1951,94207],0,69092495129907677698593914880,48338715043327375394919678545,94207⟩,⟨[23,127,283,463,751,1951,131071],0,96128688876393290711087185920,67254065190951441192135586385,131071⟩,⟨[127,283,751,1951,170383],0,124960254863856463962691338240,87425512809316167608697863105,170383⟩,⟨[23,61,127,283,463,6007],0,2257320383608813718077440,1579837034037168039436295,6007⟩,⟨[23,61,127,283,463,751,8191],0,3077890909208289277378560,2154227592108946797240335,8191⟩,⟨[47,61,127,283,463,1471],0,735450163229208084480,515142515061472708385,1471⟩,⟨[23,47,127,283,463,1951],0,975270868630036807680,683237965251484197185,1951⟩,⟨[61,127,283,463,2161],0,1080192427242899374080,756779724709614223535,2161⟩,⟨[23,29,47,127,283,487],0,525469218011873280,368351710954533815,487⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack2 : List AdaptiveState := [⟨[283,59263,94207,131071,190753,249727],0,25566581128832318029210660225316064113373720084480,17886370554910482571445217672737562324250130088335,249727⟩,⟨[283,1951,59263,94207,131071,190753,524287],0,53675405588773539030059899683697897800296646574080,37551372335079315316066339795002375947711412677135,524287⟩,⟨[1951,59263,94207,131071,190753,579583],0,59336483521964498224636529728462910458921683517440,41511876190106324987710314040605359390758160499215,579583⟩,⟨[127,283,751,59263,94207,131071,249727],0,134029069528462407232407499844386299177861120,93767178261471549970093354614279001243755695,249727⟩,⟨[127,283,751,1951,59263,94207,131071,524287],0,281385478620493090734977508643058063266283520,196858619969695445503170800957271319180885295,524287⟩,⟨[283,1951,59263,94207,190753],0,781079951976040887967390876782852833280,546449598270433317942299663883281738255,190753⟩,⟨[127,283,751,59263,94207,249727],0,1022560650088977105960140227084246056960,715392255048573292109569276302759582545,249727⟩,⟨[23,127,283,751,1951,59263,131071],0,5696970617570571980701870986362880,3985677665411355259369531255934255,131071⟩,⟨[23,283,1951,59263,190753],0,8291015115234809017996251664220160,5800520112841225364806221022676465,190753⟩,⟨[23,463,751,1951,71881],0,52718524275305957968859627520,36882982963361693618969093735,71881⟩,⟨[127,283,463,751,1951,94207],0,69092495129907677698593914880,48338715043327375394919678545,94207⟩,⟨[23,127,283,463,751,1951,131071],0,96128688876393290711087185920,67254065190951441192135586385,131071⟩,⟨[127,283,751,1951,170383],0,124960254863856463962691338240,87425512809316167608697863105,170383⟩,⟨[23,61,127,283,463,6007],0,2257320383608813718077440,1579837034037168039436295,6007⟩,⟨[23,61,127,283,463,751,8191],0,3077890909208289277378560,2154227592108946797240335,8191⟩,⟨[47,61,127,283,463,1471],0,735450163229208084480,515142515061472708385,1471⟩,⟨[23,47,127,283,463,1951],0,975270868630036807680,683237965251484197185,1951⟩,⟨[61,127,283,463,2161],0,1080192427242899374080,756779724709614223535,2161⟩,⟨[23,29,47,127,283,487],0,525469218011873280,368351710954533815,487⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack3 : List AdaptiveState := [⟨[283,1951,59263,94207,190753],0,781079951976040887967390876782852833280,546449598270433317942299663883281738255,190753⟩,⟨[127,283,751,59263,94207,249727],0,1022560650088977105960140227084246056960,715392255048573292109569276302759582545,249727⟩,⟨[23,127,283,751,1951,59263,131071],0,5696970617570571980701870986362880,3985677665411355259369531255934255,131071⟩,⟨[23,283,1951,59263,190753],0,8291015115234809017996251664220160,5800520112841225364806221022676465,190753⟩,⟨[23,463,751,1951,71881],0,52718524275305957968859627520,36882982963361693618969093735,71881⟩,⟨[127,283,463,751,1951,94207],0,69092495129907677698593914880,48338715043327375394919678545,94207⟩,⟨[23,127,283,463,751,1951,131071],0,96128688876393290711087185920,67254065190951441192135586385,131071⟩,⟨[127,283,751,1951,170383],0,124960254863856463962691338240,87425512809316167608697863105,170383⟩,⟨[23,61,127,283,463,6007],0,2257320383608813718077440,1579837034037168039436295,6007⟩,⟨[23,61,127,283,463,751,8191],0,3077890909208289277378560,2154227592108946797240335,8191⟩,⟨[47,61,127,283,463,1471],0,735450163229208084480,515142515061472708385,1471⟩,⟨[23,47,127,283,463,1951],0,975270868630036807680,683237965251484197185,1951⟩,⟨[61,127,283,463,2161],0,1080192427242899374080,756779724709614223535,2161⟩,⟨[23,29,47,127,283,487],0,525469218011873280,368351710954533815,487⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack4 : List AdaptiveState := [⟨[23,463,751,1951,71881,131071],0,6909922413812902522894369098301440,4834289459990780544331898084940185,131071⟩,⟨[751,1951,71881,170383],0,8982393040123730342566178775367680,6284233286246455443880811097850505,170383⟩,⟨[127,283,463,751,1951,94207],0,69092495129907677698593914880,48338715043327375394919678545,94207⟩,⟨[23,127,283,463,751,1951,131071],0,96128688876393290711087185920,67254065190951441192135586385,131071⟩,⟨[127,283,751,1951,170383],0,124960254863856463962691338240,87425512809316167608697863105,170383⟩,⟨[23,61,127,283,463,6007],0,2257320383608813718077440,1579837034037168039436295,6007⟩,⟨[23,61,127,283,463,751,8191],0,3077890909208289277378560,2154227592108946797240335,8191⟩,⟨[47,61,127,283,463,1471],0,735450163229208084480,515142515061472708385,1471⟩,⟨[23,47,127,283,463,1951],0,975270868630036807680,683237965251484197185,1951⟩,⟨[61,127,283,463,2161],0,1080192427242899374080,756779724709614223535,2161⟩,⟨[23,29,47,127,283,487],0,525469218011873280,368351710954533815,487⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack5 : List AdaptiveState := [⟨[127,283,463,6007,8191,22447],0,415107710740485327613152240599040,290474172187737659247226375068215,22447⟩,⟨[23,283,463,6007,15493],0,34974922023634959747891855360,24476415168337844434986518435,15493⟩,⟨[23,61,127,283,463,751,8191],0,3077890909208289277378560,2154227592108946797240335,8191⟩,⟨[47,61,127,283,463,1471],0,735450163229208084480,515142515061472708385,1471⟩,⟨[23,47,127,283,463,1951],0,975270868630036807680,683237965251484197185,1951⟩,⟨[61,127,283,463,2161],0,1080192427242899374080,756779724709614223535,2161⟩,⟨[23,29,47,127,283,487],0,525469218011873280,368351710954533815,487⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack6 : List AdaptiveState := [⟨[29,127,283,487,2161],0,1136064449341670031360,796008047372747574215,2161⟩,⟨[23,29,61,127,283,751],0,809739450706821120,568033131266642495,751⟩,⟨[29,47,61,127,283,1471],0,1585021903511224320,1112618823026938895,1471⟩,⟨[29,47,61,71,127,367],0,1395265760133120,980874307401005,367⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack7 : List AdaptiveState := [⟨[71,127,733,751,3615103],0,1291842634789727388008668200960,903772114363777840926046680935,3615103⟩,⟨[71,127,463,733,5863807],0,2095407815825238160679286865920,1465945852887489249979057031015,5863807⟩,⟨[61,71,127,463,733,6152191],0,2198460659226479381696300974080,1538041562865513032116832094695,6152191⟩,⟨[71,733,751,7173721],0,2563500228410865285579700961280,1793423035533381686990893626545,7173721⟩,⟨[71,127,463,733,751,7995391],0,2857120643681816080606644142080,1998839709196424023143889758695,7995391⟩,⟨[127,733,751,8021011],0,2866275845939707642144232570880,2005244683430906412244428613595,8021011⟩,⟨[61,463,733,751,9233407],0,3299520599907650563374757969920,2308342464148685905450396823015,9233407⟩,⟨[71,463,733,11635993],0,4158074884528206975097959874560,2908986547916371514330461039985,11635993⟩,⟨[47,71,127,463,733,1951],0,927578749533086275338240,649464764205890513671145,1951⟩,⟨[61,71,127,367,463,751],0,486847291151729295360,341062748049325651565,751⟩,⟨[29,47,71,127,367,487],0,680889690944962560,477685787704289435,487⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack8 : List AdaptiveState := [⟨[33661951,196870111,384303103,2147483647,4061658373],0,6243877832590650904120302155425155791861791006777324667548971545676321425676014809251840,4368211644869816849683709357475124261207101845919411230575811730405952176121582704534185,4061658373⟩,⟨[71,127,6152191,15990781,43440511],0,12210208998841256971694536158402896068211330242314240,8542252005794607269590543491399881252962848542222795,43440511⟩,⟨[71,127,463,733,15990781,49217527],0,13834005991603449161915288678531389605128987801026560,9678259050313663201279304776885518758388749803697315,49217527⟩,⟨[71,127,6152191,15990781,173762047],0,48840835995365027886778144633611584272845320969256960,34169008613106020339519801894323256512147137901936715,173762047⟩,⟨[71,463,6152191,15990781,190650367],0,53587785498154285456767381153077073025065708536463360,37489970592455231536486876417380281383747693758487115,190650367⟩,⟨[127,733,6152191,7995391,33661951],0,591694804847293427956407897946729539667230720,413949213833085373266278233320813865836203495,33661951⟩,⟨[71,127,6152191,7995391,43440511],0,763577978790609300514167234498156254535352320,534198548888550676142118605176312604929230695,43440511⟩,⟨[127,733,6152191,8021011],0,17633879329183501838338610468707368960,12336648294201471551252463516701636645,8021011⟩,⟨[61,463,733,6152191,9233407],0,20299284238587048534789678984478064640,14201363732853368089338782280981475865,9233407⟩,⟨[71,127,463,733,6152191,31981567],0,70310219068376477746318204951005757440,49188979291568117026017617464238487065,31981567⟩,⟨[71,733,751,7173721],0,2563500228410865285579700961280,1793423035533381686990893626545,7173721⟩,⟨[71,127,463,733,751,7995391],0,2857120643681816080606644142080,1998839709196424023143889758695,7995391⟩,⟨[127,733,751,8021011],0,2866275845939707642144232570880,2005244683430906412244428613595,8021011⟩,⟨[61,463,733,751,9233407],0,3299520599907650563374757969920,2308342464148685905450396823015,9233407⟩,⟨[71,463,733,11635993],0,4158074884528206975097959874560,2908986547916371514330461039985,11635993⟩,⟨[47,71,127,463,733,1951],0,927578749533086275338240,649464764205890513671145,1951⟩,⟨[61,71,127,367,463,751],0,486847291151729295360,341062748049325651565,751⟩,⟨[29,47,71,127,367,487],0,680889690944962560,477685787704289435,487⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack9 : List AdaptiveState := [⟨[127,15990781,98435053,385534543],0,525002099719961257979919185879883672287994916747406120614661518786560,367291026282200427592473098821883175979722444535145404067305638733385,385534543⟩,⟨[127,733,15990781,98435053,538591231],0,733427217071269206236612887231924802759763703614384539576280211783680,513105063015283903330437637669376643869517918762763589618486016747545,538591231⟩,⟨[71,127,15990781,49217527,173762047],0,2403825213145286130238284163292827890073124224473391567994880,1681714103978778109922865016768506024114527587661293622803805,173762047⟩,⟨[71,463,15990781,49217527,190650367],0,2637458333213402492788441371388243127769216211733224441774080,1845163639863371354438294325218077268272199478746071061664605,190650367⟩,⟨[71,127,463,15990781,49217527,384303103],0,5316451443327803450030244024215671186684404332312641394442240,3719384984673373891548550395439827534613503829851519027268445,384303103⟩,⟨[71,127,6152191,15990781,173762047],0,48840835995365027886778144633611584272845320969256960,34169008613106020339519801894323256512147137901936715,173762047⟩,⟨[71,463,6152191,15990781,190650367],0,53587785498154285456767381153077073025065708536463360,37489970592455231536486876417380281383747693758487115,190650367⟩,⟨[127,733,6152191,7995391,33661951],0,591694804847293427956407897946729539667230720,413949213833085373266278233320813865836203495,33661951⟩,⟨[71,127,6152191,7995391,43440511],0,763577978790609300514167234498156254535352320,534198548888550676142118605176312604929230695,43440511⟩,⟨[127,733,6152191,8021011],0,17633879329183501838338610468707368960,12336648294201471551252463516701636645,8021011⟩,⟨[61,463,733,6152191,9233407],0,20299284238587048534789678984478064640,14201363732853368089338782280981475865,9233407⟩,⟨[71,127,463,733,6152191,31981567],0,70310219068376477746318204951005757440,49188979291568117026017617464238487065,31981567⟩,⟨[71,733,751,7173721],0,2563500228410865285579700961280,1793423035533381686990893626545,7173721⟩,⟨[71,127,463,733,751,7995391],0,2857120643681816080606644142080,1998839709196424023143889758695,7995391⟩,⟨[127,733,751,8021011],0,2866275845939707642144232570880,2005244683430906412244428613595,8021011⟩,⟨[61,463,733,751,9233407],0,3299520599907650563374757969920,2308342464148685905450396823015,9233407⟩,⟨[71,463,733,11635993],0,4158074884528206975097959874560,2908986547916371514330461039985,11635993⟩,⟨[47,71,127,463,733,1951],0,927578749533086275338240,649464764205890513671145,1951⟩,⟨[61,71,127,367,463,751],0,486847291151729295360,341062748049325651565,751⟩,⟨[29,47,71,127,367,487],0,680889690944962560,477685787704289435,487⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack10 : List AdaptiveState := [⟨[61,463,733,6152191,9233407],0,20299284238587048534789678984478064640,14201363732853368089338782280981475865,9233407⟩,⟨[71,127,463,733,6152191,31981567],0,70310219068376477746318204951005757440,49188979291568117026017617464238487065,31981567⟩,⟨[71,733,751,7173721],0,2563500228410865285579700961280,1793423035533381686990893626545,7173721⟩,⟨[71,127,463,733,751,7995391],0,2857120643681816080606644142080,1998839709196424023143889758695,7995391⟩,⟨[127,733,751,8021011],0,2866275845939707642144232570880,2005244683430906412244428613595,8021011⟩,⟨[61,463,733,751,9233407],0,3299520599907650563374757969920,2308342464148685905450396823015,9233407⟩,⟨[71,463,733,11635993],0,4158074884528206975097959874560,2908986547916371514330461039985,11635993⟩,⟨[47,71,127,463,733,1951],0,927578749533086275338240,649464764205890513671145,1951⟩,⟨[61,71,127,367,463,751],0,486847291151729295360,341062748049325651565,751⟩,⟨[29,47,71,127,367,487],0,680889690944962560,477685787704289435,487⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack11 : List AdaptiveState := [⟨[71,127,367,463,1951,6007,8191],0,46772699801744825646552365137920,32740560819643689243216378462155,8191⟩,⟨[71,127,367,463,751,1951,8191],0,7785069873792414388573962240,5450401335049723529751353165,8191⟩,⟨[29,47,71,127,367,487],0,680889690944962560,477685787704289435,487⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack12 : List AdaptiveState := [⟨[15583,43533823,147730423,1574961151,2147477503,2147483647],0,8517805188668865315542112380922540155656592933626788687155158620919651525185224001430738291560284160,5959049297843865820874838494322843680533126266166543803441960658314701253063297973611723802710449645,2147483647⟩,⟨[15583,1048573,43533823,147730423,1574961151,2147483647],0,3966423477220679335014869790655809428985102389983773579569548133864712896748102093939671040,2774906507527620800819555078860746361231205999817425702476362872666005876692668651258845715,2147483647⟩,⟨[751,15583,43533823,147730423,2147477503],0,2518419025228175714785769713404637412533334147318539150071970509504662257753128960,1761883819606936533843606732851470046983218020938078119467807496112969721630498285,2147477503⟩,⟨[751,15583,1048573,18466303,348270583],0,2764688578417751793317774009381852701813874601105550725133239190384803840,1934173799127602111839794085397715813488584194335639788343847709621950995,348270583⟩,⟨[15583,1048573,18466303,127710553],0,23287850042318536870539469959469917360180485966873925526707240960,16292160553917788400338833612300367707011877127245278197001110915,127710553⟩,⟨[751,15583,36067,1048573,43533823],0,429882180776340631148551313924848427347662031107328573440,300745228476644851727643532237545179888718256335071709755,43533823⟩,⟨[751,36067,85027,524287,1994623],0,18783848707744236292971651325034064319483540930560,13141171718537726899158987926881906120477681254935,1994623⟩,⟨[29,733,751,15583,36067,131071],0,27688637535043181542908168124885893120,19371084482479753718168125768003626755,131071⟩,⟨[751,15583,36067,340111],0,71847823252247669684765494364099051520,50265267789371192077880533627434607955,340111⟩,⟨[733,15583,36067,348463],0,73612162704553888039916625194322493440,51499616330220585941161810083816006515,348463⟩,⟨[71,127,751,15583,85027],0,498002545554561312553825374044160,348412845655658113238275483279805,85027⟩,⟨[29,71,127,733,751,15583,131071],0,767678760536852100002999005347840,537086103154677509029531864807265,131071⟩,⟨[29,733,751,15583,144271],0,844990159150487717984258060451840,591175387295652576887332756045265,144271⟩,⟨[29,487,733,751,36067],0,13555411947357670013864509440,9484102776688211961885936035,36067⟩,⟨[29,71,127,367,487,751],0,512029047590611845120,358742026565921365685,751⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack13 : List AdaptiveState := [⟨[733,36067,131071,348463,1048573,1994623],0,10580094493621442526906740231919045144792296673981440553123840,7401831410233949732240114189456208677615913736009529926870745,1994623⟩,⟨[733,15583,36067,131071,1048573,2787703],0,14786832876896332250102288637598690192396193271135190269296640,10344865986105350419811143783205969899683256219152679281110945,2787703⟩,⟨[733,36067,131071,348463,524287,1994623],0,10089983628834438510688554390933825504725748181798748160,7058956706146305247455460124813635939143878142970999565,1994623⟩,⟨[29,733,751,15583,36067,131071,524287],0,14516820395972719564768237649860175132098560,10156007770065862637637212154529317460498685,524287⟩,⟨[751,15583,36067,340111],0,71847823252247669684765494364099051520,50265267789371192077880533627434607955,340111⟩,⟨[733,15583,36067,348463],0,73612162704553888039916625194322493440,51499616330220585941161810083816006515,348463⟩,⟨[71,127,751,15583,85027],0,498002545554561312553825374044160,348412845655658113238275483279805,85027⟩,⟨[29,71,127,733,751,15583,131071],0,767678760536852100002999005347840,537086103154677509029531864807265,131071⟩,⟨[29,733,751,15583,144271],0,844990159150487717984258060451840,591175387295652576887332756045265,144271⟩,⟨[29,487,733,751,36067],0,13555411947357670013864509440,9484102776688211961885936035,36067⟩,⟨[29,71,127,367,487,751],0,512029047590611845120,358742026565921365685,751⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack14 : List AdaptiveState := [⟨[29,71,127,367,487,751],0,512029047590611845120,358742026565921365685,751⟩,⟨[29,47,61,71,127,733],0,1024125067937710080,718980867324936665,733⟩,⟨[29,61,71,127,367,751],0,1049239851620106240,736636604858154755,751⟩,⟨[23,47,61,71,127,463],0,1759248132341760,1237451782906445,463⟩,⟨[23,29,47,71,127,487],0,1850243725393920,1301596151782805,487⟩,⟨[23,29,47,61,283],0,8412353003520,5955661545935,283⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack15 : List AdaptiveState := [⟨[283,463,487,733,751],0,386916285898988612600463360,271300089733843929823945835,751⟩,⟨[47,61,283,463,733],0,1054336757441872527360,741790110745819891955,733⟩,⟨[29,47,283,367,487],0,1510724001784135680,1064449432443416615,487⟩,⟨[23,47,61,283,463],0,3903331793633280,2757471295767905,463⟩,⟨[29,47,61,71,367],0,10900513751040,7723419743315,367⟩,⟨[23,29,47,61,127],2,52659486720,37643408965,127⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack16 : List AdaptiveState := [⟨[127,487,751,1093,1381,8191],0,2179438309597631429119026139905392640,1524897507882470914987246971308185855,8191⟩,⟨[127,487,751,1093,11047],0,2939262017142899417591186620321628160,2056591718908272030016373738498538535,11047⟩,⟨[127,487,751,1093,5527],0,1064178862108218471249524482375680,745074182112280804405827700226635,5527⟩,⟨[127,487,691,1093,6007],0,1156582236531508063543260327444480,809781185443906421578760085989035,6007⟩,⟨[127,487,547,751,1381],0,243185297556722685386088775680,170327027296765357799290227085,1381⟩,⟨[47,127,487,691,1093],0,255993391021968063757025280,179502339468557526556070755,1093⟩,⟨[127,173,487,547,751],0,254286425759687607582720,178489158003088596215635,751⟩,⟨[47,127,137,487,691],0,427002947433859645440,300235902842849923405,691⟩,⟨[47,61,127,173,547],0,692923858126110720,488025980426067355,547⟩,⟨[29,47,61,127,137,191],0,1395265760133120,985015082387155,191⟩,⟨[29,61,127,137,281],0,2049296585195520,1449158314925605,281⟩,⟨[47,61,127,137,347],0,2528919190241280,1789530018787135,347⟩,⟨[29,47,61,127,137,383],0,2790531520266240,1975187311802515,383⟩,⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack17 : List AdaptiveState := [⟨[487,1093,8191,11047,131071,190753,1048573],0,330964054722402188078511004107469678976853823414801518632632320,231542521498964606924996226701120847067138006578751655599120405,1048573⟩,⟨[127,487,751,1093,11047,131071,262111],0,827227715547909360236740187525176804172621760430080,578731163521178995323966539503967874129013875252985,262111⟩,⟨[127,487,751,1093,8191,11047,131071,524287],0,1654657415643626780383195120548467434936422283345920,1157605844581220825991341245109578784650313407734745,524287⟩,⟨[487,1093,8191,11047,190753],0,4593057684013683798042126029396638581003386880,3213337819925246652711173965808797808077709305,190753⟩,⟨[127,487,751,1093,11047,262111],0,6311246609099650270360871792031683381443952640,4415402060876769043678361647534297244463030535,262111⟩,⟨[127,751,1093,1381,8191,15583],0,33964366616769488191390903364285638901760,23762477865332544268246269553895460178465,15583⟩,⟨[127,487,751,1093,1381,16381],0,35703558387828398071827886223930142228480,24979346076622756058406092636999392490755,16381⟩,⟨[127,487,751,1093,11047],0,2939262017142899417591186620321628160,2056591718908272030016373738498538535,11047⟩,⟨[127,487,751,1093,5527],0,1064178862108218471249524482375680,745074182112280804405827700226635,5527⟩,⟨[127,487,691,1093,6007],0,1156582236531508063543260327444480,809781185443906421578760085989035,6007⟩,⟨[127,487,547,751,1381],0,243185297556722685386088775680,170327027296765357799290227085,1381⟩,⟨[47,127,487,691,1093],0,255993391021968063757025280,179502339468557526556070755,1093⟩,⟨[127,173,487,547,751],0,254286425759687607582720,178489158003088596215635,751⟩,⟨[47,127,137,487,691],0,427002947433859645440,300235902842849923405,691⟩,⟨[47,61,127,173,547],0,692923858126110720,488025980426067355,547⟩,⟨[29,47,61,127,137,191],0,1395265760133120,985015082387155,191⟩,⟨[29,61,127,137,281],0,2049296585195520,1449158314925605,281⟩,⟨[47,61,127,137,347],0,2528919190241280,1789530018787135,347⟩,⟨[29,47,61,127,137,383],0,2790531520266240,1975187311802515,383⟩,⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack18 : List AdaptiveState := [⟨[127,487,751,1093,11047],0,2939262017142899417591186620321628160,2056591718908272030016373738498538535,11047⟩,⟨[127,487,751,1093,5527],0,1064178862108218471249524482375680,745074182112280804405827700226635,5527⟩,⟨[127,487,691,1093,6007],0,1156582236531508063543260327444480,809781185443906421578760085989035,6007⟩,⟨[127,487,547,751,1381],0,243185297556722685386088775680,170327027296765357799290227085,1381⟩,⟨[47,127,487,691,1093],0,255993391021968063757025280,179502339468557526556070755,1093⟩,⟨[127,173,487,547,751],0,254286425759687607582720,178489158003088596215635,751⟩,⟨[47,127,137,487,691],0,427002947433859645440,300235902842849923405,691⟩,⟨[47,61,127,173,547],0,692923858126110720,488025980426067355,547⟩,⟨[29,47,61,127,137,191],0,1395265760133120,985015082387155,191⟩,⟨[29,61,127,137,281],0,2049296585195520,1449158314925605,281⟩,⟨[47,61,127,137,347],0,2528919190241280,1789530018787135,347⟩,⟨[29,47,61,127,137,383],0,2790531520266240,1975187311802515,383⟩,⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack19 : List AdaptiveState := [⟨[47,61,127,547,691],0,479503309823268618240,337225952474412542305,691⟩,⟨[61,127,173,547,751],0,521078741310835261440,366507511299976583605,751⟩,⟨[29,47,61,127,137,191],0,1395265760133120,985015082387155,191⟩,⟨[29,61,127,137,281],0,2049296585195520,1449158314925605,281⟩,⟨[47,61,127,137,347],0,2528919190241280,1789530018787135,347⟩,⟨[29,47,61,127,137,383],0,2790531520266240,1975187311802515,383⟩,⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack20 : List AdaptiveState := [⟨[29,47,127,191,487,547],0,373127550637839482880,262397182782031833295,547⟩,⟨[29,61,127,137,281],0,2049296585195520,1449158314925605,281⟩,⟨[47,61,127,137,347],0,2528919190241280,1789530018787135,347⟩,⟨[29,47,61,127,137,383],0,2790531520266240,1975187311802515,383⟩,⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack21 : List AdaptiveState := [⟨[47,61,127,137,463],1,3371892253655040,2387759074058915,463⟩,⟨[29,47,127,137,487],1,3546300473671680,2511530602735835,487⟩,⟨[29,47,61,127,547],1,3982321023713280,2820959424428135,547⟩,⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack22 : List AdaptiveState := [⟨[29,61,127,137,563],0,4098593170391040,2903473776879415,563⟩,⟨[23,47,61,127,173],1,9162750689280,6512309750945,173⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack23 : List AdaptiveState := [⟨[61,127,191,733,751,1381],0,341745618583959700511454658560,239800518728945615599975286845,1381⟩,⟨[47,61,127,173,191,733],0,475194031523097477120,334609645056589890445,733⟩,⟨[23,47,127,173,191,487],0,858513088582778880,605755516103651065,487⟩,⟨[23,61,127,173,281],0,2583895694376960,1829959040015545,281⟩,⟨[47,61,127,173,367],1,3371892253655040,2390017678596815,367⟩,⟨[23,47,61,127,173,383],0,3518496264683520,2494214634611935,383⟩,⟨[23,47,127,173,487],1,4471422336368640,3171494848710215,487⟩,⟨[23,61,127,173,563],0,5167791388753920,3666430389782035,563⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack24 : List AdaptiveState := [⟨[47,61,127,367,383,691],0,896006184779246469120,632525348693682880195,691⟩,⟨[47,127,173,367,487],1,1645483419783659520,1163938609476648905,487⟩,⟨[61,127,173,367,563],0,1901747231061442560,1345579953050006845,563⟩,⟨[47,61,127,367,691],1,2333349439529287680,1651502215910399165,691⟩,⟨[23,47,61,127,173,383],0,3518496264683520,2494214634611935,383⟩,⟨[23,47,127,173,487],1,4471422336368640,3171494848710215,487⟩,⟨[23,61,127,173,563],0,5167791388753920,3666430389782035,563⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack25 : List AdaptiveState := [⟨[23,61,127,173,563],0,5167791388753920,3666430389782035,563⟩,⟨[23,29,47,61,127,191],1,10110621450240,7189891112315,191⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack26 : List AdaptiveState := [⟨[47,61,127,191,367,463],1,1726408833871380480,1221713487695677115,463⟩,⟨[29,47,127,191,367,487],1,1815705842519900160,1285042048612947635,487⟩,⟨[29,61,127,191,367,563],0,2098479703240212480,1485582491517637615,563⟩,⟨[23,29,47,61,127,191,383],0,3882478636892160,2753728296016645,383⟩,⟨[23,47,61,127,191,463],1,4691328352911360,3328919585001845,463⟩,⟨[23,29,47,127,191,487],1,4933983267717120,3501476971697405,487⟩,⟨[23,29,61,127,191,563],0,5702390497935360,4047908696233345,563⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack27 : List AdaptiveState := [⟨[23,127,191,463,487,751],1,1721604913637999247360,1217509062259819784765,751⟩,⟨[23,61,127,191,463,563],0,2645909191042007040,1874181726356038735,563⟩,⟨[23,29,47,127,191,487],1,4933983267717120,3501476971697405,487⟩,⟨[23,29,61,127,191,563],0,5702390497935360,4047908696233345,563⟩,⟨[23,29,61,127,281],1,14849975255040,10577797919165,281⟩,⟨[23,47,61,127,347],1,18325501378560,13062262910855,347⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack28 : List AdaptiveState := [⟨[47,127,347,367,487],1,3290966839567319040,2334605187794203295,487⟩,⟨[23,47,61,127,347,383],0,7036992529367040,5002846694857465,383⟩,⟨[23,47,127,347,487],1,8942844672737280,6361322037586385,487⟩,⟨[29,47,61,127,367],2,19378691112960,13815131090155,367⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack29 : List AdaptiveState := [⟨[29,47,127,367,487],2,9456801263124480,6727968840905485,487⟩,⟨[47,61,127,367,521],0,10115676760965120,7197683297970755,521⟩,⟨[23,29,47,61,127,383],1,20221242900480,14417425633595,383⟩,⟨[23,47,61,127,463],2,24434001838080,17428898350795,463⟩,⟨[23,29,47,127,487],2,25697829519360,18332340165955,487⟩,⟨[23,47,61,127,521],0,27488252067840,19612216070765,521⟩,⟨[29,47,61,137],1,56773509120,40607456915,137⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack30 : List AdaptiveState := [⟨[29,47,61,137,191],0,10900513751040,7756024270765,191⟩,⟨[29,61,137,281],0,16010129571840,11410695393115,281⟩,⟨[47,61,137,347],0,19757181173760,14090787549505,347⟩,⟨[29,47,61,137,383],0,21801027502080,15552655998445,383⟩,⟨[23,47,61,173],1,71583989760,51278029535,173⟩,⟨[23,29,47,61,191],1,78989230080,56613315845,191⟩,⟨[23,29,61,281],1,116015431680,83289747395,281⟩,⟨[23,47,61,347],1,143167979520,102852463865,347⟩,⟨[29,47,61,367],2,151396024320,108780559765,367⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack31 : List AdaptiveState := [⟨[29,47,61,367,383],1,58136073338880,41662954389995,383⟩,⟨[23,29,47,61,383],1,157978460160,113523036485,383⟩,⟨[23,29,31,47,71],0,477757440,344995745,71⟩,⟨[23,29,31,47,127],2,849346560,617105065,127⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack32 : List AdaptiveState := [⟨[23,31,47,127,347],1,295572602880,214135457555,347⟩,⟨[29,31,47,127,367],2,312559534080,226477558855,367⟩,⟨[29,31,47,137],1,915701760,665696015,137⟩,⟨[23,31,47,173],1,1154580480,840623435,173⟩,⟨[23,29,31,47,191],1,1274019840,928087145,191⟩,⟨[23,29,31,53],0,7464960,5479405,53⟩,⟨[23,29,61],3,8570880,6306485,61⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack33 : List AdaptiveState := [⟨[23,61,71,127,173],0,13744126033920,9837744517385,173⟩,⟨[23,29,61,71,127,191],0,15165932175360,10861324871795,191⟩,⟨[23,29,61,127,283],1,22432941342720,16092957794335,283⟩,⟨[23,61,71,127,347],0,27488252067840,19732354610015,347⟩,⟨[29,61,71,137],0,85160263680,61343179595,137⟩,⟨[23,61,71,173],0,107375984640,77462555255,173⟩,⟨[23,29,61,71,191],0,118483845120,85522243085,191⟩,⟨[23,29,61,107],0,925655040,674793895,107⟩,⟨[23,29,61,127],3,1097072640,800923595,127⟩,⟨[29,61,137],2,1182781440,863988445,137⟩,⟨[23,61,173],2,1491333120,1091021905,173⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack34 : List AdaptiveState := [⟨[23,29,61,127,191],2,210637946880,152976406645,191⟩,⟨[29,61,137],2,1182781440,863988445,137⟩,⟨[23,61,173],2,1491333120,1091021905,173⟩,⟨[23,29,31,71],1,9953280,7340335,71⟩,⟨[23,29,31,107],0,14929920,11062195,107⟩,⟨[23,29,31,127],3,17694720,13129895,127⟩,⟨[29,31,137],2,19077120,14163745,137⟩,⟨[23,29,47],2,207360,156745,47⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack35 : List AdaptiveState := [⟨[23,29,47,127],2,26542080,19906615,127⟩,⟨[23,29,53],0,233280,176755,53⟩,⟨[23,29,71],1,311040,236785,71⟩,⟨[23,29,107],0,466560,356845,107⟩,⟨[5,23,31],4,4608,3565,31⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack36 : List AdaptiveState := [⟨[47,127,313,421,487,733],0,4436473188766259753227061821440,3108146281317657182957790108565,733⟩,⟨[127,313,367,421,487,751],0,4545269533994860128646799032320,3184471838021228573535198324055,751⟩,⟨[47,61,127,313,421,733],0,9091133583537417527104634880,6382230557120445960898952995,733⟩,⟨[61,127,313,367,421,751],0,9314076913923893706243440640,6538956546244822532926485265,751⟩,⟨[47,127,211,313,367,487],0,14322846923196468591329280,10071992175187568036079205,487⟩,⟨[47,61,127,211,313,733],0,21542970577102885135319040,15159692534727900144653095,733⟩,⟨[23,47,61,127,313,421],0,33656903741919713034240,23724793994001903122545,421⟩,⟨[23,47,127,211,313,487],0,38920779682599099432960,27444120368358496011115,487⟩,⟨[47,61,127,157,211,367],0,93471643802837975040,66075746896547080555,367⟩,⟨[23,47,61,127,157,421],0,107187591534776156160,75798063878600329465,421⟩,⟨[23,47,53,61,127,313],0,376206113541980160,267077866893335695,313⟩,⟨[23,47,61,79,127,211],0,1607588810588160,1146770108758345,211⟩,⟨[23,47,53,61,157],0,9360223764480,6718771021945,157⟩,⟨[5,23,47,53,61,127],0,94787076096,68796575005,127⟩,⟨[23,31,47,53,79],0,955514880,701552785,79⟩,⟨[5,23,31,47,53,127],0,1528823808,1127812705,127⟩,⟨[23,31,47,59],2,13271040,9885745,59⟩,⟨[5,23,47,61],3,13713408,10220855,61⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack37 : List AdaptiveState := [⟨[127,487,733,751,40063,53887],0,7202811918589605520005794894352434237276160,5039284298840897505216652555837082333279515,53887⟩,⟨[127,313,487,733,751,53887],0,179782645731569626597588730390186557440,125783997674684809056152873120761858405,53887⟩,⟨[47,127,421,487,733,2503],0,11108928864670714422080562800885760,7779690142138095928943348641738195,2503⟩,⟨[127,313,367,421,487,751],0,4545269533994860128646799032320,3184471838021228573535198324055,751⟩,⟨[47,61,127,313,421,733],0,9091133583537417527104634880,6382230557120445960898952995,733⟩,⟨[61,127,313,367,421,751],0,9314076913923893706243440640,6538956546244822532926485265,751⟩,⟨[47,127,211,313,367,487],0,14322846923196468591329280,10071992175187568036079205,487⟩,⟨[47,61,127,211,313,733],0,21542970577102885135319040,15159692534727900144653095,733⟩,⟨[23,47,61,127,313,421],0,33656903741919713034240,23724793994001903122545,421⟩,⟨[23,47,127,211,313,487],0,38920779682599099432960,27444120368358496011115,487⟩,⟨[47,61,127,157,211,367],0,93471643802837975040,66075746896547080555,367⟩,⟨[23,47,61,127,157,421],0,107187591534776156160,75798063878600329465,421⟩,⟨[23,47,53,61,127,313],0,376206113541980160,267077866893335695,313⟩,⟨[23,47,61,79,127,211],0,1607588810588160,1146770108758345,211⟩,⟨[23,47,53,61,157],0,9360223764480,6718771021945,157⟩,⟨[5,23,47,53,61,127],0,94787076096,68796575005,127⟩,⟨[23,31,47,53,79],0,955514880,701552785,79⟩,⟨[5,23,31,47,53,127],0,1528823808,1127812705,127⟩,⟨[23,31,47,59],2,13271040,9885745,59⟩,⟨[5,23,47,61],3,13713408,10220855,61⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack38 : List AdaptiveState := [⟨[47,127,211,313,487,733],0,10512969641626207946035691520,7382770264412487370446057265,733⟩,⟨[47,61,127,211,313,733],0,21542970577102885135319040,15159692534727900144653095,733⟩,⟨[23,47,61,127,313,421],0,33656903741919713034240,23724793994001903122545,421⟩,⟨[23,47,127,211,313,487],0,38920779682599099432960,27444120368358496011115,487⟩,⟨[47,61,127,157,211,367],0,93471643802837975040,66075746896547080555,367⟩,⟨[23,47,61,127,157,421],0,107187591534776156160,75798063878600329465,421⟩,⟨[23,47,53,61,127,313],0,376206113541980160,267077866893335695,313⟩,⟨[23,47,61,79,127,211],0,1607588810588160,1146770108758345,211⟩,⟨[23,47,53,61,157],0,9360223764480,6718771021945,157⟩,⟨[5,23,47,53,61,127],0,94787076096,68796575005,127⟩,⟨[23,31,47,53,79],0,955514880,701552785,79⟩,⟨[5,23,31,47,53,127],0,1528823808,1127812705,127⟩,⟨[23,31,47,59],2,13271040,9885745,59⟩,⟨[5,23,47,61],3,13713408,10220855,61⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack39 : List AdaptiveState := [⟨[47,61,79,127,211,367],0,591592682296442880,420864629914312615,367⟩,⟨[23,47,53,61,157],0,9360223764480,6718771021945,157⟩,⟨[5,23,47,53,61,127],0,94787076096,68796575005,127⟩,⟨[23,31,47,53,79],0,955514880,701552785,79⟩,⟨[5,23,31,47,53,127],0,1528823808,1127812705,127⟩,⟨[23,31,47,59],2,13271040,9885745,59⟩,⟨[5,23,47,61],3,13713408,10220855,61⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack40 : List AdaptiveState := [⟨[47,59,61,127,137,191],0,2790531520266240,2003996202098005,191⟩,⟨[59,61,127,137,281],0,4098593170391040,2948287606227955,281⟩,⟨[23,47,59,61,127,191],1,20221242900480,14627709504365,191⟩,⟨[23,59,61,127,281],1,29699950510080,21520347490715,281⟩,⟨[47,59,61,137],1,113547018240,82615170965,137⟩,⟨[23,47,59,61,191],1,157978460160,115178814995,191⟩,⟨[23,31,47,59,71],0,955514880,701887895,71⟩,⟨[23,31,47,59,127],2,1698693120,1255489615,127⟩,⟨[5,23,47,61],3,13713408,10220855,61⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack41 : List AdaptiveState := [⟨[47,61,127,137,157,283],0,62608365188693360640,44318294917706178455,283⟩,⟨[47,61,71,127,137,313],0,69221924891724349440,49016347382480685005,313⟩,⟨[47,61,79,127,137,283],0,396255475877806080,282282133233797315,283⟩,⟨[23,47,61,71,127,157],1,1597478189137920,1143078458582605,157⟩,⟨[23,47,61,71,79,127,191],0,1941239318446080,1390624112033615,191⟩,⟨[23,61,71,79,127,281],0,2851195248967680,2045892018227465,281⟩,⟨[23,47,61,79,127,283],1,2871416491868160,2060453527253995,283⟩,⟨[47,61,71,79,127,367],1,3720708693688320,2672036906368255,367⟩,⟨[47,61,71,79,137],0,10900513751040,7854042270215,137⟩,⟨[23,47,61,71,157],1,12480298352640,9000617784115,157⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack42 : List AdaptiveState := [⟨[47,127,191,283,313,487,733],0,3605353513324489728814051491840,2533606595570281746245656091165,733⟩,⟨[47,61,127,191,283,313,733],0,7388019494517396985274695680,5202477608973884489210792795,733⟩,⟨[23,47,127,191,283,313,487],0,13347624368130589269688320,9418226747494644257096015,487⟩,⟨[47,61,127,157,191,283,367],0,32055482976611000647680,22675762911287956139855,367⟩,⟨[23,47,61,71,127,191,313],0,96308765066746920960,68336659489443874715,313⟩,⟨[23,61,71,127,157,281],0,450488849336893440,321205046861712005,281⟩,⟨[23,47,61,127,157,283],1,453683805715169280,323491203778877215,283⟩,⟨[23,47,61,71,127,313],1,501608151389306880,357783557536355365,313⟩,⟨[47,61,71,127,157,367],1,587871973602754560,419509794299816035,367⟩,⟨[23,47,61,71,127,157,383],0,613431624628961280,437799049637137715,383⟩,⟨[23,47,61,71,79,127,191],0,1941239318446080,1390624112033615,191⟩,⟨[23,61,71,79,127,281],0,2851195248967680,2045892018227465,281⟩,⟨[23,47,61,79,127,283],1,2871416491868160,2060453527253995,283⟩,⟨[47,61,71,79,127,367],1,3720708693688320,2672036906368255,367⟩,⟨[47,61,71,79,137],0,10900513751040,7854042270215,137⟩,⟨[23,47,61,71,157],1,12480298352640,9000617784115,157⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack43 : List AdaptiveState := [⟨[47,61,127,283,313,367,383],0,20130843309311708406743040,14232187340535543948113495,383⟩,⟨[47,127,283,313,367,487],1,25582946705583629433569280,18096802179741018022797055,487⟩,⟨[61,127,283,313,367,563],0,29567176110551571722403840,20920943793006556769681195,563⟩,⟨[47,61,127,283,313,733],1,38479268200611442631639040,27238102664784735545606245,733⟩,⟨[23,47,61,127,283,313,383],0,54703378557912251105280,38779802017808021656985,383⟩,⟨[23,47,127,283,313,487],1,69518876917346819112960,49310087683218032759665,487⟩,⟨[23,61,127,283,313,563],0,80345587256933618810880,57005296438709963950085,563⟩,⟨[47,61,127,157,283,367],1,166955640503182295040,118721271786847937905,367⟩,⟨[23,47,61,127,157,283,383],0,174214581394625003520,123897131047309973345,383⟩,⟨[23,47,127,157,283,487],1,221397697189002608640,157540216240313203705,487⟩,⟨[23,47,61,71,127,313],1,501608151389306880,357783557536355365,313⟩,⟨[47,61,71,127,157,367],1,587871973602754560,419509794299816035,367⟩,⟨[23,47,61,71,127,157,383],0,613431624628961280,437799049637137715,383⟩,⟨[23,47,61,71,79,127,191],0,1941239318446080,1390624112033615,191⟩,⟨[23,61,71,79,127,281],0,2851195248967680,2045892018227465,281⟩,⟨[23,47,61,79,127,283],1,2871416491868160,2060453527253995,283⟩,⟨[47,61,71,79,127,367],1,3720708693688320,2672036906368255,367⟩,⟨[47,61,71,79,137],0,10900513751040,7854042270215,137⟩,⟨[23,47,61,71,157],1,12480298352640,9000617784115,157⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack44 : List AdaptiveState := [⟨[47,127,157,283,367,487],1,81474352565552959979520,57817259360194945759735,487⟩,⟨[61,127,157,283,367,563],0,94162981243794814402560,66840076015995389040515,563⟩,⟨[23,47,61,127,157,283,383],0,174214581394625003520,123897131047309973345,383⟩,⟨[23,47,127,157,283,487],1,221397697189002608640,157540216240313203705,487⟩,⟨[23,47,61,71,127,313],1,501608151389306880,357783557536355365,313⟩,⟨[47,61,71,127,157,367],1,587871973602754560,419509794299816035,367⟩,⟨[23,47,61,71,127,157,383],0,613431624628961280,437799049637137715,383⟩,⟨[23,47,61,71,79,127,191],0,1941239318446080,1390624112033615,191⟩,⟨[23,61,71,79,127,281],0,2851195248967680,2045892018227465,281⟩,⟨[23,47,61,79,127,283],1,2871416491868160,2060453527253995,283⟩,⟨[47,61,71,79,127,367],1,3720708693688320,2672036906368255,367⟩,⟨[47,61,71,79,137],0,10900513751040,7854042270215,137⟩,⟨[23,47,61,71,157],1,12480298352640,9000617784115,157⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack45 : List AdaptiveState := [⟨[23,47,61,79,127,191,283],0,551311966438686720,393546623705513045,283⟩,⟨[23,61,71,79,127,281],0,2851195248967680,2045892018227465,281⟩,⟨[23,47,61,79,127,283],1,2871416491868160,2060453527253995,283⟩,⟨[47,61,71,79,127,367],1,3720708693688320,2672036906368255,367⟩,⟨[47,61,71,79,137],0,10900513751040,7854042270215,137⟩,⟨[23,47,61,71,157],1,12480298352640,9000617784115,157⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack46 : List AdaptiveState := [⟨[23,47,61,283,313],1,1112943085895024640,797265722699122585,313⟩,⟨[23,47,61,71,313],1,3918813682728960,2817193366427995,313⟩,⟨[23,47,61,71,79,191],0,15165932175360,10949796157745,191⟩,⟨[23,61,71,79,281],0,22274962882560,16109385970295,281⟩,⟨[5,23,47,61,71,127],1,126382768128,92161449535,127⟩,⟨[5,47,61,71,137],0,136256421888,99418256585,137⟩,⟨[5,23,47,61,71,191],0,189574152192,138605014655,191⟩,⟨[47,61,71,229],1,227094036480,166180881445,229⟩,⟨[23,47,61,79],3,1097072640,807447545,79⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack47 : List AdaptiveState := [⟨[23,47,61,79,127],3,140425297920,102545838215,127⟩,⟨[47,61,79,137],2,151396024320,110620313665,137⟩,⟨[23,47,61,157],3,173337477120,126769264565,157⟩,⟨[23,47,61,79,191],2,210637946880,154222481095,191⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack48 : List AdaptiveState := [⟨[23,47,61,127,157,191],2,4259941837701120,3075042050553205,191⟩,⟨[23,61,127,157,281],2,6256789574123520,4524014744531155,281⟩,⟨[23,47,61,127,313],3,6966779880407040,5039205035723315,313⟩,⟨[47,61,127,157,367],3,8164888522260480,5908588652110085,367⟩,⟨[23,47,61,79,127,191],2,26961657200640,19586255099065,191⟩,⟨[23,61,79,127,281],2,39599934013440,28815380538415,281⟩,⟨[47,61,79,137],2,151396024320,110620313665,137⟩,⟨[23,47,61,157],3,173337477120,126769264565,157⟩,⟨[23,47,61,79,191],2,210637946880,154222481095,191⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack49 : List AdaptiveState := [⟨[23,61,79,127,281],2,39599934013440,28815380538415,281⟩,⟨[47,61,79,137],2,151396024320,110620313665,137⟩,⟨[23,47,61,157],3,173337477120,126769264565,157⟩,⟨[23,47,61,79,191],2,210637946880,154222481095,191⟩,⟨[23,47,61,89],1,1234206720,909656095,89⟩,⟨[5,23,47,61,107],0,1481048064,1093631485,107⟩,⟨[5,23,47,61,127],3,1755316224,1298048585,127⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack50 : List AdaptiveState := [⟨[5,47,61,127,137,191],1,46508858671104,33966037323695,191⟩,⟨[47,61,127,137,239],1,58136073338880,42502004818655,239⟩,⟨[23,47,61,127,179],1,315956920320,232350696715,179⟩,⟨[5,23,47,61,127,191],2,337020715008,247927279735,191⟩,⟨[47,61,127,229],3,403722731520,297253125965,229⟩,⟨[23,47,61,127,239],2,421275893760,310233611815,239⟩,⟨[23,47,61,127,269],0,473935380480,349175069365,269⟩,⟨[5,47,61,137],2,1892450304,1400257135,137⟩,⟨[23,47,61,179],1,2468413440,1829533045,179⟩,⟨[5,23,47,61,191],2,2632974336,1952183305,191⟩,⟨[47,61,229],3,3154083840,2340575795,229⟩,⟨[5,23,31,47,71],1,15925248,11896405,71⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack51 : List AdaptiveState := [⟨[31,47,71,79,127,137],0,22504286453760,16351858497005,137⟩,⟨[23,31,47,71,127,157],1,25765777244160,18738991124305,157⟩,⟨[23,31,47,71,79,127,191],0,31310311587840,22797116590715,191⟩,⟨[31,47,71,79,137],0,175814737920,128754791315,137⟩,⟨[23,31,47,71,157],1,201295134720,147551111215,157⟩,⟨[5,23,31,47,71,127],1,2038431744,1510843435,127⟩,⟨[5,31,47,71,137],0,2197684224,1629807485,137⟩,⟨[23,31,47,79],3,17694720,13236845,79⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack52 : List AdaptiveState := [⟨[31,47,79,127,137],2,312559534080,230307866155,137⟩,⟨[23,31,47,127,157],3,357858017280,263929452455,157⟩,⟨[31,47,79,137],2,2441871360,1813447765,137⟩,⟨[23,31,47,89],1,19906560,14912395,89⟩,⟨[5,23,31,47,107],0,23887872,17928385,107⟩,⟨[5,23,31,47,127],3,28311552,21279485,127⟩,⟨[5,31,47,137],2,30523392,22955035,137⟩,⟨[23,31,47,179],1,39813120,29992345,179⟩,⟨[5,23,31,53],1,248832,188945,53⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack53 : List AdaptiveState := [⟨[23,31,53,59],0,14929920,11147755,59⟩,⟨[5,23,53,61],1,15427584,11525645,61⟩,⟨[23,31,53,79],1,19906560,14926655,79⟩,⟨[5,23,31,53,127],1,31850496,23996015,127⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack54 : List AdaptiveState := [⟨[23,31,53,79],1,19906560,14926655,79⟩,⟨[5,23,31,53,127],1,31850496,23996015,127⟩,⟨[23,31,59],3,276480,210335,59⟩,⟨[5,23,61],4,285696,217465,61⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack55 : List AdaptiveState := [⟨[61,71,79,127,137],1,29068036669440,21222624857815,137⟩,⟨[23,61,71,127,157],2,33280795607040,24320818267715,157⟩,⟨[61,71,79,137],1,227094036480,167107282345,137⟩,⟨[23,61,71,89],0,1851310080,1374161335,89⟩,⟨[5,23,61,71,127],2,2632974336,1960881905,127⟩,⟨[5,61,71,137],1,2838675456,2115282055,137⟩,⟨[23,61,79],4,22855680,17179735,79⟩,⟨[23,61,89],2,25712640,19354385,89⟩,⟨[5,23,61,107],1,30855168,23268755,107⟩,⟨[5,23,61,127],4,36569088,27618055,127⟩,⟨[5,61,137],3,39426048,29792705,137⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack56 : List AdaptiveState := [⟨[23,61,89],2,25712640,19354385,89⟩,⟨[5,23,61,107],1,30855168,23268755,107⟩,⟨[5,23,61,127],4,36569088,27618055,127⟩,⟨[5,61,137],3,39426048,29792705,137⟩,⟨[5,23,31,71],2,331776,253115,71⟩,⟨[23,31,79],4,368640,281635,79⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack57 : List AdaptiveState := [⟨[23,31,79,127],4,47185920,35767645,127⟩,⟨[23,31,89],2,414720,317285,89⟩,⟨[5,23,31,107],1,497664,381455,107⟩,⟨[5,23,31,127],4,589824,452755,127⟩,⟨[5,23,47],3,6912,5405,47⟩,⟨[5,23,53],1,7776,6095,53⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack58 : List AdaptiveState := [⟨[23,53,59],0,466560,359605,59⟩,⟨[23,59],3,8640,6785,59⟩,⟨[5,23,71],2,10368,8165,71⟩,⟨[23,79],4,11520,9085,79⟩,⟨[23,89],2,12960,10235,89⟩]
private def stack59 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 18 0x6428c80004222906931ca8 stack0 = some stack1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked1 : replayChunk keepPrime 18 0x6318001000220880000841 stack1 = some stack2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked2 : replayChunk keepPrime 18 0x100421084000002100c40 stack2 = some stack3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked3 : replayChunk keepPrime 18 0x108460080000884000022 stack3 = some stack4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked4 : replayChunk keepPrime 18 0x100462000210042100021 stack4 = some stack5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked5 : replayChunk keepPrime 18 0x42110c000802100400 stack5 = some stack6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked6 : replayChunk keepPrime 18 0x1488010042110c8000420 stack6 = some stack7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked7 : replayChunk keepPrime 18 0x2108045180250040008821 stack7 = some stack8 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked8 : replayChunk keepPrime 18 0x1002100001108a400420 stack8 = some stack9 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked9 : replayChunk keepPrime 18 0x108420004210800000000 stack9 = some stack10 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked10 : replayChunk keepPrime 18 0x2208021000000044000021 stack10 = some stack11 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked11 : replayChunk keepPrime 18 0x2210842104840046110001 stack11 = some stack12 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked12 : replayChunk keepPrime 18 0x4208021084230040000000 stack12 = some stack13 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked13 : replayChunk keepPrime 18 0x40004400002000021 stack13 = some stack14 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked14 : replayChunk keepPrime 18 0x2110840080000884000420 stack14 = some stack15 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked15 : replayChunk keepPrime 18 0x3188421092a0042008000 stack15 = some stack16 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked16 : replayChunk keepPrime 18 0x21084421080110c63 stack16 = some stack17 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked17 : replayChunk keepPrime 18 0x100400004410000108440 stack17 = some stack18 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked18 : replayChunk keepPrime 18 0x4008020080200042000422 stack18 = some stack19 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked19 : replayChunk keepPrime 18 0x2008401084211080000422 stack19 = some stack20 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked20 : replayChunk keepPrime 18 0x8021088400800108801 stack20 = some stack21 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked21 : replayChunk keepPrime 18 0x100022000020000100863 stack21 = some stack22 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked22 : replayChunk keepPrime 18 0x21080200802108442188c0 stack22 = some stack23 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked23 : replayChunk keepPrime 18 0x8442200010882008400 stack23 = some stack24 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked24 : replayChunk keepPrime 18 0x100801004200042100801 stack24 = some stack25 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked25 : replayChunk keepPrime 18 0x4422002100001108e0 stack25 = some stack26 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked26 : replayChunk keepPrime 18 0x210021000200800108043 stack26 = some stack27 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked27 : replayChunk keepPrime 18 0x218000080211008000400 stack27 = some stack28 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked28 : replayChunk keepPrime 18 0x8800080001086400001 stack28 = some stack29 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked29 : replayChunk keepPrime 18 0x500020004400002210001 stack29 = some stack30 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked30 : replayChunk keepPrime 18 0x2000401000600800300000 stack30 = some stack31 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked31 : replayChunk keepPrime 18 0x80010000010c008400 stack31 = some stack32 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked32 : replayChunk keepPrime 18 0x521400084211000000800 stack32 = some stack33 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked33 : replayChunk keepPrime 18 0x443004000000010020 stack33 = some stack34 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked34 : replayChunk keepPrime 18 0x200001100000084000401 stack34 = some stack35 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked35 : replayChunk keepPrime 18 0x4318c62108435240008001 stack35 = some stack36 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked36 : replayChunk keepPrime 18 0x2000001080210846009062 stack36 = some stack37 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked37 : replayChunk keepPrime 18 0x2000421004210002000422 stack37 = some stack38 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked38 : replayChunk keepPrime 18 0x2008401000211000108001 stack38 = some stack39 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked39 : replayChunk keepPrime 18 0x4300483000200042108021 stack39 = some stack40 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked40 : replayChunk keepPrime 18 0x42314a9004010002000400 stack40 = some stack41 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked41 : replayChunk keepPrime 18 0x2210846000200040108442 stack41 = some stack42 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked42 : replayChunk keepPrime 18 0x8420001084400840100001 stack42 = some stack43 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked43 : replayChunk keepPrime 18 0x300002000200042010021 stack43 = some stack44 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked44 : replayChunk keepPrime 18 0x20000400002010c0100001 stack44 = some stack45 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked45 : replayChunk keepPrime 18 0x2000424004200800010800 stack45 = some stack46 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked46 : replayChunk keepPrime 18 0x128000000000140000021 stack46 = some stack47 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked47 : replayChunk keepPrime 18 0x8000400080200004019064 stack47 = some stack48 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked48 : replayChunk keepPrime 18 0x100001100200002200423 stack48 = some stack49 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked49 : replayChunk keepPrime 18 0x330020084000044008420 stack49 = some stack50 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked50 : replayChunk keepPrime 18 0x6318000004000000200001 stack50 = some stack51 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked51 : replayChunk keepPrime 18 0x4008c00000600800000060 stack51 = some stack52 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked52 : replayChunk keepPrime 18 0x8000000004800040008021 stack52 = some stack53 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked53 : replayChunk keepPrime 18 0x801000001006318021 stack53 = some stack54 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked54 : replayChunk keepPrime 18 0x4221800080000846300021 stack54 = some stack55 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked55 : replayChunk keepPrime 18 0x100422000001800008021 stack55 = some stack56 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked56 : replayChunk keepPrime 18 0x110020004230000200401 stack56 = some stack57 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked57 : replayChunk keepPrime 18 0x200000100420080e008000 stack57 = some stack58 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked58 : replayChunk keepPrime 8 0x10020 stack58 = some stack59 := by decide +kernel

theorem sibling_forest_exclusion {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T ⟨[5,23],4,144,115,23⟩) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have h0 : P stack0 := ⟨_,List.mem_cons_self,initial⟩
  have h1 := advance checked0 h0
  have h2 := advance checked1 h1
  have h3 := advance checked2 h2
  have h4 := advance checked3 h3
  have h5 := advance checked4 h4
  have h6 := advance checked5 h5
  have h7 := advance checked6 h6
  have h8 := advance checked7 h7
  have h9 := advance checked8 h8
  have h10 := advance checked9 h9
  have h11 := advance checked10 h10
  have h12 := advance checked11 h11
  have h13 := advance checked12 h12
  have h14 := advance checked13 h13
  have h15 := advance checked14 h14
  have h16 := advance checked15 h15
  have h17 := advance checked16 h16
  have h18 := advance checked17 h17
  have h19 := advance checked18 h18
  have h20 := advance checked19 h19
  have h21 := advance checked20 h20
  have h22 := advance checked21 h21
  have h23 := advance checked22 h22
  have h24 := advance checked23 h23
  have h25 := advance checked24 h24
  have h26 := advance checked25 h25
  have h27 := advance checked26 h26
  have h28 := advance checked27 h27
  have h29 := advance checked28 h28
  have h30 := advance checked29 h29
  have h31 := advance checked30 h30
  have h32 := advance checked31 h31
  have h33 := advance checked32 h32
  have h34 := advance checked33 h33
  have h35 := advance checked34 h34
  have h36 := advance checked35 h35
  have h37 := advance checked36 h36
  have h38 := advance checked37 h37
  have h39 := advance checked38 h38
  have h40 := advance checked39 h39
  have h41 := advance checked40 h40
  have h42 := advance checked41 h41
  have h43 := advance checked42 h42
  have h44 := advance checked43 h43
  have h45 := advance checked44 h44
  have h46 := advance checked45 h45
  have h47 := advance checked46 h46
  have h48 := advance checked47 h47
  have h49 := advance checked48 h48
  have h50 := advance checked49 h49
  have h51 := advance checked50 h50
  have h52 := advance checked51 h51
  have h53 := advance checked52 h52
  have h54 := advance checked53 h53
  have h55 := advance checked54 h54
  have h56 := advance checked55 h55
  have h57 := advance checked56 h56
  have h58 := advance checked57 h57
  have h59 := advance checked58 h58
  simpa [P,stack59] using h59

end TwoDonors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 := by
  refine ⟨40000, ?_⟩
  rintro n p a _ _ _ _ _ large _ _ _ _ ⟨C,R,packet,h23,least⟩
  exact (TwoDonors.eliminate_least (by omega) (by decide : 5<23) packet h23 least
    (fun T H initial => by
      have start : TwoDonors.siblingStart 23 = ⟨[5,23],4,144,115,23⟩ := by decide +kernel
      rw [start] at initial
      exact TwoDonors.sibling_forest_exclusion H initial)).elim
