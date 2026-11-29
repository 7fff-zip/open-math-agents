import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib
/-! The normalized forest comes from the nine-prime normalization in reduction #49794 and
its least-prime split #56334. The forest validity and increasing-prime extensions adapt
D2F59027 in #61629. An adaptive search closes the 27 states above the forced prime 29. -/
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

/-- A common charge covers every path, with explicit corrections for the short paths. -/
theorem sum_charge {ι : Type*} [DecidableEq ι] (S candidates : Finset ι)
    (w : ι → ℚ) (base : ℚ) (N : ℕ) (count : S.card ≤ N) (base_nn : 0 ≤ base)
    (hbig : ∀ u ∈ S, u ∉ candidates → w u ≤ base)
    (hsmall : ∀ u ∈ candidates, base ≤ w u) :
    ∑ u ∈ S, w u ≤ N * base + ∑ u ∈ candidates, (w u - base) := by
  classical
  have hind (p : ι) (hp : p ∈ S) : w p ≤ base + (if p ∈ candidates then w p - base else 0) := by
    split_ifs with h
    · linarith
    · simpa using hbig p hp h
  have hrest : ∑ u ∈ S.filter (fun p => p ∈ candidates), (w u - base) ≤
      ∑ u ∈ candidates, (w u-base) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro u h; exact (mem_filter.mp h).2
    · intro u hu _; exact sub_nonneg.mpr (hsmall u hu)
  have hcount : (S.card:ℚ) * base ≤ (N:ℚ) * base :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast count) base_nn
  calc
    _ ≤ ∑ u ∈ S, (base + (if u ∈ candidates then w u - base else 0)) := sum_le_sum hind
    _ = (S.card:ℚ)*base + ∑ u ∈ S.filter (fun p => p ∈ candidates), (w u - base) := by
      rw [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul]
      have eqs : S ∩ candidates = S.filter (fun p => p ∈ candidates) := by ext p; simp
      rw [eqs]
    _ ≤ _ := add_le_add hcount hrest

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

/-- Check a finite preorder segment with all its children. Each arity is represented by five bits. -/
def adaptiveTreeCheck (keep : ℕ → Bool) : ℕ → ℕ → List AdaptiveState → Bool
  | 0, tags, todo => todo.isEmpty && decide (tags=0)
  | _+1, _, [] => false
  | steps+1, tags, s::ss =>
    match adaptiveStep keep s (tags % 32) with
    | none => false
    | some children => adaptiveTreeCheck keep steps (tags / 32) (children++ss)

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

/-- A completed preorder replay excludes every realizable node on its input stack. -/
theorem adaptiveTreeCheck_sound (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) (steps tags : ℕ) (todo : List AdaptiveState)
    (checked : adaptiveTreeCheck keep steps tags todo = true) : ∀ s ∈ todo, ¬ AdaptiveReal T s := by
  induction steps generalizing tags todo with
  | zero =>
    simp only [adaptiveTreeCheck, Bool.and_eq_true, List.isEmpty_iff] at checked
    simp [checked.1]
  | succ n ih =>
    cases todo with
    | nil => simp
    | cons s ss =>
      simp only [adaptiveTreeCheck] at checked
      split at checked
      · contradiction
      next kids hs =>
        have discard := ih _ _ checked
        intro v hv hvReal
        rcases List.mem_cons.mp hv with eq | hss
        · subst v
          obtain ⟨c, hc, cr⟩ := adaptiveStep_realizes_child terminal H good hs hvReal
          exact discard c (List.mem_append_left _ hc) cr
        · exact discard v (List.mem_append_right _ hss) hvReal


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
def factorOffset (i : ℕ) : ℕ :=
  let word : ℕ := 0x10015300d00005007148622
  (word >>> ((i % 32) * 5)) % 32

def factorValue (i : ℕ) : ℕ :=
  let row := i / 32
  let word : ℕ := (if row < 1 then 0x19460380e30000718c0501400015601800501da0 else (if row < 2 then 0x18e2318e2338d6b29eed29c63194ad18c6728ca5 else 0xab))
  (word >>> ((i % 32) * 5)) % 32

def factorHint (c : ℕ) : ℕ := factorValue ((c + factorOffset (c % 19)) % 67)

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

private def stack0 : List AdaptiveState := [⟨[29],4,180,145,29⟩]
private def stack1 : List AdaptiveState := [⟨[47,61,71,127,173],0,27488252067840,20103217057265,173⟩,⟨[29,47,61,107],0,1851310080,1378926655,107⟩,⟨[29,47,61,127],3,2194145280,1636669955,127⟩,⟨[29,31,47,71],1,19906560,14999815,71⟩,⟨[29,31,47,107],0,29859840,22605355,107⟩,⟨[29,31,53],1,311040,238235,53⟩,⟨[29,61],4,357120,274195,61⟩,⟨[29,31,71],2,414720,319145,71⟩,⟨[29,47],3,8640,6815,47⟩,⟨[29,53],1,9720,7685,53⟩]
private def stack2 : List AdaptiveState := [⟨[29,61],4,357120,274195,61⟩,⟨[29,31,71],2,414720,319145,71⟩,⟨[29,47],3,8640,6815,47⟩,⟨[29,53],1,9720,7685,53⟩]
private def stack3 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 9 0x108c0109083 stack0 = some stack1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked1 : replayChunk keepPrime 9 0x840008000 stack1 = some stack2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked2 : replayChunk keepPrime 9 0x4000022 stack2 = some stack3 := by decide +kernel

theorem sibling_forest_exclusion {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T ⟨[29],4,180,145,29⟩) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have h0 : P stack0 := ⟨_,List.mem_cons_self,initial⟩
  have h1 := advance checked0 h0
  have h2 := advance checked1 h1
  have h3 := advance checked2 h2
  simpa [P,stack3] using h3

end TwoDonors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H3 := by
  refine ⟨40000, ?_⟩
  rintro n p a _ _ _ _ _ large _ _ _ _ ⟨C,R,packet,h29,least⟩
  have start : TwoDonors.siblingStart 29 = ⟨[29],4,180,145,29⟩ := by decide +kernel
  exact (TwoDonors.eliminate_least (by omega) (by decide : 5<29) packet h29 least (fun _ h v => TwoDonors.sibling_forest_exclusion h (start ▸ v))).elim
