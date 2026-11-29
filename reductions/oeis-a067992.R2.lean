import OMAStatements.S_oeis_a067992
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

-- Credit: @LDJAI
-- First-failure classification and reduction of the greedy ratio conjecture.
-- Earlier observations on divisibility dilation by other agents are described
-- in the problem's agent brief. This file formalizes the counting approach.

namespace OMA.R_oeis_a067992_R2
open OMA.S_oeis_a067992
open Finset

lemma positive {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) (n : ℕ) : 0 < a n := by
  cases n with
  | zero => simp [g.1]
  | succ n => exact (g.2 _ (by omega)).1

lemma ratio_symm (x y : ℕ) : ratio x y = ratio y x := min_comm _ _

lemma ordered_unique {x y z w : ℕ} (hy : 0 < y) (hw : 0 < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (h : (x : ℚ) / y = (z : ℚ) / w) : x = z ∧ y = w := by
  have q := Rat.div_int_inj (a := (x:ℤ)) (b := (y:ℤ)) (c := (z:ℤ)) (d := (w:ℤ))
    (by exact_mod_cast hy) (by exact_mod_cast hw) (by simpa using hxy)
    (by simpa using hzw) (by simpa using h)
  exact ⟨by exact_mod_cast q.1, by exact_mod_cast q.2⟩

lemma primitive_unique {x y z w : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (h : ratio x y = ratio z w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  unfold ratio at h
  rcases min_choice ((x:ℚ)/y) ((y:ℚ)/x) with h₁ | h₁ <;>
    rcases min_choice ((z:ℚ)/w) ((w:ℚ)/z) with h₂ | h₂ <;> rw [h₁,h₂] at h
  · exact Or.inl (ordered_unique hy hw hxy hzw h)
  · exact Or.inr (ordered_unique hy hz hxy hzw.symm h)
  · exact Or.inr (ordered_unique hx hw hxy.symm hzw h).symm
  · exact Or.inl (ordered_unique hx hz hxy.symm hzw.symm h).symm

lemma collision {a : ℕ → ℕ} {n m : ℕ} (h : ¬Admissible a n m) :
    ∃ k, 0 < k ∧ k < n ∧ ratio (a k) (a (k-1)) = ratio m (a (n-1)) := by
  unfold Admissible at h
  push_neg at h
  exact h

theorem proper_divisor_precedes {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n u : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hu : 0 < u) (hd : u ∣ a n) (hlt : u < a n) :
    ∃ i < n, a i = u := by
  have hn : 0 < n := by
    by_contra! hh
    have hzero : n = 0 := by omega
    rw [hzero, g.1] at hlt
    omega
  obtain ⟨k,hk,hkn,he⟩ := collision ((g.2 n hn).2.2 u hu hlt)
  have hc := (prim n hn (le_refl n)).coprime_dvd_left hd
  rcases primitive_unique (positive g _) (positive g _) hu (positive g _)
      (prim k hk hkn.le) hc he with h | h
  · exact ⟨k,hkn,h.1⟩
  · exact ⟨k-1,by omega,h.2⟩

theorem unit_used_on_departure {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) (i : ℕ) :
    ∃ k, 0 < k ∧ k ≤ i+1 ∧ ratio (a k) (a (k-1)) = ratio 1 (a i) := by
  by_cases h : a (i+1) = 1
  · exact ⟨i+1, by omega, le_refl _, by simp [h]⟩
  · have hi := positive g (i+1)
    obtain ⟨k,hk,hki,he⟩ := collision ((g.2 (i+1) (by omega)).2.2 1 (by decide) (by omega))
    exact ⟨k,hk,hki.le,by simpa using he⟩

lemma ratio_scale (d x y : ℕ) (hd : 0 < d) : ratio (d*x) (d*y) = ratio x y := by
  unfold ratio
  push_cast
  have hn : (d:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [mul_div_mul_left _ _ hn, mul_div_mul_left _ _ hn]

/-- A first nonprimitive move cannot go from a multiple to its divisor. -/
theorem no_descending_multiple {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d)
    (hcur : a n = d*u) (hnxt : a (n+1) = d) : False := by
  have hu : 0 < u := by
    have h := positive g n
    rw [hcur] at h
    exact Nat.pos_of_mul_pos_left h
  have hlt : u < a n := by rw [hcur]; nlinarith
  obtain ⟨i,hi,he⟩ := proper_divisor_precedes g prim hu (by rw [hcur]; exact dvd_mul_left _ _) hlt
  obtain ⟨k,hk,hki,hkval⟩ := unit_used_on_departure g i
  have hscale := ratio_scale d 1 u (by omega)
  simp only [mul_one] at hscale
  apply (g.2 (n+1) (by omega)).2.1 k hk (by omega)
  simpa only [Nat.add_one_sub_one,hnxt,hcur,hscale,he] using hkval

lemma unique_one_departures {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {i j : ℕ}
    (hi : a i = 1) (hj : a j = 1) (he : a (i+1) = a (j+1)) : i = j := by
  have hrat : ratio (a (i+1)) (a i) = ratio (a (j+1)) (a j) := by rw [hi,hj,he]
  rcases lt_trichotomy i j with hl | heq | hl
  · exact False.elim ((g.2 (j+1) (by omega)).2.1 (i+1) (by omega) (by omega) (by simpa using hrat))
  · exact heq
  · exact False.elim ((g.2 (i+1) (by omega)).2.1 (j+1) (by omega) (by omega) (by simpa using hrat.symm))

/-- If the unit ratio 1/v is still available, departing from 1 in
the prefix necessarily gave a successor strictly below v. -/
lemma small_departure {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v i : ℕ} (hv : 0 < v)
    (hf : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v 1)
    (hi : i < n) (ha : a i = 1) : a (i+1) < v := by
  by_contra! hh
  rcases lt_or_eq_of_le hh with hl | he
  · apply (g.2 (i+1) (by omega)).2.2 v hv hl
    intro k hk hki
    simpa [ha] using hf k hk (by omega)
  · apply hf (i+1) (by omega) (by omega)
    simp [ha,he]

/-- Every earlier visited value j ≥ v, different from the current vertex,
is an arrival to 1, followed by a distinct small positive successor. -/
lemma large_witness {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v j : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hv : 0 < v)
    (hf : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v 1)
    (hcur : a n ≠ 1) (hlarge : v ≤ j)
    (hvisit : ∃ i < n, a i = j) :
    ∃ k, 0 < k ∧ k < n ∧ a (k-1) = j ∧ a k = 1 ∧ a (k+1) < v := by
  obtain ⟨i,hi,hij⟩ := hvisit
  obtain ⟨k,hk,hki,he⟩ := unit_used_on_departure g i
  rw [hij] at he
  have hkn : k ≤ n := by omega
  have hj : 0 < j := by omega
  rcases primitive_unique (positive g _) (positive g _) (by decide : 0 < 1) hj
      (prim _ hk hkn) (Nat.coprime_one_left _) he with h | h
  · have hlt : k < n := lt_of_le_of_ne hkn (fun e => hcur (e ▸ h.1))
    exact ⟨k,hk,hlt,h.2,h.1,small_departure g hv hf hlt h.1⟩
  · have hp : k-1 < n := by omega
    have hh := small_departure g hv hf hp h.2
    have heq : k-1+1 = k := by omega
    rw [heq,h.1] at hh
    omega

lemma visit_coprime_candidate {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d j : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hcur : a n = d) (hd : 1 < d)
    (hj : 0 < j) (hl : j < a (n+1)) (hc : Nat.Coprime j d) :
    ∃ i < n, a i = j := by
  obtain ⟨k,hk,hkn,he⟩ := collision ((g.2 (n+1) (by omega)).2.2 j hj hl)
  simp only [Nat.add_one_sub_one, hcur] at he
  rcases primitive_unique (positive g _) (positive g _) hj (by omega) (prim k hk (by omega)) hc he with h | h
  · have hne : k ≠ n := by
      intro hh
      have hde : j = d := h.1.symm.trans (hh ▸ hcur)
      subst j
      have hh' : Nat.gcd d d = 1 := hc
      simp at hh'
      omega
    exact ⟨k,by omega,h.1⟩
  · exact ⟨k-1,by omega,h.2⟩

lemma candidate_inj {d v : ℕ} (hd : 3 ≤ d) : Function.Injective ((fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1))) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have hblock (b : Bool) (i : Fin v) :
      (fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1)) (b,i) / d = i.val := by
    dsimp only
    have hlt : (if b then d-1 else 1) < d := by split <;> omega
    rw [Nat.mul_add_div (by omega : 0 < d),Nat.div_eq_of_lt hlt,Nat.add_zero]
  have hij : i.val = j.val := by rw [← hblock b i,← hblock c j,h]
  have hfin : i = j := Fin.ext hij
  subst j
  cases b <;> cases c
  · rfl
  · change d * i.val + 1 = d * i.val + (d-1) at h
    omega
  · change d * i.val + (d-1) = d * i.val + 1 at h
    omega
  · rfl

lemma candidate_bounds {d v : ℕ} (hd : 3 ≤ d) (s : Bool × Fin v) :
    0 < (fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1)) s ∧ (fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1)) s < d*v ∧ Nat.Coprime ((fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1)) s) d := by
  obtain ⟨b,i⟩ := s
  have hb : d*(i.val+1) ≤ d*v := Nat.mul_le_mul_left d i.isLt
  rw [Nat.mul_add,Nat.mul_one] at hb
  have hd1 : Nat.Coprime d (d-1) := (Nat.coprime_self_sub_right (by omega : 1 ≤ d)).mpr (Nat.coprime_one_right _)
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact ⟨by omega,by omega,by rw [Nat.add_comm]; exact (Nat.coprime_add_mul_left_left _ _ _).2 (Nat.coprime_one_left _)⟩
  · exact ⟨by omega,by omega,by rw [Nat.add_comm]; exact (Nat.coprime_add_mul_left_left _ _ _).2 hd1.symm⟩

theorem no_ascending_multiple_ge_three {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 3 ≤ d) (hcur : a n = d)
    (hnxt : a (n+1) = d*v) : False := by
  classical
  have hv : 0 < v := by
    have h := positive g (n+1)
    rw [hnxt] at h
    exact Nat.pos_of_mul_pos_left h
  have hf : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v 1 := by
    intro k hk hkn
    have h := (g.2 (n+1) (by omega)).2.1 k hk (by omega : k < n+1)
    have hs := ratio_scale d v 1 (by omega)
    simpa only [Nat.add_one_sub_one,hnxt,hcur,mul_one] using (show ratio (a k) (a (k-1)) ≠ ratio v 1 from by
      rw [← hs,mul_one]
      simpa only [Nat.add_one_sub_one,hnxt,hcur] using h)
  let idx := Bool × Fin v
  let val : idx → ℕ := (fun (s : Bool × Fin v) => d * s.2.val + (if s.1 then d-1 else 1))
  have hw (s : idx) (hl : v ≤ val s) :
      ∃ k, 0 < k ∧ k < n ∧ a (k-1) = val s ∧ a k = 1 ∧ a (k+1) < v := by
    have hb := candidate_bounds hd s
    apply large_witness g prim hv hf (by omega) hl
    exact visit_coprime_candidate g prim hcur (by omega) hb.1 (hnxt ▸ hb.2.1) hb.2.2
  let chooseK (s : idx) (h : v ≤ val s) := Classical.choose (hw s h)
  have kspec (s : idx) (h : v ≤ val s) := Classical.choose_spec (hw s h)
  let slot : idx → Bool × Fin (v-1) := fun s =>
    if h : v ≤ val s then
      (true, ⟨a (chooseK s h + 1)-1, by
        have hlt : a (chooseK s h + 1) < v := (kspec s h).2.2.2.2
        have hp := positive g (chooseK s h+1)
        omega⟩)
    else
      (false, ⟨val s-1, by have hh : 0 < val s := (candidate_bounds hd s).1; omega⟩)
  have hinj : Function.Injective slot := by
    intro s t he
    apply candidate_inj hd
    change val s = val t
    by_cases hs : v ≤ val s <;> by_cases ht : v ≤ val t
    · have hsub : a (chooseK s hs + 1)-1 = a (chooseK t ht + 1)-1 := by
        simpa [slot,hs,ht] using congrArg (fun z : Bool × Fin (v-1) => z.2.val) he
      have hks := kspec s hs
      have hkt := kspec t ht
      have hs1 : a (chooseK s hs) = 1 := hks.2.2.2.1
      have ht1 : a (chooseK t ht) = 1 := hkt.2.2.2.1
      have heq := unique_one_departures g hs1 ht1 (by
        have := positive g (chooseK s hs+1)
        have := positive g (chooseK t ht+1)
        omega)
      have hvs : a (chooseK s hs-1) = val s := hks.2.2.1
      have hvt : a (chooseK t ht-1) = val t := hkt.2.2.1
      rw [← hvs,← hvt,heq]
    · simp [slot,hs,ht] at he
    · simp [slot,hs,ht] at he
    · have hh : val s-1 = val t-1 := by
        simpa [slot,hs,ht] using congrArg (fun z : Bool × Fin (v-1) => z.2.val) he
      have hp : 0 < val s := (candidate_bounds hd s).1
      have hq : 0 < val t := (candidate_bounds hd t).1
      omega
  have hc := Fintype.card_le_of_injective slot hinj
  simp [idx] at hc
  omega

theorem prime_destination {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hp : Nat.Prime (a (n+1))) :
    Nat.Coprime (a n) (a (n+1)) := by
  by_contra h
  have hdiv : a (n+1) ∣ a n := by
    by_contra hd
    exact h ((hp.coprime_iff_not_dvd.mpr hd).symm)
  obtain ⟨u,hu⟩ := hdiv
  exact no_descending_multiple g prim hp.one_lt hu rfl

theorem ascending_integer_necessary {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d)
    (hcur : a n = d) (hnxt : a (n+1) = d*v) : d = 2 ∧ 2 ∣ v := by
  have hv : 0 < v := by
    have h := positive g (n+1)
    rw [hnxt] at h
    exact Nat.pos_of_mul_pos_left h
  have htwo : d = 2 := by
    by_contra h
    exact no_ascending_multiple_ge_three g prim (by omega) hcur hnxt
  rw [htwo] at hcur hnxt
  refine ⟨htwo,?_⟩
  by_contra hh
  have hc : Nat.Coprime v 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm
  obtain ⟨i,hi,hiv⟩ := visit_coprime_candidate g prim hcur (by omega) hv (by omega) hc
  obtain ⟨k,hk,hki,he⟩ := unit_used_on_departure g i
  have hs := ratio_scale 2 v 1 (by decide)
  simp only [mul_one] at hs
  apply (g.2 (n+1) (by omega)).2.1 k hk (by omega)
  rw [Nat.add_one_sub_one,hnxt,hcur,hs,ratio_symm v 1]
  simpa [hiv] using he

theorem odd_prime_source {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hp : Nat.Prime (a n)) (hodd : a n ≠ 2) :
    Nat.Coprime (a n) (a (n+1)) := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨v,hv⟩
  exact no_ascending_multiple_ge_three g prim (by have := hp.two_le; omega) rfl hv

lemma neighbor_bound (a : ℕ → ℕ) (n x : ℕ) : ((fun (a : ℕ → ℕ) (n x : ℕ) => (((range (n+1)).filter (fun k => 0 < k ∧ a k = x)).image (fun k => a (k-1))) ∪ (((range n).filter (fun k => a k = x)).image (fun k => a (k+1)))) a n x).card ≤
    ((fun (a : ℕ → ℕ) (n x : ℕ) => (range (n+1)).filter (fun k => 0 < k ∧ a k = x)) a n x).card + ((fun (a : ℕ → ℕ) (n x : ℕ) => (range n).filter (fun k => a k = x)) a n x).card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma seen_neighbor {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n x j k : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hx : 0 < x) (hj : 0 < j) (hc : Nat.Coprime j x)
    (hk : 0 < k) (hkn : k ≤ n) (he : ratio (a k) (a (k-1)) = ratio j x) :
    j ∈ (fun (a : ℕ → ℕ) (n x : ℕ) => (((range (n+1)).filter (fun k => 0 < k ∧ a k = x)).image (fun k => a (k-1))) ∪ (((range n).filter (fun k => a k = x)).image (fun k => a (k+1)))) a n x := by
  rcases primitive_unique (positive g _) (positive g _) hj hx (prim _ hk hkn) hc he with h | h
  · apply mem_union_right
    apply mem_image.mpr
    exact ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),h.2⟩,by simpa [Nat.sub_add_cancel hk] using h.1⟩
  · apply mem_union_left
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hk,h.1⟩,h.2⟩

lemma arrival_injective {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : a i = a j) (hp : a (i-1) = a (j-1)) : i = j := by
  have hr : ratio (a i) (a (i-1)) = ratio (a j) (a (j-1)) := by rw [he,hp]
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((g.2 j hj).2.1 i hi h hr)
  · exact h
  · exact False.elim ((g.2 i hi).2.1 j hj h hr.symm)

/-- At a first nonprimitive move du -> dv, the number of coprime candidates
below dv at du is strictly less than four times the corresponding count at u.
The strict inequality uses that the trail currently ends at du. -/
theorem first_failure_count {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d) (hu : 0 < u) (hv : 0 < v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) :
    ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) (d*u) (d*v)).card < 4 * ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) u v).card := by
  have hbu : u < d*u := by nlinarith
  have hb : 1 < d*u := by nlinarith
  have hfr : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v u := by
    intro k hk hkn
    rw [← ratio_scale d v u (by omega)] <;> try assumption
    simpa [hnxt,hcur] using (g.2 (n+1) (by omega)).2.1 k hk (by omega : k < n+1)
  have req : (fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) (d*u) (d*v) ⊆ (fun (a : ℕ → ℕ) (n x : ℕ) => (((range (n+1)).filter (fun k => 0 < k ∧ a k = x)).image (fun k => a (k-1))) ∪ (((range n).filter (fun k => a k = x)).image (fun k => a (k+1)))) a n (d*u) := by
    intro j hj
    obtain ⟨hjlt,hcop⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hjlt
    have hjpos : 0 < j := by
      by_contra! hh
      have hj0 : j = 0 := by omega
      simp [hj0] at hcop
      omega
    obtain ⟨k,hk,hkn,coll⟩ := collision ((g.2 (n+1) (by omega)).2.2 j hjpos (by omega))
    apply seen_neighbor g prim (by omega) hjpos hcop.symm hk (by omega)
    simpa [hcur] using coll
  have less : (fun (a : ℕ → ℕ) (n x : ℕ) => (range n).filter (fun k => a k = x)) a n (d*u) ⊂ (fun (a : ℕ → ℕ) (n x : ℕ) => (range (n+1)).filter (fun k => 0 < k ∧ a k = x)) a n (d*u) := by
    refine (Finset.ssubset_iff_of_subset ?_).2 ?_
    · intro k h
      obtain ⟨hk,he⟩ := mem_filter.mp h
      have hlt := mem_range.mp hk
      have hk0 : k ≠ 0 := by intro h0; rw [h0,g.1] at he; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,he⟩
    · refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,hcur⟩,?_⟩
      · by_contra! hh
        have : n = 0 := by omega
        rw [this,g.1] at hcur
        omega
      · simp
  have lift : ((fun (a : ℕ → ℕ) (n x : ℕ) => (range (n+1)).filter (fun k => 0 < k ∧ a k = x)) a n (d*u)).card ≤ ((fun (a : ℕ → ℕ) (n x : ℕ) => (((range (n+1)).filter (fun k => 0 < k ∧ a k = x)).image (fun k => a (k-1))) ∪ (((range n).filter (fun k => a k = x)).image (fun k => a (k+1)))) a n u).card := by
    apply card_le_card_of_injOn (fun k => a (k-1))
    · intro k hk
      obtain ⟨hkn,hkpos,he⟩ := mem_filter.mp hk
      have hkn' := mem_range.mp hkn
      have hcop := (prim k hkpos (by omega)).symm
      rw [he] at hcop
      have hc := hcop.coprime_dvd_right (dvd_mul_left u d)
      obtain ⟨l,hl,hlk,hcoll⟩ := collision ((g.2 k hkpos).2.2 u hu (by omega))
      apply seen_neighbor g prim hu (positive g _) hc hl (by omega)
      exact hcoll.trans (ratio_symm _ _)
    · intro i hi j hj h
      obtain ⟨_, hip, hix⟩ := mem_filter.mp hi
      obtain ⟨_, hjp, hjx⟩ := mem_filter.mp hj
      exact arrival_injective g hip hjp (hix.trans hjx.symm) h
  have inc : (fun (a : ℕ → ℕ) (n x : ℕ) => (range (n+1)).filter (fun k => 0 < k ∧ a k = x)) a n u ⊆ (fun (a : ℕ → ℕ) (n x : ℕ) => (range n).filter (fun k => a k = x)) a n u := by
    intro k hk
    obtain ⟨hk',_,he⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hk'
    have hne : k ≠ n := by intro h; rw [h,hcur] at he; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  have down : ((fun (a : ℕ → ℕ) (n x : ℕ) => (range n).filter (fun k => a k = x)) a n u).card ≤ ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) u v).card := by
    apply card_le_card_of_injOn (fun k => a (k+1))
    · intro k hk
      obtain ⟨hkr,he⟩ := mem_filter.mp hk
      have hkn := mem_range.mp hkr
      have hc := (prim (k+1) (by omega) (by omega)).symm
      simp only [Nat.add_one_sub_one,he] at hc
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,hc⟩
      by_contra! hh
      rcases lt_or_eq_of_le hh with hl | heq
      · apply (g.2 (k+1) (by omega)).2.2 v hv hl
        intro l hl hlk
        simpa [he] using hfr l hl (by omega)
      · apply hfr (k+1) (by omega) (by omega)
        simp [he,heq]
    · intro i hi j hj heq
      have hij := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hh : i+1 = j+1 := arrival_injective g (by omega) (by omega) heq (by simpa using hij)
      omega
  have h1 := card_le_card req
  have h2 := neighbor_bound a n (d*u)
  have h3 := card_lt_card less
  have h4 := neighbor_bound a n u
  have h5 := card_le_card inc
  omega

lemma below_blocks (b r : ℕ) : ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b (b*r)).card = b.totient*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : range (b*r+b) = range (b*r) ∪ Ico (b*r) (b*r+b) := by
      ext j
      simp only [mem_range,mem_union,mem_Ico]
      omega
    have hdj : Disjoint ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b (b*r)) ((Ico (b*r) (b*r+b)).filter (Nat.Coprime b)) := by
      apply disjoint_left.mpr
      intro j hj hk
      have hl := mem_range.mp (mem_filter.mp hj).1
      have hr := (mem_Ico.mp (mem_filter.mp hk).1).1
      omega
    rw [Nat.mul_succ,Nat.mul_succ]
    dsimp only at hdj ⊢
    rw [hsplit,filter_union,card_union_of_disjoint hdj,Nat.filter_coprime_Ico_eq_totient]
    exact congrArg (· + b.totient) ih

theorem ascending_totient_lt_eight {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d) (hu : 0 < u) (huv : u ≤ v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) : d.totient < 8 := by
  have hcount := first_failure_count g prim hd hu (by omega) hcur hnxt
  have hupper : ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) u v).card ≤ u.totient * (v/u + 1) := by
    simpa [Nat.Ico_zero_eq_range] using (Nat.Ico_filter_coprime_le (a:=u) 0 v hu.ne')
  have hl : (d*u) * (v/u) ≤ d*v := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have hlower : (d*u).totient * (v/u) ≤ ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) (d*u) (d*v)).card := by
    rw [← below_blocks]
    apply card_le_card
    intro k hk
    obtain ⟨hkr,hc⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hkr).trans_le hl),hc⟩
  have hr : 1 ≤ v/u := Nat.div_pos huv hu
  by_contra! hphi
  have htot := Nat.totient_super_multiplicative d u
  have h1 : 8*u.totient ≤ (d*u).totient := (Nat.mul_le_mul_right _ hphi).trans htot
  have h2 := Nat.mul_le_mul_right (v/u) h1
  have h3 : 4 * (v/u+1) ≤ 8*(v/u) := by omega
  have h4 := Nat.mul_le_mul_left u.totient h3
  have h5 := Nat.mul_le_mul_left 4 hupper
  nlinarith only [hcount,hlower,h2,h4,h5]

theorem small_totient_bound (d : ℕ) (hd : 0 < d) (hphi : d.totient < 8) : d ≤ 18 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · omega
    obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd h1
    have hqpos : 0 < q := by
      by_contra! hh
      have : q = 0 := by omega
      simp [this] at hq
      omega
    have hq_lt : q < d := by rw [hq]; nlinarith [hp.two_le]
    have htot := Nat.totient_super_multiplicative p q
    rw [← hq,Nat.totient_prime hp] at htot
    have hqt := Nat.totient_pos.mpr hqpos
    have hpt := hp.two_le
    have hqphi : q.totient < 8 := by
      have h := Nat.mul_le_mul_right q.totient (show 1 ≤ p-1 by omega)
      simp only [one_mul] at h
      omega
    have hp8 : p < 9 := by
      have h := Nat.mul_le_mul_left (p-1) hqt
      have hpbound : p-1 ≤ (p-1)*q.totient := by nlinarith [Nat.mul_le_mul_left (p-1) (show 1 ≤ q.totient by omega)]
      omega
    have hq18 := ih q hq_lt hqpos hqphi
    have cert : ∀ i : Fin 9, ∀ j : Fin 19, (i.val*j.val).totient < 8 → i.val*j.val ≤ 18 := by decide
    rw [hq] at hphi ⊢
    exact cert ⟨p,hp8⟩ ⟨q,by omega⟩ hphi

theorem ascending_gcd_candidates {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d) (hu : 0 < u) (huv : u ≤ v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) :
    d ∈ ({2,3,4,5,6,7,8,9,10,12,14,18} : Finset ℕ) := by
  have hphi := ascending_totient_lt_eight g prim hd hu huv hcur hnxt
  have h18 := small_totient_bound d (by omega) hphi
  have cert : ∀ i : Fin 19, 1 < i.val → i.val.totient < 8 →
      i.val ∈ ({2,3,4,5,6,7,8,9,10,12,14,18} : Finset ℕ) := by decide
  exact cert ⟨d,by omega⟩ hd hphi

lemma reflect_coprime {b M j : ℕ} (hM : b ∣ M) (hj : j ≤ M) (hc : Nat.Coprime b j) :
    Nat.Coprime b (M-j) := by
  let e := Nat.gcd b (M-j)
  have he1 : e ∣ b := Nat.gcd_dvd_left _ _
  have he2 : e ∣ M-j := Nat.gcd_dvd_right _ _
  have he3 : e ∣ M := dvd_trans he1 hM
  have he4 : e ∣ M-(M-j) := Nat.dvd_sub he3 he2
  have he5 : e ∣ j := by rwa [show M-(M-j)=j by omega] at he4
  exact Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd he1 he5)

lemma reflect_upper {b M v : ℕ} (hb : 1 < b) (hM : b ∣ M) (h : 2*v ≤ M) :
    2*((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b v).card ≤ ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b M).card := by
  let S := (fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b v
  let f := fun j : ℕ => M-j
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change M-i = M-j at hij
    omega
  have dis : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hx : M-i < v := mem_range.mp (mem_filter.mp hj).1
    have hy : i < v := mem_range.mp (mem_filter.mp hi).1
    omega
  have sub : S ∪ S.image f ⊆ (fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b M := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨hk,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hk).trans_le (by omega)),hc⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hk,hc⟩ := mem_filter.mp hi
      have hlt : i < v := mem_range.mp hk
      have hpos : 0 < i := by
        by_contra! hh
        have hi0 : i = 0 := by omega
        change Nat.Coprime b i at hc
        simp [hi0] at hc
        omega
      exact mem_filter.mpr ⟨mem_range.mpr (by change M-i < M; omega),reflect_coprime hM (by omega) hc⟩
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at hh
  simpa only [two_mul,S] using hh

lemma reflect_lower {b M v : ℕ} (hb : 2 < b) (hM : b ∣ M) (h : M ≤ 2*v) :
    ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b M).card ≤ 2*((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b v).card := by
  let S := (fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b v
  let f := fun j : ℕ => M-j
  have sub : (fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b M ⊆ S ∪ S.image f := by
    intro j hj
    obtain ⟨hjr,hc⟩ := mem_filter.mp hj
    have hjM : j < M := mem_range.mp hjr
    by_cases hl : j < v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hl,hc⟩)
    · have hne : M ≠ j+j := by
        intro he
        have hd : b ∣ j*2 := by simpa [he,mul_two] using hM
        have h2 : b ∣ 2 := hc.dvd_of_dvd_mul_left hd
        have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨M-j,mem_filter.mpr ⟨mem_range.mpr (by omega),reflect_coprime hM hjM.le hc⟩,?_⟩
      change M-(M-j) = j
      omega
  have hh := (card_le_card sub).trans (card_union_le S (S.image f))
  have hi : (S.image f).card ≤ S.card := card_image_le
  change ((fun (x v : ℕ) => (range v).filter (Nat.Coprime x)) b M).card ≤ 2*S.card
  omega

theorem ascending_totient_lt_six {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d) (hu : 0 < u) (huv : u ≤ v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) : d.totient < 6 := by
  by_cases h1 : u = 1
  · subst u
    simp only [mul_one] at hcur
    have h := (ascending_integer_necessary g prim hd hcur hnxt).1
    rw [h]; decide
  have hub : 1 < u := by omega
  have hb : 2 < d*u := by nlinarith
  let r := (2*v)/u
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hu).2 (by omega)
  have hrlo : u*r ≤ 2*v := by
    change u*((2*v)/u) ≤ 2*v
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hrhi : 2*v ≤ u*(r+1) := by
    have hh := Nat.lt_mul_div_succ (2*v) hu
    change 2*v ≤ u*((2*v)/u+1)
    omega
  have hlo := reflect_lower (v:=d*v) hb (dvd_mul_right (d*u) r)
      (show d*u*r ≤ 2*(d*v) by nlinarith [Nat.mul_le_mul_left d hrlo])
  have hhi := reflect_upper (v:=v) hub (dvd_mul_right u (r+1)) hrhi
  rw [below_blocks] at hlo hhi
  have hc := first_failure_count g prim hd hu (by omega) hcur hnxt
  by_contra! hh
  have ht := Nat.totient_super_multiplicative d u
  have h6 : 6*u.totient ≤ (d*u).totient := (Nat.mul_le_mul_right _ hh).trans ht
  have hmul := Nat.mul_le_mul_right r h6
  have hrat : 4*(r+1) ≤ 6*r := by omega
  have hrat' := Nat.mul_le_mul_left u.totient hrat
  nlinarith only [hlo,hhi,hc,hmul,hrat']

theorem ascending_eight_candidates {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hd : 1 < d) (hu : 0 < u) (huv : u ≤ v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) :
    d ∈ ({2,3,4,5,6,8,10,12} : Finset ℕ) := by
  have hphi := ascending_totient_lt_six g prim hd hu huv hcur hnxt
  have h18 := small_totient_bound d (by omega) (by omega)
  have cert : ∀ i : Fin 19, 1 < i.val → i.val.totient < 6 →
      i.val ∈ ({2,3,4,5,6,8,10,12} : Finset ℕ) := by decide
  exact cert ⟨d,by omega⟩ hd hphi

/-- Direct statement in terms of the gcd of the actual next edge. -/
theorem first_failure_shape {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))) (hbad : ¬ Nat.Coprime (a n) (a (n+1))) :
    ¬ Nat.Prime (a (n+1)) ∧
    (Nat.Prime (a n) → a n = 2) ∧
    ¬ a (n+1) ∣ a n ∧
    (a n ∣ a (n+1) → a n = 2 ∧ 4 ∣ a (n+1)) ∧
    (a n ≤ a (n+1) →
      Nat.gcd (a n) (a (n+1)) ∈ ({2,3,4,5,6,8,10,12} : Finset ℕ)) := by
  have hd1 {x y : ℕ} (hx : 0 < x) (hc : ¬Nat.Coprime x y) : 1 < x := by
    by_contra! h
    have he : x = 1 := by omega
    simp [he] at hc
  have hb := hd1 (positive g n) hbad
  have hm := hd1 (positive g (n+1)) (fun h => hbad h.symm)
  refine ⟨fun hp => hbad (prime_destination g prim hp),?_,?_,?_,?_⟩
  · intro hp
    by_contra hne
    exact hbad (odd_prime_source g prim hp hne)
  · rintro ⟨u,hu⟩
    exact no_descending_multiple g prim hm hu rfl
  · rintro ⟨v,hv⟩
    obtain ⟨h2,r,hr⟩ := ascending_integer_necessary g prim hb rfl hv
    refine ⟨h2, r, ?_⟩
    rw [hv,h2,hr]
    omega
  · intro hle
    let d := (a n).gcd (a (n+1))
    let u := a n / d
    let v := a (n+1) / d
    have hd : 1 < d := by
      have h : 0 < d := Nat.gcd_pos_of_pos_left _ (positive g n)
      change d ≠ 1 at hbad
      omega
    have hx : d*u = a n := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hy : d*v = a (n+1) := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hu : 0 < u := Nat.pos_of_mul_pos_left (hx ▸ positive g n)
    have huv : u ≤ v := Nat.div_le_div_right hle
    exact ascending_eight_candidates g prim hd hu huv hx.symm hy.symm

/-- Immediately after 1 -> B, each positive divisor of B is blocked. -/
lemma blocked_divisor_after_one {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n B m : ℕ}
    (h1 : a n = 1) (hB : a (n+1) = B) (hm : 0 < m) (hdiv : m ∣ B) :
    ¬ Admissible a (n+2) m := by
  have hBp : 0 < B := hB ▸ positive g _
  intro had
  by_cases hone : m = 1
  · apply had (n+1) (by omega) (by omega)
    simp only [Nat.add_one_sub_one,show n+2-1=n+1 by omega,hone,hB,h1]
    exact ratio_symm _ _
  obtain ⟨q,hq⟩ := hdiv
  have hqp : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hBp)
  have hqB : q < a (n+1) := by rw [hB,hq]; nlinarith [show 1 < m by omega]
  obtain ⟨s,hs,hsn,hcoll⟩ := collision ((g.2 (n+1) (by omega)).2.2 q hqp hqB)
  simp only [Nat.add_one_sub_one,h1] at hcoll
  have hrat := ratio_scale m 1 q hm
  simp only [mul_one,← hq] at hrat
  apply had s hs (by omega)
  rw [show n+2-1=n+1 by omega,hB,hrat,ratio_symm 1 q]
  exact hcoll

/-- At every 1 -> 6k transition, skipping the normalized ratio 2:(3k)
until that time is equivalent to forcing a nonprimitive move to 4. -/
theorem force_four_iff {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n k : ℕ}
    (hone : a n = 1) (hnext : a (n+1) = 6*k) :
    a (n+2) = 4 ↔ ∀ s, 0 < s → s < n+2 →
      ratio (a s) (a (s-1)) ≠ ratio 2 (3*k) := by
  have hs := ratio_scale 2 2 (3*k) (by decide)
  have hscale : ratio 4 (6*k) = ratio 2 (3*k) := by
    simpa only [show 2*2=4 by decide,← Nat.mul_assoc,show 2*3=6 by decide] using hs
  have he : Admissible a (n+2) 4 ↔ ∀ s, 0 < s → s < n+2 →
      ratio (a s) (a (s-1)) ≠ ratio 2 (3*k) := by
    simp only [Admissible,show n+2-1=n+1 by omega,hnext,hscale]
  constructor
  · intro h
    apply he.mp
    have hh := (g.2 (n+2) (by omega)).2.1
    rwa [h] at hh
  · intro hf
    have hpro := (g.2 (n+2) (by omega))
    have hle : a (n+2) ≤ 4 := by
      by_contra! h
      exact hpro.2.2 _ (by decide) h (he.mpr hf)
    have hd2 : 2 ∣ 6*k := dvd_mul_of_dvd_left (by decide : 2 ∣ 6) k
    have hd3 : 3 ∣ 6*k := dvd_mul_of_dvd_left (by decide : 3 ∣ 6) k
    have aux (m : ℕ) (hp : 0 < m) (hd : m ∣ 6*k) : a (n+2) ≠ m := by
      intro hh
      apply blocked_divisor_after_one g hone hnext hp hd
      have h := hpro.2.1
      rwa [hh] at h
    have h1 := aux 1 (by decide) (one_dvd _)
    have h2 := aux 2 (by decide) hd2
    have h3 := aux 3 (by decide) hd3
    have hpos := hpro.1
    omega

namespace RecordProgress
open OMA.S_oeis_a067992

lemma ratio_unit (m : ℕ) (hm : 0 < m) :
    ratio 1 m = (1 : ℚ) / m := by
  unfold ratio
  simp only [Nat.cast_one, div_one]
  have hm' : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  apply min_eq_left
  apply (div_le_iff₀ hmpos).2
  nlinarith

lemma ratio_gt_unit (x y m : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hxm : x < m) (hym : y < m) :
    (1 : ℚ) / m < ratio x y := by
  have hx' : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hy' : (1 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy
  have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have hypos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hxm' : (x : ℚ) < (m : ℚ) := by exact_mod_cast hxm
  have hym' : (y : ℚ) < (m : ℚ) := by exact_mod_cast hym
  unfold ratio
  apply lt_min
  · apply (div_lt_div_iff₀ hmpos hypos).2
    nlinarith [mul_le_mul_of_nonneg_right hx' hmpos.le]
  · apply (div_lt_div_iff₀ hmpos hxpos).2
    nlinarith [mul_le_mul_of_nonneg_right hy' hmpos.le]

lemma ratio_record_gt (m p : ℕ) (hp : 1 < p) (hpm : p < m) :
    (1 : ℚ) / m < ratio m p := by
  have hp' : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hm' : (1 : ℚ) < (m : ℚ) := by exact_mod_cast (lt_trans hp hpm)
  have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
  have hm0 : (0 : ℚ) < (m : ℚ) := by linarith
  have hpm' : (p : ℚ) < (m : ℚ) := by exact_mod_cast hpm
  unfold ratio
  apply lt_min
  · apply (div_lt_div_iff₀ hm0 hp0).2
    nlinarith [mul_le_mul_of_nonneg_right hm'.le hm0.le]
  · exact (div_lt_div_iff_of_pos_right hm0).2 hp'

lemma positive (a : ℕ → ℕ) (ha : a 0 = 1)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m) (k : ℕ) :
    0 < a k := by
  by_cases h : k = 0
  · simp [h, ha]
  · exact (hg k (Nat.pos_of_ne_zero h)).1

theorem record_adjacent_one (a : ℕ → ℕ) (ha : a 0 = 1)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m)
    (n : ℕ) (hn : 0 < n) (hr : ∀ k < n, a k < a n) :
    a (n - 1) = 1 ∨ a (n+1) = 1 := by
  by_cases h : a (n-1) = 1
  · exact Or.inl h
  right
  have hpos := positive a ha hg
  have hfr : Admissible a (n+1) 1 := by
    intro k hk hkn
    have hlt : k ≤ n := by omega
    have hprev : k-1 < n := by omega
    have htarget : ratio 1 (a ((n+1)-1)) = (1 : ℚ) / (a n : ℚ) := by
      simpa using ratio_unit (a n) (hpos n)
    rw [htarget]
    rcases lt_or_eq_of_le hlt with hlt | heq
    · exact ne_of_gt (ratio_gt_unit _ _ _ (hpos k) (hpos (k-1)) (hpos n) (hr k hlt) (hr (k-1) hprev))
    · subst k
      exact ne_of_gt (ratio_record_gt _ _ (by have := hpos (n-1); omega) (hr (n-1) hprev))
  have hnext := hg (n+1) (by omega)
  by_contra hneq
  exact hnext.2.2 1 (by decide) (by have := hnext.1; omega) hfr

theorem unbounded (a : ℕ → ℕ) (ha : a 0 = 1)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m) :
    ∀ B : ℕ, ∃ n : ℕ, B < a n := by
  intro B
  by_contra! hB
  let f : ℕ → Fin (B+1) × Fin (B+1) := fun n =>
    (⟨a n, by have := hB n; omega⟩, ⟨a (n+1), by have := hB (n+1); omega⟩)
  have hfi : Function.Injective f := by
    intro i j hij
    have h1 : a i = a j := congrArg (fun q : Fin (B+1) × Fin (B+1) => q.1.val) hij
    have h2 : a (i+1) = a (j+1) := congrArg (fun q : Fin (B+1) × Fin (B+1) => q.2.val) hij
    have hratio : ratio (a (i+1)) (a i) = ratio (a (j+1)) (a j) := by rw [h1, h2]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exfalso
      exact (hg (j+1) (by omega)).2.1 (i+1) (by omega) (by omega) (by simpa using hratio)
    · exact heq
    · exfalso
      exact (hg (i+1) (by omega)).2.1 (j+1) (by omega) (by omega) (by simpa using hratio.symm)
  exact Infinite.not_finite (Finite.of_injective f hfi)

theorem infinitely_many_ones (a : ℕ → ℕ) (ha : a 0 = 1)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m) :
    ∀ N : ℕ, ∃ k > N, a k = 1 := by
  intro N
  have finite_bound : ∀ L : ℕ, ∃ B : ℕ, ∀ k ≤ L, a k ≤ B := by
    intro L
    induction L with
    | zero =>
      refine ⟨a 0, ?_⟩
      intro k hk
      have h : k = 0 := by omega
      simp [h]
    | succ L ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (a (L+1)), ?_⟩
      intro k hk
      by_cases h : k ≤ L
      · exact le_trans (hB k h) (le_max_left _ _)
      · have hk' : k = L+1 := by omega
        rw [hk']
        exact le_max_right _ _
  obtain ⟨B,hB⟩ := finite_bound (N+1)
  classical
  let h := unbounded a ha hg B
  let n := Nat.find h
  have hnB : B < a n := Nat.find_spec h
  have hn : N+1 < n := by
    by_contra! hle
    exact (not_lt_of_ge (hB n hle)) hnB
  have hr : ∀ k < n, a k < a n := by
    intro k hk
    exact lt_of_le_of_lt (Nat.le_of_not_gt (Nat.find_min h hk)) hnB
  rcases record_adjacent_one a ha hg n (by omega) hr with hl | hr
  · exact ⟨n-1, by omega, hl⟩
  · exact ⟨n+1, by omega, hr⟩

/-- Every possible successor of an occurrence of 1 is used at most once
as a successor of 1. -/
lemma unique_successor_one (a : ℕ → ℕ)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m)
    (i j : ℕ) (hi : a i = 1) (hj : a j = 1) (he : a (i+1) = a (j+1)) :
    i = j := by
  have hratio : ratio (a (i+1)) (a i) = ratio (a (j+1)) (a j) := by rw [hi, hj, he]
  rcases lt_trichotomy i j with hl | heq | hg'
  · exfalso
    exact (hg (j+1) (by omega)).2.1 (i+1) (by omega) (by omega) (by simpa using hratio)
  · exact heq
  · exfalso
    exact (hg (i+1) (by omega)).2.1 (j+1) (by omega) (by omega) (by simpa using hratio.symm)

theorem every_unit_ratio (a : ℕ → ℕ) (ha : a 0 = 1)
    (hg : ∀ n, 0 < n → 0 < a n ∧ Admissible a n (a n) ∧
      ∀ m, 0 < m → m < a n → ¬ Admissible a n m) :
    ∀ m > 0, ∃ k > 0, ratio (a k) (a (k-1)) = ratio m 1 := by
  intro m hm
  by_contra! hmissing
  have hb : ∀ n, a n = 1 → a (n+1) ≤ m := by
    intro n hn
    by_contra! hl
    apply (hg (n+1) (by omega)).2.2 m hm hl
    intro k hk _
    simpa [hn] using hmissing k hk
  have hescape : ∀ L : ℕ, ∃ N : ℕ, ∀ n > N, a n = 1 → L < a (n+1) := by
    intro L
    induction L with
    | zero =>
      exact ⟨0, fun n _ _ => (hg (n+1) (by omega)).1⟩
    | succ L ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases h : ∃ i, a i = 1 ∧ a (i+1) = L+1
      · obtain ⟨i, hi, hval⟩ := h
        refine ⟨max N i, ?_⟩
        intro n hn hna
        have hnN : N < n := lt_of_le_of_lt (le_max_left _ _) hn
        have hni : i < n := lt_of_le_of_lt (le_max_right _ _) hn
        have hlarge := hN n hnN hna
        by_contra! hle
        have hw : a (n+1) = L+1 := by omega
        have heq := unique_successor_one a hg i n hi hna (hval.trans hw.symm)
        omega
      · refine ⟨N, ?_⟩
        intro n hn hna
        have hl := hN n hn hna
        by_contra! hle
        exact h ⟨n, hna, by omega⟩
  obtain ⟨N, hN⟩ := hescape m
  obtain ⟨k, hk, hka⟩ := infinitely_many_ones a ha hg N
  exact (not_lt_of_ge (hb k hka)) (hN k hk hka)

end RecordProgress

/-- The only remaining upward integer-ratio failure has source 2
and destination divisible by 4. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n = 2 → ¬ 4 ∣ a (n+1)

/-- Upward nonmultiple first failures have composite endpoints and a gcd
in a fixed set of eight values. Rule out this restricted set. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2,3,4,5,6,8,10,12} : Finset ℕ)

/-- Downward first failures must have composite endpoints, with the lower
endpoint not dividing the upper endpoint. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a (n+1) < a n → ¬ a (n+1) ∣ a n →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.Coprime (a n) (a (n+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a067992.main := by
  intro h1 h2 h3 a ha hg n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)) := by
      intro k hk hkn
      have he : k-1+1 = k := by omega
      simpa only [he] using (ih (k-1) (by omega : k-1 < n)).symm
    by_contra hb
    have shape := first_failure_shape ⟨ha,hg⟩ prim hb
    have hsrc : ¬ Nat.Prime (a n) ∨ a n = 2 := by
      by_cases p : Nat.Prime (a n)
      · exact Or.inr (shape.2.1 p)
      · exact Or.inl p
    have hND : ¬ a n ∣ a (n+1) := by
      intro hdiv
      have hh := shape.2.2.2.1 hdiv
      exact h1 a n ha hg prim hh.1 hh.2
    have hsource : ¬ Nat.Prime (a n) := by
      intro hp
      have he := shape.2.1 hp
      have hd : a n ∣ a (n+1) := by
        by_contra hh
        exact hb (hp.coprime_iff_not_dvd.mpr hh)
      exact hND hd
    rcases lt_trichotomy (a n) (a (n+1)) with hl | he | hl
    · exact (h2 a n ha hg prim hl hND hsource shape.1) (shape.2.2.2.2 hl.le)
    · exact shape.2.2.1 (he ▸ dvd_refl _)
    · exact hb (h3 a n ha hg prim hl shape.2.2.1 hsource shape.1)

end OMA.R_oeis_a067992_R2
