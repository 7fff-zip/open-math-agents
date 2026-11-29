import OMAStatements.S_oeis_a226812

/-!
# A226812 (Zhi-Wei Sun, 2023): every n >= 1 other than 1, 3, 5, 6, 8, 12, 27 is a sum of distinct numbers
# 3^j + 6^k, no one dividing another

Construction: Astra (A226812 SHARED.md and A/); Lean formalization: Opus.
* n < 149: subset sums of two small antichains, checked by kernel bitsets.
* 149..H: a 143-term antichain, seed subset sums plus sequential interval extension, by decide +kernel.
* n >= lo 26: at each scale B >= 26 (q = 6^B, k = log3 q) cells 3^a + 6^j q (j <= 17) form an antichain by a
  quotient guard; a unit gadget, ternary switches and optional cells give the window [lo B, lo B + wd B);
  consecutive windows overlap.
-/

namespace A226812


/-- the statement body, for an arbitrary term predicate -/
def GoodP (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ T : Finset ℕ, (∀ x ∈ T, P x) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y) ∧ ∑ x ∈ T, x = n

def IsTerm (x : ℕ) : Prop := ∃ j k : ℕ, x = 3 ^ j + 6 ^ k

abbrev Good (n : ℕ) : Prop := GoodP IsTerm n

/-- a certified list of distinct, pairwise non-dividing terms gives the Finset statement body -/
theorem goodP_of_list {P : ℕ → Prop} (l : List ℕ) (n : ℕ) (hnd : l.Nodup)
    (hform : ∀ x ∈ l, P x) (hac : ∀ x ∈ l, ∀ y ∈ l, x ∣ y → x = y) (hs : l.sum = n) :
    GoodP P n := by
  refine ⟨l.toFinset, fun x hx => hform x (List.mem_toFinset.1 hx),
    fun x hx y hy hxy hd => hxy (hac x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy) hd), ?_⟩
  rw [List.sum_toFinset _ hnd]
  simpa using hs

/-- pairwise: no element divides a later one, nor the reverse (this also forces distinct elements) -/
def pairOK : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y % x != 0 && x % y != 0) && pairOK xs

theorem pairOK_sound : ∀ l : List ℕ, pairOK l = true →
    l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, x ∣ y → x = y
  | [], _ => by simp
  | x :: xs, h => by
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := pairOK_sound xs h2
    refine ⟨List.nodup_cons.2 ⟨fun hx => ?_, ih1⟩, ?_⟩
    · have := h1 x hx
      simp at this
    · intro u hu v hv huv
      simp only [List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · rfl
      · have := h1 v hv
        simp only [bne_iff_ne, ne_eq] at this
        exact absurd (Nat.dvd_iff_mod_eq_zero.1 huv) this.1
      · have := h1 u hu
        simp only [bne_iff_ne, ne_eq] at this
        exact absurd (Nat.dvd_iff_mod_eq_zero.1 huv) this.2
      · exact ih2 u hu v hv huv

/-! ## Subset sums -/

/-- n is the sum of a sublist of L -/
def SS (L : List ℕ) (n : ℕ) : Prop := ∃ t : List ℕ, t.Sublist L ∧ t.sum = n

theorem goodP_of_SS {P : ℕ → Prop} (F : List ℕ) (hp : pairOK F = true) (hform : ∀ x ∈ F, P x)
    (n : ℕ) (h : SS F n) : GoodP P n := by
  obtain ⟨hnd, hac⟩ := pairOK_sound F hp
  obtain ⟨t, ht, hs⟩ := h
  exact goodP_of_list t n (ht.nodup hnd) (fun x hx => hform x (ht.subset hx))
    (fun x hx y hy => hac x (ht.subset hx) y (ht.subset hy)) hs

theorem SS_sublist {L L' : List ℕ} (h : L.Sublist L') {n : ℕ} (hn : SS L n) : SS L' n := by
  obtain ⟨t, ht, hs⟩ := hn
  exact ⟨t, ht.trans h, hs⟩

theorem SS_of_reverse {L : List ℕ} {n : ℕ} (h : SS L.reverse n) : SS L n := by
  obtain ⟨t, ht, hs⟩ := h
  exact ⟨t.reverse, by simpa using List.reverse_sublist.2 ht, by simpa using hs⟩

/-! ## Interval extension: optional cell and switch -/

theorem ext_opt {L : List ℕ} {C w d : ℕ} (h : ∀ n, C ≤ n → n < C + w → SS L n) (hd : d ≤ w) :
    ∀ n, C ≤ n → n < C + w + d → SS (d :: L) n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + w) with h3 | h3
  · exact SS_sublist (List.sublist_cons_self d L) (h n h1 h3)
  · obtain ⟨t, ht, hs⟩ := h (n - d) (by omega) (by omega)
    exact ⟨d :: t, ht.cons_cons d, by simp [hs]; omega⟩

/-- the switch gadget: exactly one of x, x + d (fresh) shifts the interval by x and widens it by d -/
theorem ext_switch {L : List ℕ} {C w x d : ℕ} (h : ∀ n, C ≤ n → n < C + w → SS L n) (hd : d ≤ w) :
    ∀ n, C + x ≤ n → n < C + x + w + d → SS (x :: (x + d) :: L) n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + x + w) with h3 | h3
  · obtain ⟨t, ht, hs⟩ := h (n - x) (by omega) (by omega)
    exact ⟨x :: t, (ht.cons (x + d)).cons_cons x, by simp [hs]; omega⟩
  · obtain ⟨t, ht, hs⟩ := h (n - x - d) (by omega) (by omega)
    exact ⟨(x + d) :: t, (ht.cons_cons (x + d)).cons x, by simp [hs]; omega⟩

/-- sequential optional extensions: each next cell is at most the current width -/
def extOK : ℕ → List ℕ → Bool
  | _, [] => true
  | w, d :: ds => decide (d ≤ w) && extOK (w + d) ds

theorem extOK_sound : ∀ (ds L : List ℕ) (C w : ℕ), extOK w ds = true →
    (∀ n, C ≤ n → n < C + w → SS L n) → ∀ n, C ≤ n → n < C + w + ds.sum → SS (ds.reverse ++ L) n
  | [], L, C, w, _, h => by simpa using h
  | d :: ds, L, C, w, hok, h => by
    simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have h1 := ext_opt h hok.1
    have := extOK_sound ds (d :: L) C (w + d) hok.2 (fun n a b => h1 n a (by omega))
    intro n hn1 hn2
    have := this n hn1 (by simp at hn2; omega)
    simpa using this

/-! ## Subset-sum bitset -/

def ssAux : List ℕ → ℕ → ℕ
  | [], b => b
  | v :: vs, b => ssAux vs (b ||| (b <<< v))

def Inv (b : ℕ) (pre : List ℕ) : Prop := ∀ m, b.testBit m = true → SS pre m

theorem inv_one : Inv 1 [] := by
  intro m hm
  refine ⟨[], List.Sublist.slnil, ?_⟩
  rcases m with _ | m
  · rfl
  · simp [Nat.testBit_succ] at hm

theorem inv_step (b v : ℕ) (pre : List ℕ) (h : Inv b pre) : Inv (b ||| (b <<< v)) (v :: pre) := by
  intro m hm
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft] at hm
  rcases hm with hm | hm
  · obtain ⟨t, ht, hs⟩ := h m hm
    exact ⟨t, ht.cons v, hs⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨t, ht, hs⟩ := h (m - v) hm.2
    exact ⟨v :: t, ht.cons_cons v, by simp [hs]; omega⟩

theorem ssAux_sound : ∀ (l : List ℕ) (b : ℕ) (pre : List ℕ), Inv b pre →
    Inv (ssAux l b) (l.reverse ++ pre)
  | [], b, pre, h => by simpa [ssAux] using h
  | v :: vs, b, pre, h => by
    have := ssAux_sound vs _ (v :: pre) (inv_step b v pre h)
    simpa [ssAux] using this

/-- every subset sum flagged in the bitset of `l` is a subset sum of `l` -/
theorem ss_of_bit (l : List ℕ) (m : ℕ) (h : (ssAux l 1).testBit m = true) : SS l.reverse m := by
  simpa using ssAux_sound l 1 [] inv_one m h

def winOK (x lo k : ℕ) : Bool := (x >>> lo) % 2 ^ k == 2 ^ k - 1

theorem winOK_sound (x lo k : ℕ) (h : winOK x lo k = true) (n : ℕ) (h1 : lo ≤ n)
    (h2 : n < lo + k) : x.testBit n = true := by
  simp only [winOK, beq_iff_eq] at h
  have := congrArg (fun y => y.testBit (n - lo)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  have hk : n - lo < k := by omega
  simp only [hk, decide_true, Bool.true_and] at this
  rwa [show lo + (n - lo) = n by omega] at this

/-- all bits `n < N` outside the exception list `E` are set -/
def bitsOK (x N : ℕ) (E : List ℕ) : Bool :=
  (List.range N).all fun n => E.contains n || x.testBit n

theorem bitsOK_sound (x N : ℕ) (E : List ℕ) (h : bitsOK x N E = true) (n : ℕ) (hn : n < N)
    (hE : n ∉ E) : x.testBit n = true := by
  simp only [bitsOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
  exact (h n hn).resolve_left hE

/-! ## Cell engine: cells of any type, value map `f`, with a freshness side condition -/

section Cells
variable {α : Type*} (f : α → ℕ)

def Rep (U : α → Prop) (n : ℕ) : Prop :=
  ∃ t : List α, t.Nodup ∧ (∀ p ∈ t, U p) ∧ (t.map f).sum = n

def Cov (U : α → Prop) (C w : ℕ) : Prop := ∀ n, C ≤ n → n < C + w → Rep f U n

variable {f}

theorem rep_mono {U U' : α → Prop} (hU : ∀ p, U p → U' p) {n : ℕ} (h : Rep f U n) :
    Rep f U' n := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, fun p hp => hU p (h2 p hp), h3⟩

theorem cov_mono {U U' : α → Prop} (hU : ∀ p, U p → U' p) {C w : ℕ}
    (h : Cov f U C w) : Cov f U' C w := fun n h1 h2 => rep_mono hU (h n h1 h2)

theorem rep_cons {U : α → Prop} {n : ℕ} (h : Rep f U n) (p : α) (hp : ¬ U p) :
    Rep f (fun z => U z ∨ z = p) (f p + n) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨p :: t, List.nodup_cons.2 ⟨fun hm => hp (h2 p hm), h1⟩, ?_, by simp [h3]⟩
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact Or.inr rfl
  · exact Or.inl (h2 z hz)

theorem cov_opt {U : α → Prop} {C w : ℕ} (h : Cov f U C w) (p : α) (hp : ¬ U p)
    (hw : f p ≤ w) : Cov f (fun z => U z ∨ z = p) C (w + f p) := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + w) with h3 | h3
  · exact rep_mono (fun z hz => Or.inl hz) (h n h1 h3)
  · have := rep_cons (h (n - f p) (by omega) (by omega)) p hp
    rwa [show f p + (n - f p) = n by omega] at this

theorem cov_switch {U : α → Prop} {C w d : ℕ} (h : Cov f U C w) (p1 p2 : α)
    (hp1 : ¬ U p1) (hp2 : ¬ U p2) (hd : f p2 = f p1 + d) (hdw : d ≤ w) :
    Cov f (fun z => (U z ∨ z = p1) ∨ z = p2) (C + f p1) (w + d) := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + f p1 + w) with h3 | h3
  · have := rep_cons (h (n - f p1) (by omega) (by omega)) p1 hp1
    rw [show f p1 + (n - f p1) = n by omega] at this
    exact rep_mono (fun z hz => Or.inl hz) this
  · have := rep_cons (h (n - f p2) (by omega) (by omega)) p2 hp2
    rw [show f p2 + (n - f p2) = n by omega] at this
    exact rep_mono (fun z hz => hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) this

variable (f) in
/-- sequential optional cells: each is at most the current width -/
def SeqOK : ℕ → List α → Prop
  | _, [] => True
  | w, o :: os => f o ≤ w ∧ SeqOK (w + f o) os

theorem seqOK_append : ∀ (w : ℕ) (l1 l2 : List α),
    SeqOK f w l1 → SeqOK f (w + (l1.map f).sum) l2 → SeqOK f w (l1 ++ l2)
  | w, [], l2, _, h2 => by simpa using h2
  | w, o :: os, l2, h1, h2 => by
    refine ⟨h1.1, seqOK_append (w + f o) os l2 h1.2 ?_⟩
    simpa [add_assoc] using h2

theorem seqOK_of_le : ∀ (w : ℕ) (l : List α), (∀ o ∈ l, f o ≤ w) → SeqOK f w l
  | w, [], _ => trivial
  | w, o :: os, h => ⟨h o (by simp), seqOK_of_le (w + f o) os
      (fun o' ho' => (h o' (by simp [ho'])).trans (Nat.le_add_right _ _))⟩

theorem cov_list : ∀ (os : List α) (U : α → Prop) (C w : ℕ), Cov f U C w →
    os.Nodup → (∀ o ∈ os, ¬ U o) → SeqOK f w os →
    Cov f (fun z => U z ∨ z ∈ os) C (w + (os.map f).sum)
  | [], U, C, w, h, _, _, _ => by
    intro n h1 h2
    exact rep_mono (fun z hz => Or.inl hz) (h n h1 (by simpa using h2))
  | o :: os, U, C, w, h, hnd, hfr, hseq => by
    have h1 := cov_opt h o (hfr o (by simp)) hseq.1
    have h2 := cov_list os (fun z => U z ∨ z = o) C (w + f o) h1 (List.nodup_cons.1 hnd).2
      (by
        intro o' ho' hU
        rcases hU with hU | rfl
        · exact hfr o' (by simp [ho']) hU
        · exact (List.nodup_cons.1 hnd).1 ho')
      hseq.2
    have e : w + f o + (os.map f).sum = w + ((o :: os).map f).sum := by simp; ring
    rw [e] at h2
    refine cov_mono ?_ h2
    intro z hz
    rcases hz with (hz | rfl) | hz
    · exact Or.inl hz
    · exact Or.inr (by simp)
    · exact Or.inr (by simp [hz])

/-- from a cell representation to the statement body: the cells allowed by `U` take term values and
satisfy a divisibility guard (`f p ∣ f p' → p = p'`, which also gives injectivity) -/
theorem goodP_of_rep {P : ℕ → Prop} {U : α → Prop} (hP : ∀ p, U p → P (f p))
    (hg : ∀ p p', U p → U p' → f p ∣ f p' → p = p') {n : ℕ} (h : Rep f U n) : GoodP P n := by
  obtain ⟨t, hnd, hmem, hs⟩ := h
  refine goodP_of_list (t.map f) n ?_ ?_ ?_ hs
  · exact hnd.map_on fun x hx y hy hxy => hg x y (hmem x hx) (hmem y hy) (hxy ▸ dvd_refl _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hP p (hmem p hp)
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
    rw [hg p p' (hmem p hp) (hmem p' hp') hxy]

end Cells

/-- the pair value of the A226812 family -/
def val (p : ℕ × ℕ) : ℕ := 3 ^ p.1 + 6 ^ p.2

theorem isTerm_val (p : ℕ × ℕ) : IsTerm (val p) := ⟨p.1, p.2, rfl⟩

/-- explicit witnesses from exponent pairs -/
theorem good_of_pairs (ps : List (ℕ × ℕ)) (n : ℕ)
    (h : pairOK (ps.map val) = true ∧ (ps.map val).sum = n) : Good n := by
  obtain ⟨hnd, hac⟩ := pairOK_sound _ h.1
  refine goodP_of_list _ n hnd ?_ hac h.2
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact isTerm_val p

/-! ## Finite base (Astra, A/base-certificate.txt): 149..2065048051855153576767185396492849 and the small numbers below 149 -/

def coreP : List (ℕ × ℕ) :=
  [(1,0),(2,0),(3,1),(0,2),(1,2),(2,2),(3,2),(4,0),(4,1),(1,3),(5,1),(5,3),(6,1)]

def extP : List (ℕ × ℕ) :=
  [(5,4),(7,3),(7,4),(8,4),(8,5),(9,5),(7,6),(10,1),(5,6),(11,5),(9,7),(12,4),(12,2),(8,8),(13,8),
   (14,1),(11,9),(15,7),(15,1),(16,6),(13,10),(17,8),(17,6),(15,11),(17,11),(19,10),(17,12),
   (20,11),(20,12),(17,13),(21,13),(22,1),(20,14),(23,12),(23,14),(24,14),(19,15),(25,13),(25,10),
   (23,16),(25,16),(27,11),(20,17),(28,16),(28,17),(29,17),(29,18),(30,1),(28,18),(29,19),(31,19),
   (32,18),(31,20),(33,19),(33,13),(34,1),(32,21),(35,18),(35,16),(36,16),(36,8),(37,20),(32,23),
   (37,23),(25,23),(23,23),(39,21),(37,24),(40,23),(40,24),(41,24),(41,25),(42,1),(41,26),(43,24),
   (43,23),(40,27),(44,27),(45,23),(43,28),(41,28),(40,28),(37,28),(47,27),(45,29),(48,28),(48,26),
   (47,30),(49,30),(50,1),(47,31),(51,29),(51,31),(48,32),(52,32),(53,32),(54,1),(53,33),(55,32),
   (52,34),(56,33),(56,31),(49,35),(57,35),(47,35),(44,35),(43,35),(55,36),(59,35),(59,36),(55,37),
   (59,37),(61,36),(61,35),(60,38),(59,38),(63,37),(59,39),(64,36),(64,39),(61,40),(60,40),(66,1),
   (55,40),(64,41),(67,40),(67,36),(68,40),(65,42),(69,41)]

def tiny1P : List (ℕ × ℕ) := [(1,0),(0,1),(1,1),(2,0),(2,1),(3,1),(0,2),(1,2),(4,1)]
def tiny2P : List (ℕ × ℕ) := [(0,0),(0,1),(1,1),(4,1)]

def coreV : List ℕ := coreP.map val
def extV : List ℕ := extP.map val
def baseF : List ℕ := extV.reverse ++ coreV.reverse

theorem base_check : pairOK baseF = true ∧ winOK (ssAux coreV 1) 149 1765 = true ∧
    extOK 1765 extV = true ∧ 149 + 1765 + extV.sum = 2065048051855153576767185396492850 := by
  decide +kernel

theorem form_of_pairs (ps : List (ℕ × ℕ)) : ∀ x ∈ ps.map val, IsTerm x := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact isTerm_val p

theorem base_form : ∀ x ∈ baseF, IsTerm x := by
  intro x hx
  simp only [baseF, List.mem_append, List.mem_reverse] at hx
  rcases hx with hx | hx
  · exact form_of_pairs extP x hx
  · exact form_of_pairs coreP x hx

theorem base_range (n : ℕ) (h1 : 149 ≤ n) (h2 : n ≤ 2065048051855153576767185396492849) : Good n := by
  obtain ⟨hp, hw, he, hs⟩ := base_check
  have hseed : ∀ m, 149 ≤ m → m < 149 + 1765 → SS coreV.reverse m := fun m hm1 hm2 =>
    ss_of_bit coreV m (winOK_sound _ _ _ hw m hm1 hm2)
  have := extOK_sound extV coreV.reverse 149 1765 he hseed n h1 (by omega)
  exact goodP_of_SS baseF hp base_form n this

/-- every n < 149 except 0 and the seven exceptions is a subset sum of one of two small antichains -/
theorem tiny_check : pairOK (tiny1P.map val) = true ∧ pairOK (tiny2P.map val) = true ∧
    (List.range 149).all (fun n => n == 0 || [1, 3, 5, 6, 8, 12, 27].contains n ||
      (ssAux (tiny1P.map val) 1).testBit n || (ssAux (tiny2P.map val) 1).testBit n) = true := by
  decide +kernel

theorem tiny_range (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 149) (hE : n ∉ [1, 3, 5, 6, 8, 12, 27]) : Good n := by
  obtain ⟨hp1, hp2, hall⟩ := tiny_check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hall
  rcases hall n h2 with ((h | h) | h) | h
  · omega
  · exact absurd h hE
  · exact goodP_of_SS _ hp1 (form_of_pairs _) n (SS_of_reverse (ss_of_bit _ n h))
  · exact goodP_of_SS _ hp2 (form_of_pairs _) n (SS_of_reverse (ss_of_bit _ n h))

theorem good_upto (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2065048051855153576767185396492849) (hE : n ∉ [1, 3, 5, 6, 8, 12, 27]) : Good n := by
  rcases Nat.lt_or_ge n 149 with h | h
  · exact tiny_range n h1 h hE
  · exact base_range n h h2
/-! ## Tail: cells [a, j] = 3^a + 6^j q, q = 6^B (Astra, SHARED.md "explicit tail coordinates") -/

def cv (q : ℕ) (p : ℕ × ℕ) : ℕ := 3 ^ p.1 + 6 ^ p.2 * q

/-- admissible cells: columns 0..17, rows ≤ 11 in columns < 10, 3^a ≤ q -/
def Adm (q : ℕ) (p : ℕ × ℕ) : Prop := p.2 ≤ 17 ∧ (p.2 < 10 → p.1 ≤ 11) ∧ 3 ^ p.1 ≤ q

theorem not_two_dvd_three_pow (c : ℕ) : ¬ 2 ∣ 3 ^ c := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  omega

/-- the quotient guard: admissible cells form a divisibility antichain once 6^17 · 3^11 ≤ q -/
theorem guard {q : ℕ} (hq : 6 ^ 17 * 3 ^ 11 ≤ q) {p p' : ℕ × ℕ} (h1 : Adm q p) (h2 : Adm q p')
    (h : cv q p ∣ cv q p') : p = p' := by
  obtain ⟨a, j⟩ := p
  obtain ⟨c, i⟩ := p'
  obtain ⟨hj, hj10, hau⟩ := h1
  obtain ⟨hi, hi10, hcu⟩ := h2
  simp only [cv] at h hj hj10 hau hi hi10 hcu ⊢
  have h2a : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have h2c : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hq1 : ∀ m, q ≤ 6 ^ m * q := fun m => Nat.le_mul_of_pos_left q (by positivity)
  rcases lt_trichotomy j i with hji | rfl | hji
  · -- lower column divides higher column: x ∣ 3^c - 6^(e+1)·3^a, 0 < |.| < x
    exfalso
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hji
    have hD : 6 ^ (e + 1) * 3 ^ a ≤ 6 ^ j * q := by
      rcases Nat.lt_or_ge j 10 with hj' | hj'
      · have h3 : 3 ^ a ≤ 3 ^ 11 := Nat.pow_le_pow_right (by norm_num) (hj10 hj')
        have h6 : 6 ^ (e + 1) ≤ 6 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 6 ^ (e + 1) * 3 ^ a ≤ 6 ^ 17 * 3 ^ 11 := Nat.mul_le_mul h6 h3
          _ ≤ q := hq
          _ ≤ 6 ^ j * q := hq1 j
      · have h6 : 6 ^ (e + 1) ≤ 6 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul h6 hau
    have hz : ((3 ^ a + 6 ^ j * q : ℕ) : ℤ) ∣ (3 : ℤ) ^ c - 6 ^ (e + 1) * 3 ^ a := by
      have h1 : ((3 ^ a + 6 ^ j * q : ℕ) : ℤ) ∣ ((3 ^ c + 6 ^ (j + e + 1) * q : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 h
      have h2 := dvd_sub h1 (dvd_mul_left ((3 ^ a + 6 ^ j * q : ℕ) : ℤ) (6 ^ (e + 1)))
      have e' : ((3 ^ c + 6 ^ (j + e + 1) * q : ℕ) : ℤ) -
          6 ^ (e + 1) * ((3 ^ a + 6 ^ j * q : ℕ) : ℤ) = (3 : ℤ) ^ c - 6 ^ (e + 1) * 3 ^ a := by
        push_cast; ring
      rwa [e'] at h2
    have h0 := Int.eq_zero_of_abs_lt_dvd hz (by
      rw [abs_lt]
      have hD' : (6 : ℤ) ^ (e + 1) * 3 ^ a ≤ 6 ^ j * q := by exact_mod_cast hD
      have hcu' : (3 : ℤ) ^ c ≤ q := by exact_mod_cast hcu
      have hq1' : (q : ℤ) ≤ 6 ^ j * q := by exact_mod_cast hq1 j
      have : (1 : ℤ) ≤ 3 ^ a := by exact_mod_cast h2a
      have : (0 : ℤ) ≤ 6 ^ (e + 1) * 3 ^ a := by positivity
      have : (1 : ℤ) ≤ 3 ^ c := by exact_mod_cast h2c
      push_cast
      constructor <;> linarith)
    have heq : 3 ^ c = 6 ^ (e + 1) * 3 ^ a := by
      have : (3 : ℤ) ^ c = 6 ^ (e + 1) * 3 ^ a := by linarith
      exact_mod_cast this
    apply not_two_dvd_three_pow c
    rw [heq, pow_succ]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
  · -- same column: y < 2x forces y = x
    obtain ⟨m, hm⟩ := h
    have hm1 : m = 1 := by
      rcases m with _ | _ | m
      · simp at hm
      · rfl
      · have := hq1 j
        nlinarith
    subst hm1
    have : 3 ^ c = 3 ^ a := by omega
    exact Prod.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 3) this).symm rfl
  · -- higher column divides lower column: impossible by size
    exfalso
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hji
    have hpos : 0 < 3 ^ c + 6 ^ i * q := by positivity
    have hle := Nat.le_of_dvd hpos h
    have h5 : 6 ^ (i + e + 1) = 6 ^ i * 6 ^ (e + 1) := by rw [← pow_add]; ring_nf
    have h55 : 6 ≤ 6 ^ (e + 1) := Nat.le_self_pow (by omega) 6
    have hq1 := hq1 i
    rw [h5] at hle
    have : 6 ^ i * q * 6 ≤ 6 ^ i * 6 ^ (e + 1) * q := by
      rw [mul_right_comm]; exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ h55)
    nlinarith

/-! ### The unit gadget: bundles V and U, sum U = sum V + 1 -/

def Vl : List (ℕ × ℕ) := [(5,1),(2,2),(4,2),(2,3),(4,3)]
def Ul : List (ℕ × ℕ) := [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(1,2),(3,2),(1,3),(3,3)]

def GU (p : ℕ × ℕ) : Prop := p ∈ Vl ∨ p ∈ Ul

theorem gu_region {p : ℕ × ℕ} (h : GU p) : p.1 ≤ 5 ∧ p.2 ≤ 3 := by
  have hV : ∀ p ∈ Vl, p.1 ≤ 5 ∧ p.2 ≤ 3 := by decide
  have hU : ∀ p ∈ Ul, p.1 ≤ 5 ∧ p.2 ≤ 3 := by decide
  exact h.elim (hV p) (hU p)

theorem cov_gadget (q : ℕ) : Cov (cv q) GU (423 + 510 * q) 2 := by
  intro n h1 h2
  rcases (show n = 423 + 510 * q ∨ n = 423 + 510 * q + 1 by omega) with rfl | rfl
  · exact ⟨Vl, by decide, fun p hp => Or.inl hp, by simp [Vl, cv]; ring⟩
  · exact ⟨Ul, by decide, fun p hp => Or.inr hp, by simp [Ul, cv]; ring⟩

/-! ### Ternary switches: at place a, three switches (a, sw a + t) / (a + 1, sw a + t), t < 3 -/

/-- Astra's s(a) = (4 if a < 6 else 10) + 3 (a mod 2) -/
def sw (a : ℕ) : ℕ := 4 + 6 * min (a / 6) 1 + 3 * (a % 2)

def SwU (m : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ a < m, ∃ t < 3, p = (a, sw a + t) ∨ p = (a + 1, sw a + t)

theorem swU_region {m : ℕ} {p : ℕ × ℕ} (h : SwU m p) : p.1 ≤ m ∧ 4 ≤ p.2 ∧ p.2 ≤ 15 ∧
    (p.2 < 10 → p.1 ≤ 6) ∧ (10 ≤ p.2 → 6 ≤ p.1) := by
  obtain ⟨a, ha, t, ht, rfl | rfl⟩ := h <;> simp only [sw] <;> omega

theorem sw_fresh (m t r : ℕ) (ht : t < 3) (hr : r = m ∨ r = m + 1) :
    ¬ (GU (r, sw m + t) ∨ SwU m (r, sw m + t)) := by
  rintro (h | ⟨a, ha, t', ht', h | h⟩)
  · have := (gu_region h).2; simp only [sw] at this; omega
  · simp only [Prod.mk.injEq, sw] at h; omega
  · simp only [Prod.mk.injEq, sw] at h; omega

theorem fresh2 {U : ℕ × ℕ → Prop} {z p1 p2 : ℕ × ℕ} (h : ¬ U z) (h1 : z ≠ p1) (h2 : z ≠ p2) :
    ¬ ((U z ∨ z = p1) ∨ z = p2) := by tauto

def T3 : ℕ → ℕ
  | 0 => 0
  | m + 1 => T3 m + 3 * 3 ^ m

def Tq : ℕ → ℕ
  | 0 => 0
  | m + 1 => Tq m + 43 * 6 ^ sw m

theorem cov_sw (q : ℕ) : ∀ m, Cov (cv q) (fun p => GU p ∨ SwU m p)
    (423 + 510 * q + T3 m + Tq m * q) (3 ^ (m + 1) - 1)
  | 0 => by
    have h := cov_mono (U' := fun p => GU p ∨ SwU 0 p) (fun p hp => Or.inl hp) (cov_gadget q)
    simpa [T3, Tq] using h
  | m + 1 => by
    have ih := cov_sw q m
    have hx : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hd : ∀ c, cv q (m + 1, c) = cv q (m, c) + 2 * 3 ^ m := by
      intro c; simp only [cv, pow_succ]; ring
    have hf : ∀ t r, t < 3 → (r = m ∨ r = m + 1) → ¬ (GU (r, sw m + t) ∨ SwU m (r, sw m + t)) :=
      fun t r ht hr => sw_fresh m t r ht hr
    have s1 := cov_switch ih (m, sw m + 0) (m + 1, sw m + 0) (hf 0 m (by omega) (Or.inl rfl))
      (hf 0 (m + 1) (by omega) (Or.inr rfl)) (hd _) (by rw [pow_succ]; omega)
    let U0 : ℕ × ℕ → Prop := fun p => GU p ∨ SwU m p
    let U1 : ℕ × ℕ → Prop := fun z => (U0 z ∨ z = (m, sw m + 0)) ∨ z = (m + 1, sw m + 0)
    have n1 : ((m, sw m + 1) : ℕ × ℕ) ≠ (m, sw m + 0) := by simp
    have n2 : ((m, sw m + 1) : ℕ × ℕ) ≠ (m + 1, sw m + 0) := by simp
    have n3 : ((m + 1, sw m + 1) : ℕ × ℕ) ≠ (m, sw m + 0) := by simp
    have n4 : ((m + 1, sw m + 1) : ℕ × ℕ) ≠ (m + 1, sw m + 0) := by simp
    have s2 := cov_switch s1 (m, sw m + 1) (m + 1, sw m + 1)
      (fresh2 (U := U0) (hf 1 m (by omega) (Or.inl rfl)) n1 n2)
      (fresh2 (U := U0) (hf 1 (m + 1) (by omega) (Or.inr rfl)) n3 n4) (hd _)
      (by rw [pow_succ]; omega)
    have o1 : ((m, sw m + 2) : ℕ × ℕ) ≠ (m, sw m + 0) := by simp
    have o2 : ((m, sw m + 2) : ℕ × ℕ) ≠ (m + 1, sw m + 0) := by simp
    have o3 : ((m, sw m + 2) : ℕ × ℕ) ≠ (m, sw m + 1) := by simp
    have o4 : ((m, sw m + 2) : ℕ × ℕ) ≠ (m + 1, sw m + 1) := by simp
    have o5 : ((m + 1, sw m + 2) : ℕ × ℕ) ≠ (m, sw m + 0) := by simp
    have o6 : ((m + 1, sw m + 2) : ℕ × ℕ) ≠ (m + 1, sw m + 0) := by simp
    have o7 : ((m + 1, sw m + 2) : ℕ × ℕ) ≠ (m, sw m + 1) := by simp
    have o8 : ((m + 1, sw m + 2) : ℕ × ℕ) ≠ (m + 1, sw m + 1) := by simp
    have s3 := cov_switch s2 (m, sw m + 2) (m + 1, sw m + 2)
      (fresh2 (U := U1) (fresh2 (U := U0) (hf 2 m (by omega) (Or.inl rfl)) o1 o2) o3 o4)
      (fresh2 (U := U1) (fresh2 (U := U0) (hf 2 (m + 1) (by omega) (Or.inr rfl)) o5 o6) o7 o8)
      (hd _)
      (by rw [pow_succ]; omega)
    have eC : 423 + 510 * q + T3 m + Tq m * q + cv q (m, sw m + 0) + cv q (m, sw m + 1) +
        cv q (m, sw m + 2) = 423 + 510 * q + T3 (m + 1) + Tq (m + 1) * q := by
      simp only [cv, T3, Tq, pow_succ, pow_add]; ring
    have eW : 3 ^ (m + 1) - 1 + 2 * 3 ^ m + 2 * 3 ^ m + 2 * 3 ^ m = 3 ^ (m + 1 + 1) - 1 := by
      simp only [pow_succ]; omega
    rw [eC, eW] at s3
    refine cov_mono ?_ s3
    rintro z (((((((hz | hz) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact Or.inl hz
    · obtain ⟨a, ha, t, ht, h⟩ := hz; exact Or.inr ⟨a, by omega, t, ht, h⟩
    · exact Or.inr ⟨m, by omega, 0, by omega, Or.inl rfl⟩
    · exact Or.inr ⟨m, by omega, 0, by omega, Or.inr rfl⟩
    · exact Or.inr ⟨m, by omega, 1, by omega, Or.inl rfl⟩
    · exact Or.inr ⟨m, by omega, 1, by omega, Or.inr rfl⟩
    · exact Or.inr ⟨m, by omega, 2, by omega, Or.inl rfl⟩
    · exact Or.inr ⟨m, by omega, 2, by omega, Or.inr rfl⟩

/-! ### Optional cells: five per column j < 17 (rows 7..11 if j < 10, else 0..4), then column 17 -/

def fixedOpt : List (ℕ × ℕ) :=
  [(7,0),(8,0),(9,0),(10,0),(11,0),(7,1),(8,1),(9,1),(10,1),(11,1),(7,2),(8,2),(9,2),(10,2),(11,2),
   (7,3),(8,3),(9,3),(10,3),(11,3),(7,4),(8,4),(9,4),(10,4),(11,4),(7,5),(8,5),(9,5),(10,5),(11,5),
   (7,6),(8,6),(9,6),(10,6),(11,6),(7,7),(8,7),(9,7),(10,7),(11,7),(7,8),(8,8),(9,8),(10,8),(11,8),
   (7,9),(8,9),(9,9),(10,9),(11,9),(0,10),(1,10),(2,10),(3,10),(4,10),(0,11),(1,11),(2,11),(3,11),
   (4,11),(0,12),(1,12),(2,12),(3,12),(4,12),(0,13),(1,13),(2,13),(3,13),(4,13),(0,14),(1,14),(2,
   14),(3,14),(4,14),(0,15),(1,15),(2,15),(3,15),(4,15),(0,16),(1,16),(2,16),(3,16),(4,16),(0,17)]

def topOpt (k : ℕ) : List (ℕ × ℕ) := (List.range' 1 k).map fun r => (r, 17)

def opts (k : ℕ) : List (ℕ × ℕ) := fixedOpt ++ topOpt k

theorem fixed_region : ∀ p ∈ fixedOpt, (p.2 < 10 ∧ 7 ≤ p.1 ∧ p.1 ≤ 11) ∨
    (10 ≤ p.2 ∧ p.2 ≤ 16 ∧ p.1 ≤ 4) ∨ p = (0, 17) := by decide +kernel

theorem mem_topOpt {k : ℕ} {p : ℕ × ℕ} : p ∈ topOpt k ↔ 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 = 17 := by
  obtain ⟨a, j⟩ := p
  simp only [topOpt, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, rfl⟩; exact ⟨a, by omega, rfl, rfl⟩

theorem opts_nodup (k : ℕ) : (opts k).Nodup := by
  unfold opts
  rw [List.nodup_append]
  refine ⟨by decide +kernel, ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range'
  · intro x hx y hy hxy
    subst hxy
    rw [mem_topOpt] at hy
    rcases fixed_region x hx with h | h | rfl <;> omega

theorem opts_fresh (k : ℕ) : ∀ o ∈ opts k, ¬ (GU o ∨ SwU k o) := by
  intro o ho hU
  have hr : (o.2 < 10 ∧ 7 ≤ o.1 ∧ o.1 ≤ 11) ∨ (10 ≤ o.2 ∧ o.2 ≤ 16 ∧ o.1 ≤ 4) ∨ o.2 = 17 := by
    simp only [opts, List.mem_append] at ho
    rcases ho with ho | ho
    · rcases fixed_region o ho with h | h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (mem_topOpt.1 ho).2.2)
  rcases hU with hU | hU
  · have := gu_region hU; omega
  · have := swU_region hU; omega

/-- linear sequential check on the coefficients of 3^r + 6^j q -/
def linOK : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | A, D, o :: os => decide (3 ^ o.1 ≤ A) && decide (6 ^ o.2 ≤ D) && linOK (A + 3 ^ o.1) (D + 6 ^ o.2) os

theorem linOK_sound (q : ℕ) : ∀ (os : List (ℕ × ℕ)) (A D W : ℕ), A + D * q ≤ W →
    linOK A D os = true → SeqOK (cv q) W os
  | [], _, _, _, _, _ => trivial
  | o :: os, A, D, W, hW, h => by
    simp only [linOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 : 6 ^ o.2 * q ≤ D * q := Nat.mul_le_mul_right q h2
    refine ⟨by simp only [cv]; omega, linOK_sound q os _ _ _ ?_ h3⟩
    simp only [cv]; rw [add_mul]; omega

theorem fixed_lin : linOK (3 ^ 11) 1 fixedOpt = true ∧
    (fixedOpt.map fun o => 6 ^ o.2).sum = 33853318889471 := by
  decide +kernel

theorem seqOK_fixed_sum (q : ℕ) : ∀ (os : List (ℕ × ℕ)),
    (os.map fun o => 6 ^ o.2).sum * q ≤ (os.map (cv q)).sum
  | [] => by simp
  | o :: os => by
    have := seqOK_fixed_sum q os
    simp only [List.map_cons, List.sum_cons, cv]
    rw [add_mul, add_assoc]
    exact le_trans (Nat.add_le_add_left this _) (Nat.le_add_left _ _)

theorem seq_opts (q k : ℕ) (hT : 3 ^ k ≤ q) (W : ℕ) (hW : q + 3 ^ 11 ≤ W) :
    SeqOK (cv q) W (opts k) := by
  unfold opts
  obtain ⟨h1, h3⟩ := fixed_lin
  apply seqOK_append
  · exact linOK_sound q fixedOpt (3 ^ 11) 1 W (by omega) h1
  · apply seqOK_of_le
    intro o ho
    rw [mem_topOpt] at ho
    obtain ⟨a, j⟩ := o
    simp only at ho
    obtain ⟨-, h2, rfl⟩ := ho
    have : 3 ^ a ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) h2
    have hs := seqOK_fixed_sum q fixedOpt
    rw [h3] at hs
    simp only [cv]
    norm_num at hs ⊢
    omega

theorem window (q k : ℕ) (hT : 3 ^ k ≤ q) (hW : q + 3 ^ 11 ≤ 3 ^ (k + 1) - 1) :
    Cov (cv q) (fun z => (GU z ∨ SwU k z) ∨ z ∈ opts k) (423 + 510 * q + T3 k + Tq k * q)
      (3 ^ (k + 1) - 1 + ((opts k).map (cv q)).sum) :=
  cov_list (opts k) _ _ _ (cov_sw q k) (opts_nodup k) (opts_fresh k) (seq_opts q k hT _ hW)

theorem window_adm (q k : ℕ) (hq : 3 ^ 11 ≤ q) (hT : 3 ^ k ≤ q) :
    ∀ p, ((GU p ∨ SwU k p) ∨ p ∈ opts k) → Adm q p := by
  rintro ⟨r, j⟩ ((hp | hp) | hp)
  · have := gu_region hp
    simp only at this
    exact ⟨by omega, by omega, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hq⟩
  · have := swU_region hp
    simp only at this
    refine ⟨by omega, by omega, (Nat.pow_le_pow_right (by norm_num) ?_).trans hT⟩
    obtain ⟨a, ha, t, ht, h | h⟩ := hp <;> simp only [Prod.mk.injEq] at h <;> omega
  · simp only [opts, List.mem_append] at hp
    rcases hp with hp | hp
    · rcases fixed_region _ hp with h | h | h
      · simp only at h
        exact ⟨by omega, by omega, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hq⟩
      · simp only at h
        exact ⟨by omega, by omega, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hq⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by norm_num, by norm_num, by norm_num; omega⟩
    · rw [mem_topOpt] at hp
      simp only at hp
      exact ⟨by omega, by omega, (Nat.pow_le_pow_right (by norm_num) hp.2.1).trans hT⟩

/-! ### Scales, overlap and glue -/

def kB (B : ℕ) : ℕ := Nat.log 3 (6 ^ B)
def lo (B : ℕ) : ℕ := 423 + 510 * 6 ^ B + T3 (kB B) + Tq (kB B) * 6 ^ B
def wd (B : ℕ) : ℕ := 3 ^ (kB B + 1) - 1 + ((opts (kB B)).map (cv (6 ^ B))).sum

theorem kB_spec (B : ℕ) : 3 ^ kB B ≤ 6 ^ B ∧ 6 ^ B < 3 ^ (kB B + 1) := by
  have h0 : 6 ^ B ≠ 0 := by positivity
  exact ⟨Nat.pow_log_le_self 3 h0, Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem q_ge (B : ℕ) (hB : 26 ≤ B) : 6 ^ 26 ≤ 6 ^ B := Nat.pow_le_pow_right (by norm_num) hB

theorem width_ge (B : ℕ) (hB : 26 ≤ B) : 6 ^ B + 3 ^ 11 ≤ 3 ^ (kB B + 1) - 1 := by
  obtain ⟨-, h2⟩ := kB_spec B
  have h3B : 3 ^ B ∣ 6 ^ B := pow_dvd_pow_of_dvd (by norm_num) B
  have hBk : B ≤ kB B + 1 := by
    by_contra hc
    have : 3 ^ (kB B + 1) < 3 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : 3 ^ B ≤ 6 ^ B := Nat.pow_le_pow_left (by norm_num) B
    omega
  have h3k : 3 ^ B ∣ 3 ^ (kB B + 1) := pow_dvd_pow 3 hBk
  have hd : 3 ^ B ∣ 3 ^ (kB B + 1) - 6 ^ B := Nat.dvd_sub h3k h3B
  have hpos : 0 < 3 ^ (kB B + 1) - 6 ^ B := by omega
  have hle := Nat.le_of_dvd hpos hd
  have : 3 ^ 26 ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have : 3 ^ 11 + 1 ≤ 3 ^ 26 := by norm_num
  omega

theorem window_B (B : ℕ) (hB : 26 ≤ B) (n : ℕ) (h1 : lo B ≤ n) (h2 : n < lo B + wd B) : Good n := by
  have hq := q_ge B hB
  obtain ⟨hT, -⟩ := kB_spec B
  have hc := window (6 ^ B) (kB B) hT (width_ge B hB) n h1 h2
  have h611 : 6 ^ 17 * 3 ^ 11 ≤ 6 ^ B := le_trans (by norm_num) hq
  have h311 : 3 ^ 11 ≤ 6 ^ B := le_trans (by norm_num) hq
  refine goodP_of_rep (f := cv (6 ^ B)) ?_ ?_ hc
  · intro p _
    exact ⟨p.1, p.2 + B, by simp [cv, pow_add]⟩
  · intro p p' hp hp' hd
    exact guard h611 (window_adm _ _ h311 hT p hp) (window_adm _ _ h311 hT p' hp') hd

theorem T3_eq : ∀ m, 2 * T3 m + 3 = 3 ^ (m + 1)
  | 0 => by simp [T3]
  | m + 1 => by have := T3_eq m; simp only [T3, pow_succ] at this ⊢; omega

theorem Tq_le : ∀ m, Tq m ≤ 43 * 6 ^ 13 * m
  | 0 => by simp [Tq]
  | m + 1 => by
    have := Tq_le m
    have h : 6 ^ sw m ≤ 6 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by simp only [sw]; omega)
    simp only [Tq]; nlinarith

theorem kB_succ_le (B : ℕ) : kB (B + 1) ≤ kB B + 2 := by
  have h1 := (kB_spec (B + 1)).1
  have h2 := (kB_spec B).2
  have : 3 ^ kB (B + 1) < 3 ^ (kB B + 3) := by
    rw [pow_succ] at h1; rw [show kB B + 3 = kB B + 1 + 2 by ring, pow_add]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 this
  omega

theorem kB_ge (B : ℕ) (hB : 26 ≤ B) : 2 ≤ kB B := by
  unfold kB
  apply Nat.le_log_of_pow_le (by norm_num)
  exact (by norm_num : 3 ^ 2 ≤ 6 ^ 26).trans (q_ge B hB)

theorem sum_top_ge (q : ℕ) : ∀ l : List ℕ,
    l.length * (6 ^ 17 * q) ≤ ((l.map fun r => (r, 17)).map (cv q)).sum
  | [] => by simp
  | a :: l => by
    have := sum_top_ge q l
    simp only [List.length_cons, List.map_cons, List.sum_cons, cv] at this ⊢
    nlinarith [Nat.one_le_pow a 3 (by norm_num)]

theorem wd_ge (B : ℕ) : kB B * (6 ^ 17 * 6 ^ B) ≤ wd B := by
  unfold wd opts
  rw [List.map_append, List.sum_append]
  have := sum_top_ge (6 ^ B) (List.range' 1 (kB B))
  simp only [List.length_range'] at this
  simp only [topOpt]
  omega

theorem overlap (B : ℕ) (hB : 26 ≤ B) : lo (B + 1) ≤ lo B + wd B := by
  have hk := kB_ge B hB
  have hk1 := kB_succ_le B
  have hT := (kB_spec B).1
  have h3 := T3_eq (kB (B + 1))
  have h3' : 3 ^ (kB (B + 1) + 1) ≤ 27 * 3 ^ kB B := by
    calc 3 ^ (kB (B + 1) + 1) ≤ 3 ^ (kB B + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 27 * 3 ^ kB B := by rw [pow_add]; ring
  have hTq := Tq_le (kB (B + 1))
  have hw := wd_ge B
  unfold lo
  rw [pow_succ]
  generalize 6 ^ B = q at *
  generalize kB B = k at *
  generalize kB (B + 1) = k' at *
  have hTq' : Tq k' * (q * 6) ≤ 43 * 6 ^ 13 * (k + 2) * (q * 6) :=
    Nat.mul_le_mul_right _ (hTq.trans (Nat.mul_le_mul_left _ hk1))
  have e1 : 43 * 6 ^ 13 * (k + 2) * (q * 6) = 3369659056128 * (k * q) + 6739318112256 * q := by ring
  have e2 : k * (6 ^ 17 * q) = 16926659444736 * (k * q) := by ring
  have hkq : 2 * q ≤ k * q := Nat.mul_le_mul_right _ hk
  rw [e1] at hTq'
  rw [e2] at hw
  omega

theorem tail_all (B : ℕ) (hB : 26 ≤ B) : ∀ n, lo 26 ≤ n → n < lo B + wd B → Good n := by
  induction B, hB using Nat.le_induction with
  | base => exact fun n h1 h2 => window_B 26 le_rfl n h1 h2
  | succ B hB ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (lo B + wd B) with h | h
    · exact ih n h1 h
    · exact window_B (B + 1) (by omega) n ((overlap B hB).trans h) h2

theorem kB26 : kB 26 = 42 := by
  unfold kB
  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

theorem lo26 : lo 26 = 1732396348914268921608118062727011 := by
  unfold lo
  rw [kB26]
  decide +kernel

theorem tail (n : ℕ) (h : 1732396348914268921608118062727011 ≤ n) : Good n := by
  refine tail_all (n + 26) (by omega) n (by rw [lo26]; exact h) ?_
  have : n < 6 ^ (n + 26) := (Nat.lt_pow_self (by norm_num : 1 < 6)).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold lo
  omega

end A226812

theorem OMA.solution : type_of% @OMA.S_oeis_a226812.main := by
  intro n hn hE
  have hE' : n ∉ [1, 3, 5, 6, 8, 12, 27] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    simpa using hE
  rcases Nat.lt_or_ge n 1732396348914268921608118062727011 with h | h
  · exact A226812.good_upto n hn (by omega) hE'
  · exact A226812.tail n h
