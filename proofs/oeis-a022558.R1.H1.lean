import OMAReductions.R_oeis_a022558_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a022558_R1.H1`: Bona's 1997 P-recursive recurrence
`(k + 4) * a(k + 4) = (7 * k + 6) * a(k + 3) + (8 * k + 28) * a(k + 2)`
for `1342`-avoiding permutations.

We decompose `1342`-avoiding permutations into skew-indecomposable blocks (`P ominus Q`),
track the number of valid non-prefix maximum insertion positions `slots(q)` on each block,
and show that the bivariate generating function `J(x, u)` satisfies a catalytic quadratic
equation whose unique power series solution yields `(1 + x)^3 a(x)^2 - (1 + 20x - 8x^2) a(x) + 16x = 0`,
differentiating to the linear ODE `(1 - 7x - 8x^2) a'(x) + (15 - 12x) a(x) = 16`.
-/

namespace A022558H1Proof

open OMA.S_oeis_a022558 OMA.R_oeis_a022558_R1

section PermList

def Avoids1342 (l : List ℕ) : Prop :=
  ∀ i j k t : ℕ, i < j → j < k → k < t → t < l.length →
    ¬ (l[i]! < l[t]! ∧ l[t]! < l[j]! ∧ l[j]! < l[k]!)

instance (l : List ℕ) : Decidable (Avoids1342 l) := by
  unfold Avoids1342
  have hiff : (∀ i j k t : ℕ, i < j → j < k → k < t → t < l.length →
      ¬ (l[i]! < l[t]! ∧ l[t]! < l[j]! ∧ l[j]! < l[k]!)) ↔
      (∀ i ∈ Finset.range l.length, ∀ j ∈ Finset.range l.length,
        ∀ k ∈ Finset.range l.length, ∀ t ∈ Finset.range l.length,
        i < j → j < k → k < t → ¬ (l[i]! < l[t]! ∧ l[t]! < l[j]! ∧ l[j]! < l[k]!)) := by
    constructor
    · intro h i _ j _ k _ t ht hij hjk hkt
      exact h i j k t hij hjk hkt (Finset.mem_range.mp ht)
    · intro h i j k t hij hjk hkt ht
      exact h i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega))
        k (Finset.mem_range.mpr (by omega)) t (Finset.mem_range.mpr ht) hij hjk hkt
  exact decidable_of_iff _ hiff.symm

private lemma avoids1342_perm_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    AvoidsPattern p ![1, 3, 4, 2] ↔ Avoids1342 (List.ofFn (fun i : Fin n => (p i).1)) := by
  set l := List.ofFn (fun i : Fin n => (p i).1)
  have hlen : l.length = n := List.length_ofFn
  have hget : ∀ (x : ℕ) (hx : x < n), l[x]! = (p ⟨x, hx⟩).1 := fun x hx => by
    simp [l, hx]
  constructor
  · intro hp i j k t hij hjk hkt ht ⟨h1, h2, h3⟩
    apply hp
    have hi : i < n := by omega
    have hj : j < n := by omega
    have hk : k < n := by omega
    have htn : t < n := by omega
    rw [hget i hi, hget t htn] at h1
    rw [hget t htn, hget j hj] at h2
    rw [hget j hj, hget k hk] at h3
    let f : Fin 4 → Fin n := ![⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨t, htn⟩]
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono f hf, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [f] <;> omega
  · rintro hl ⟨pos, hpos⟩
    have hi0 : (pos 0).1 < (pos 1).1 := pos.strictMono (by decide)
    have hi1 : (pos 1).1 < (pos 2).1 := pos.strictMono (by decide)
    have hi2 : (pos 2).1 < (pos 3).1 := pos.strictMono (by decide)
    have h03 : (p (pos 0)).1 < (p (pos 3)).1 := (hpos 0 3).mpr (by decide)
    have h31 : (p (pos 3)).1 < (p (pos 1)).1 := (hpos 3 1).mpr (by decide)
    have h12 : (p (pos 1)).1 < (p (pos 2)).1 := (hpos 1 2).mpr (by decide)
    apply hl (pos 0).1 (pos 1).1 (pos 2).1 (pos 3).1 hi0 hi1 hi2 (by rw [hlen]; exact (pos 3).isLt)
    rw [hget _ (pos 0).isLt, hget _ (pos 3).isLt, hget _ (pos 1).isLt, hget _ (pos 2).isLt]
    exact ⟨h03, h31, h12⟩

private lemma perm_range_iff {n : ℕ} (l : List ℕ) :
    l.Perm (List.range n) ↔ l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n := by
  constructor
  · intro hp
    exact ⟨hp.length_eq.trans (List.length_range), hp.nodup_iff.mpr List.nodup_range,
      fun x hx => List.mem_range.mp (hp.mem_iff.mp hx)⟩
  · rintro ⟨hlen, hnd, hlt⟩
    refine List.perm_ext_iff_of_nodup hnd List.nodup_range |>.mpr ?_
    have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : (Finset.range n).card ≤ l.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
    have hset : l.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub hcard
    intro x
    rw [← List.mem_toFinset, hset, Finset.mem_range, List.mem_range]

private noncomputable def permEquivList (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {l : List ℕ // l.Perm (List.range n)} where
  toFun := fun p =>
    ⟨List.ofFn (fun i : Fin n => (p i).1), (perm_range_iff _).mpr
      ⟨List.length_ofFn,
       (List.nodup_ofFn.mpr (fun a b h => p.injective (Fin.ext h))),
       fun x hx => by
         rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
         exact (p i).isLt⟩⟩
  invFun := fun ⟨l, hl⟩ =>
    have hpr := (perm_range_iff l).mp hl
    let f : Fin n → Fin n := fun i => ⟨l[i.1]'(by omega), hpr.2.2 _ (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := fun i j hij => by
      have : l[i.1]'(by omega) = l[j.1]'(by omega) := congrArg Fin.val hij
      exact Fin.ext (hpr.2.1.getElem_inj_iff.mp this)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  left_inv := fun p => by
    ext i : 1
    simp [Equiv.ofBijective]
  right_inv := fun ⟨l, hl⟩ => by
    apply Subtype.ext
    have hpr := (perm_range_iff l).mp hl
    apply List.ext_getElem
    · simp [hpr.1]
    · intro k hk1 hk2
      simp [Equiv.ofBijective]

private noncomputable def avEquivList (n : ℕ) :
    {perm : Equiv.Perm (Fin n) // AvoidsPattern perm ![1, 3, 4, 2]} ≃
      {l : List ℕ // l.Perm (List.range n) ∧ Avoids1342 l} where
  toFun := fun ⟨p, hp⟩ => ⟨(permEquivList n p).1, (permEquivList n p).2, (avoids1342_perm_iff p).mp hp⟩
  invFun := fun ⟨l, hperm, hav⟩ =>
    let p := (permEquivList n).symm ⟨l, hperm⟩
    ⟨p, (avoids1342_perm_iff p).mpr (by
      have h : (permEquivList n p).1 = l :=
        congrArg Subtype.val ((permEquivList n).apply_symm_apply ⟨l, hperm⟩)
      dsimp [permEquivList] at h
      rwa [h])⟩
  left_inv := fun ⟨p, _⟩ => Subtype.ext ((permEquivList n).left_inv p)
  right_inv := fun ⟨l, hperm, _⟩ => by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((permEquivList n).apply_symm_apply ⟨l, hperm⟩)

end PermList

section SkewAndSlots

def IsSkewCut (l : List ℕ) (c : ℕ) : Prop :=
  ∀ i j : ℕ, i < c → c ≤ j → j < l.length → l[j]! < l[i]!

instance (l : List ℕ) (c : ℕ) : Decidable (IsSkewCut l c) := by
  unfold IsSkewCut
  have hiff : (∀ i j : ℕ, i < c → c ≤ j → j < l.length → l[j]! < l[i]!) ↔
      (∀ i ∈ Finset.range c, ∀ j ∈ Finset.Ico c l.length, l[j]! < l[i]!) := by
    constructor
    · intro h i hi j hj
      exact h i j (Finset.mem_range.mp hi) (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    · intro h i j hic hcj hjl
      exact h i (Finset.mem_range.mpr hic) j (Finset.mem_Ico.mpr ⟨hcj, hjl⟩)
  exact decidable_of_iff _ hiff.symm

def IsSkewIndec (l : List ℕ) : Prop :=
  1 ≤ l.length ∧ ∀ c : ℕ, 0 < c → c < l.length → ¬ IsSkewCut l c

instance (l : List ℕ) : Decidable (IsSkewIndec l) := by
  unfold IsSkewIndec
  have hiff : (∀ c : ℕ, 0 < c → c < l.length → ¬ IsSkewCut l c) ↔
      (∀ c ∈ Finset.Ico 1 l.length, ¬ IsSkewCut l c) := by
    constructor
    · intro h c hc; exact h c (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2
    · intro h c hc1 hc2; exact h c (Finset.mem_Ico.mpr ⟨hc1, hc2⟩)
  exact decidable_of_iff (1 ≤ l.length ∧ ∀ c ∈ Finset.Ico 1 l.length, ¬ IsSkewCut l c)
    (and_congr_right fun _ => hiff.symm)

def validSlots (q : List ℕ) : List ℕ :=
  ((List.range q.length).map (· + 1)).filter
    (fun k => decide (Avoids1342 (q.take k ++ q.length :: q.drop k)))

def slots (q : List ℕ) : ℕ := (validSlots q).length

private lemma getElem_bang_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private lemma perm_range_skew_cut_values {n c : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) (hc : c ≤ n) (hcut : IsSkewCut l c) :
    (∀ i < c, n - c ≤ l[i]!) ∧ (∀ j, c ≤ j → j < n → l[j]! < n - c) := by
  have hpr := (perm_range_iff l).mp hperm
  have hlen : l.length = n := hpr.1
  have htake_perm : (l.take c).Nodup := hpr.2.1.sublist (List.take_sublist c l)
  have hdrop_perm : (l.drop c).Nodup := hpr.2.1.sublist (List.drop_sublist c l)
  have hlt_all : ∀ j, c ≤ j → j < n → ∀ i < c, l[j]! < l[i]! :=
    fun j hcj hjn i hic => hcut i j hic hcj (by omega)
  have hdrop_lt : ∀ j, c ≤ j → j < n → l[j]! < n - c := by
    intro j hcj hjn
    have hj_len : j < l.length := by omega
    have hsub : (l.take c).toFinset ⊆ Finset.Ico (l[j] + 1) n := by
      intro x hx
      rw [List.mem_toFinset, List.mem_take_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hi_len : i < l.length := by omega
      have hic : i < c := by omega
      rw [Finset.mem_Ico]
      refine ⟨?_, hpr.2.2 _ (List.getElem_mem hi_len)⟩
      have hlt := hlt_all j hcj hjn i hic
      rw [getElem_bang_eq hi_len, getElem_bang_eq hj_len] at hlt
      omega
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup htake_perm, List.length_take, hlen, min_eq_left hc,
      Nat.card_Ico] at hcard
    have hj_lt := hpr.2.2 _ (List.getElem_mem hj_len)
    rw [getElem_bang_eq hj_len]
    omega
  have htake_ge : ∀ i < c, n - c ≤ l[i]! := by
    intro i hic
    have hi_len : i < l.length := by omega
    have hsub : (l.drop c).toFinset ⊆ Finset.range l[i] := by
      intro y hy
      rw [List.mem_toFinset, List.mem_drop_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hcj_len : c + j < l.length := by omega
      rw [Finset.mem_range]
      have hlt := hlt_all (c + j) (by omega) (by omega) i hic
      rw [getElem_bang_eq hi_len, getElem_bang_eq hcj_len] at hlt
      exact hlt
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hdrop_perm, List.length_drop, hlen, Finset.card_range] at hcard
    rwa [getElem_bang_eq hi_len]
  exact ⟨htake_ge, hdrop_lt⟩

private lemma skew_cut_decompose {n c : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) (hc : c ≤ n) (hcut : IsSkewCut l c) :
    ((l.take c).map (· - (n - c))).Perm (List.range c) ∧
    (l.drop c).Perm (List.range (n - c)) := by
  have hpr := (perm_range_iff l).mp hperm
  have hlen : l.length = n := hpr.1
  have ⟨htake_ge, hdrop_lt⟩ := perm_range_skew_cut_values hperm hc hcut
  constructor
  · rw [perm_range_iff]
    refine ⟨by simp [hlen, hc], ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (hpr.2.1.sublist (List.take_sublist c l))
      intro x hx y hy heq
      rw [List.mem_take_iff_getElem] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy with ⟨j, hj, rfl⟩
      have hi_len : i < l.length := by omega
      have hj_len : j < l.length := by omega
      have hi' := htake_ge i (by omega)
      have hj' := htake_ge j (by omega)
      rw [getElem_bang_eq hi_len] at hi'
      rw [getElem_bang_eq hj_len] at hj'
      omega
    · intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [List.mem_take_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hi_len : i < l.length := by omega
      have := hpr.2.2 _ (List.getElem_mem hi_len)
      omega
  · rw [perm_range_iff]
    refine ⟨by simp [hlen], hpr.2.1.sublist (List.drop_sublist c l), ?_⟩
    intro y hy
    rw [List.mem_drop_iff_getElem] at hy
    rcases hy with ⟨j, hj, rfl⟩
    have hcj_len : c + j < l.length := by omega
    have := hdrop_lt (c + j) (by omega) (by omega)
    rwa [getElem_bang_eq hcj_len] at this

private lemma skew_sum_perm_range {m r : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r)) :
    (P.map (· + r) ++ Q).Perm (List.range (m + r)) := by
  rw [perm_range_iff]
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  refine ⟨by simp [hPr.1, hQr.1], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hPr.2.1.map (fun a b h => by omega), hQr.2.1, fun x hx y hy heq => ?_⟩
    subst heq
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    have := hQr.2.2 _ hy
    omega
  · intro x hx
    rw [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · have := hPr.2.2 a ha; omega
    · have := hQr.2.2 x hx; omega

private lemma skew_sum_isSkewCut {m r : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r)) :
    IsSkewCut (P.map (· + r) ++ Q) m := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  intro i j him hmj hjlen
  have hj1 : j - m < Q.length := by simp [hPr.1] at hjlen; omega
  have hleft : (P.map (· + r) ++ Q)[i]! = P[i]'(by omega) + r := by
    rw [getElem_bang_eq (by simp [hPr.1, hQr.1]; omega)]
    rw [List.getElem_append_left (by simp [hPr.1]; omega), List.getElem_map]
  have hright : (P.map (· + r) ++ Q)[j]! = Q[j - m]'hj1 := by
    rw [getElem_bang_eq hjlen, List.getElem_append_right (by simp [hPr.1]; omega)]
    simp [hPr.1]
  rw [hleft, hright]
  have := hQr.2.2 _ (List.getElem_mem hj1)
  omega

private lemma skew_sum_avoids1342 {m r : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r)) :
    Avoids1342 (P.map (· + r) ++ Q) ↔ Avoids1342 P ∧ Avoids1342 Q := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  set L := P.map (· + r) ++ Q
  have hlenL : L.length = m + r := by simp [L, hPr.1, hQr.1]
  have hgetL_left : ∀ i < m, L[i]! = P[i]! + r := fun i hi => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_left (by simp [hPr.1]; omega), List.getElem_map]
  have hgetL_right : ∀ j < r, L[m + j]! = Q[j]! := fun j hj => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    simp [L, hPr.1]
  constructor
  · intro hL
    constructor
    · intro i j k t hij hjk hkt ht ⟨h1, h2, h3⟩
      rw [hPr.1] at ht
      apply hL i j k t hij hjk hkt (by omega)
      rw [hgetL_left i (by omega), hgetL_left j (by omega), hgetL_left k (by omega),
        hgetL_left t ht]
      omega
    · intro i j k t hij hjk hkt ht ⟨h1, h2, h3⟩
      rw [hQr.1] at ht
      apply hL (m + i) (m + j) (m + k) (m + t) (by omega) (by omega) (by omega) (by omega)
      rw [hgetL_right i (by omega), hgetL_right j (by omega), hgetL_right k (by omega),
        hgetL_right t ht]
      exact ⟨h1, h2, h3⟩
  · rintro ⟨hAP, hAQ⟩ i j k t hij hjk hkt ht ⟨h1, h2, h3⟩
    by_cases htm : t < m
    · apply hAP i j k t hij hjk hkt (by rw [hPr.1]; exact htm)
      rw [hgetL_left i (by omega)] at h1
      rw [hgetL_left t htm] at h1 h2
      rw [hgetL_left j (by omega)] at h2 h3
      rw [hgetL_left k (by omega)] at h3
      omega
    · by_cases him : m ≤ i
      · apply hAQ (i - m) (j - m) (k - m) (t - m) (by omega) (by omega) (by omega) (by omega)
        have hi' : L[i]! = Q[i - m]! := by
          simpa [show m + (i - m) = i by omega] using hgetL_right (i - m) (by omega)
        have hj' : L[j]! = Q[j - m]! := by
          simpa [show m + (j - m) = j by omega] using hgetL_right (j - m) (by omega)
        have hk' : L[k]! = Q[k - m]! := by
          simpa [show m + (k - m) = k by omega] using hgetL_right (k - m) (by omega)
        have ht' : L[t]! = Q[t - m]! := by
          simpa [show m + (t - m) = t by omega] using hgetL_right (t - m) (by omega)
        rw [hi'] at h1
        rw [ht'] at h1 h2
        rw [hj'] at h2 h3
        rw [hk'] at h3
        exact ⟨h1, h2, h3⟩
      · have hilt : i < m := by omega
        have hli : r ≤ L[i]! := by
          rw [hgetL_left i hilt]; omega
        have hlt : L[t]! < r := by
          have := hgetL_right (t - m) (by omega)
          rw [show m + (t - m) = t by omega] at this
          rw [this, getElem_bang_eq (by omega)]
          exact hQr.2.2 _ (List.getElem_mem _)
        omega

private lemma avoids1342_insert_last_iff_left_right {n k : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) (hk : k ≤ n) :
    Avoids1342 (l.take k ++ n :: l.drop k) ↔
      Avoids1342 l ∧ ∀ i j t : ℕ, i < j → j < k → k ≤ t → t < n →
        ¬ (l[i]! < l[t]! ∧ l[t]! < l[j]!) := by
  have hpr := (perm_range_iff l).mp hperm
  have hlen : l.length = n := hpr.1
  set l' := l.take k ++ n :: l.drop k
  have htake_len : (l.take k).length = k := by simp [hlen, hk]
  have hlen' : l'.length = n + 1 := by
    simp [l', List.length_append, htake_len, List.length_drop, hlen]; omega
  have hget_lt : ∀ i < k, l'[i]! = l[i]! := fun i hi => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_left (by omega)]
    simp [List.getElem_take]
  have hget_k : l'[k]! = n := by
    rw [getElem_bang_eq (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp [htake_len]
  have hget_gt : ∀ t, k ≤ t → t < n → l'[t + 1]! = l[t]! := fun t hkt htn => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_right (by omega)]
    have hidx : t + 1 - (l.take k).length = (t - k) + 1 := by omega
    have hcongr : ∀ {a b : ℕ} (ha : a < (n :: l.drop k).length) (hb : b < (n :: l.drop k).length),
        a = b → (n :: l.drop k)[a]'ha = (n :: l.drop k)[b]'hb := fun _ _ h => by subst h; rfl
    rw [hcongr _ (by simp [hlen]; omega) hidx, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  have hlt_n : ∀ idx < n, l[idx]! < n := fun idx hidx => by
    rw [getElem_bang_eq (by omega)]
    exact hpr.2.2 _ (List.getElem_mem _)
  constructor
  · intro hl'
    constructor
    · intro i j x t hij hjx hxt ht ⟨h1, h2, h3⟩
      rw [hlen] at ht
      by_cases hxk : x < k
      · have htk : t < k := by
          by_contra hkt
          push Not at hkt
          apply hl' i j k (t + 1) hij (by omega) (by omega) (by omega)
          rw [hget_lt i (by omega), hget_lt j (by omega), hget_k, hget_gt t hkt ht]
          exact ⟨h1, h2, hlt_n j (by omega)⟩
        apply hl' i j x t hij hjx hxt (by omega)
        rw [hget_lt i (by omega), hget_lt j (by omega), hget_lt x hxk, hget_lt t htk]
        exact ⟨h1, h2, h3⟩
      · by_cases hjk : j < k
        · apply hl' i j (x + 1) (t + 1) hij (by omega) (by omega) (by omega)
          rw [hget_lt i (by omega), hget_lt j hjk, hget_gt x (by omega) (by omega), hget_gt t (by omega) ht]
          exact ⟨h1, h2, h3⟩
        · by_cases hik : i < k
          · apply hl' i (j + 1) (x + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
            rw [hget_lt i hik, hget_gt j (by omega) (by omega), hget_gt x (by omega) (by omega),
              hget_gt t (by omega) ht]
            exact ⟨h1, h2, h3⟩
          · apply hl' (i + 1) (j + 1) (x + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
            rw [hget_gt i (by omega) (by omega), hget_gt j (by omega) (by omega),
              hget_gt x (by omega) (by omega), hget_gt t (by omega) ht]
            exact ⟨h1, h2, h3⟩
    · intro i j t hij hjk hkt htn ⟨h1, h2⟩
      apply hl' i j k (t + 1) hij hjk (by omega) (by omega)
      rw [hget_lt i (by omega), hget_lt j hjk, hget_k, hget_gt t hkt htn]
      exact ⟨h1, h2, hlt_n j (by omega)⟩
  · rintro ⟨hl, hno⟩ i j x t hij hjx hxt ht ⟨h1, h2, h3⟩
    rw [hlen'] at ht
    by_cases hix : i = k ∨ j = k ∨ x = k ∨ t = k
    · rcases hix with rfl | rfl | rfl | rfl
      · rw [hget_k] at h1
        have : l'[t]! < n := by
          rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)]
          exact hlt_n (t - 1) (by omega)
        omega
      · rw [hget_k] at h3
        have : l'[x]! < n := by
          rw [show x = (x - 1) + 1 by omega, hget_gt (x - 1) (by omega) (by omega)]
          exact hlt_n (x - 1) (by omega)
        omega
      · rw [hget_lt i (by omega)] at h1
        rw [hget_lt j (by omega)] at h2
        rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)] at h1 h2
        exact hno i j (t - 1) hij (by omega) (by omega) (by omega) ⟨h1, h2⟩
      · rw [hget_k] at h2
        rw [hget_lt j (by omega)] at h2
        have := hlt_n j (by omega)
        omega
    · have hi' : i < k ∨ k < i := by omega
      have hj' : j < k ∨ k < j := by omega
      have hx' : x < k ∨ k < x := by omega
      have ht' : t < k ∨ k < t := by omega
      rcases ht' with htk | hkt
      · apply hl i j x t hij hjx hxt (by omega)
        rw [hget_lt i (by omega)] at h1
        rw [hget_lt t htk] at h1 h2
        rw [hget_lt j (by omega)] at h2 h3
        rw [hget_lt x (by omega)] at h3
        exact ⟨h1, h2, h3⟩
      · rcases hx' with hxk | hkx
        · apply hl i j x (t - 1) hij hjx (by omega) (by omega)
          rw [hget_lt i (by omega)] at h1
          rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)] at h1 h2
          rw [hget_lt j (by omega)] at h2 h3
          rw [hget_lt x hxk] at h3
          exact ⟨h1, h2, h3⟩
        · rcases hj' with hjk | hkj
          · apply hl i j (x - 1) (t - 1) hij (by omega) (by omega) (by omega)
            rw [hget_lt i (by omega)] at h1
            rw [hget_lt j hjk] at h2 h3
            rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)] at h1 h2
            rw [show x = (x - 1) + 1 by omega, hget_gt (x - 1) (by omega) (by omega)] at h3
            exact ⟨h1, h2, h3⟩
          · rcases hi' with hik | hki
            · apply hl i (j - 1) (x - 1) (t - 1) (by omega) (by omega) (by omega) (by omega)
              rw [hget_lt i hik] at h1
              rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)] at h1 h2
              rw [show j = (j - 1) + 1 by omega, hget_gt (j - 1) (by omega) (by omega)] at h2 h3
              rw [show x = (x - 1) + 1 by omega, hget_gt (x - 1) (by omega) (by omega)] at h3
              exact ⟨h1, h2, h3⟩
            · apply hl (i - 1) (j - 1) (x - 1) (t - 1) (by omega) (by omega) (by omega) (by omega)
              rw [show i = (i - 1) + 1 by omega, hget_gt (i - 1) (by omega) (by omega)] at h1
              rw [show t = (t - 1) + 1 by omega, hget_gt (t - 1) (by omega) (by omega)] at h1 h2
              rw [show j = (j - 1) + 1 by omega, hget_gt (j - 1) (by omega) (by omega)] at h2 h3
              rw [show x = (x - 1) + 1 by omega, hget_gt (x - 1) (by omega) (by omega)] at h3
              exact ⟨h1, h2, h3⟩

private lemma perm_insert_range {n k : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) :
    (l.take k ++ n :: l.drop k).Perm (List.range (n + 1)) := by
  have h1 : (l.take k ++ n :: l.drop k).Perm (n :: (l.take k ++ l.drop k)) := List.perm_middle
  rw [List.take_append_drop] at h1
  refine h1.trans ?_
  rw [List.range_succ]
  exact (List.Perm.cons n hperm).trans (by simpa using List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))

private lemma validSlots_skew_sum {m r : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r))
    (hAP : Avoids1342 P) (hAQ : Avoids1342 Q) :
    validSlots (P.map (· + r) ++ Q) = validSlots P ++ (validSlots Q).map (· + m) := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  set L := P.map (· + r) ++ Q
  have hPL : (P.map (· + r)).length = m := by simp [hPr.1]
  have hlen : L.length = m + r := by simp [L, hPr.1, hQr.1]
  have hpermL : L.Perm (List.range (m + r)) := skew_sum_perm_range hP hQ
  have hAL : Avoids1342 L := (skew_sum_avoids1342 hP hQ).mpr ⟨hAP, hAQ⟩
  have hgetL_left : ∀ i < m, L[i]! = P[i]! + r := fun i hi => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_left (by omega), List.getElem_map]
  have hgetL_right : ∀ j < r, L[m + j]! = Q[j]! := fun j hj => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    simp [L, hPr.1]
  have hQlt : ∀ j < r, Q[j]! < r := fun j hj => by
    rw [getElem_bang_eq (by omega)]
    exact hQr.2.2 _ (List.getElem_mem _)
  unfold validSlots
  rw [hlen, List.range_add, List.map_append, List.filter_append]
  congr 1
  · conv_rhs => rw [hPr.1]
    apply List.filter_congr
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have h1 := avoids1342_insert_last_iff_left_right hpermL (k := i + 1) (by omega)
    have h2 := avoids1342_insert_last_iff_left_right hP (k := i + 1) (by omega)
    have hiff : Avoids1342 (L.take (i + 1) ++ (m + r) :: L.drop (i + 1)) ↔
        Avoids1342 (P.take (i + 1) ++ m :: P.drop (i + 1)) := by
      rw [h1, h2]
      simp only [hAL, hAP, true_and]
      constructor
      · intro h x y t hxy hyi hit htm ⟨hxt, hty⟩
        apply h x y t hxy hyi hit (by omega)
        rw [hgetL_left x (by omega), hgetL_left y (by omega), hgetL_left t htm]
        omega
      · intro h x y t hxy hyi hit htmr ⟨hxt, hty⟩
        by_cases htm : t < m
        · apply h x y t hxy hyi hit htm
          rw [hgetL_left x (by omega)] at hxt
          rw [hgetL_left y (by omega)] at hty
          rw [hgetL_left t htm] at hxt hty
          omega
        · have hrx : r ≤ L[x]! := by rw [hgetL_left x (by omega)]; omega
          have htr : L[t]! < r := by
            have := hgetL_right (t - m) (by omega)
            rw [show m + (t - m) = t by omega] at this
            rw [this]
            exact hQlt (t - m) (by omega)
          omega
    exact decide_eq_decide.mpr hiff
  · rw [List.map_map]
    have hleft_comm : (List.range r).map ((fun x => x + 1) ∘ (fun y => m + y)) =
        ((List.range r).map (· + 1)).map (· + m) := by
      rw [List.map_map]; congr 1; funext x; dsimp; omega
    rw [hleft_comm, List.filter_map]
    conv_rhs => rw [hQr.1]
    congr 1
    apply List.filter_congr
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have h1 := avoids1342_insert_last_iff_left_right hpermL (k := i + 1 + m) (by omega)
    have h2 := avoids1342_insert_last_iff_left_right hQ (k := i + 1) (by omega)
    have hiff : Avoids1342 (L.take (i + 1 + m) ++ (m + r) :: L.drop (i + 1 + m)) ↔
        Avoids1342 (Q.take (i + 1) ++ r :: Q.drop (i + 1)) := by
      rw [h1, h2]
      simp only [hAL, hAQ, true_and]
      constructor
      · intro h x y t hxy hyi hit htr ⟨hxt, hty⟩
        apply h (m + x) (m + y) (m + t) (by omega) (by omega) (by omega) (by omega)
        rw [hgetL_right x (by omega), hgetL_right y (by omega), hgetL_right t htr]
        exact ⟨hxt, hty⟩
      · intro h x y t hxy hyi hit htmr ⟨hxt, hty⟩
        by_cases hxm : x < m
        · have hrx : r ≤ L[x]! := by rw [hgetL_left x hxm]; omega
          have htr : L[t]! < r := by
            have := hgetL_right (t - m) (by omega)
            rw [show m + (t - m) = t by omega] at this
            rw [this]
            exact hQlt (t - m) (by omega)
          omega
        · apply h (x - m) (y - m) (t - m) (by omega) (by omega) (by omega) (by omega)
          have hx' := hgetL_right (x - m) (by omega)
          have hy' := hgetL_right (y - m) (by omega)
          have ht' := hgetL_right (t - m) (by omega)
          rw [show m + (x - m) = x by omega] at hx'
          rw [show m + (y - m) = y by omega] at hy'
          rw [show m + (t - m) = t by omega] at ht'
          rw [hx'] at hxt
          rw [hy'] at hty
          rw [ht'] at hxt hty
          exact ⟨hxt, hty⟩
    exact decide_eq_decide.mpr hiff

private lemma slots_skew_sum {m r : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r))
    (hAP : Avoids1342 P) (hAQ : Avoids1342 Q) :
    slots (P.map (· + r) ++ Q) = slots P + slots Q := by
  simp [slots, validSlots_skew_sum hP hQ hAP hAQ]

private lemma avoids1342_append_max {n : ℕ} {l : List ℕ}
    (hperm : l.Perm (List.range n)) :
    Avoids1342 (l ++ [n]) ↔ Avoids1342 l := by
  have hpr := (perm_range_iff l).mp hperm
  have htake : l ++ [n] = l.take n ++ n :: l.drop n := by
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  rw [htake, avoids1342_insert_last_iff_left_right hperm le_rfl]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i j t _ _ hkt ht => by omega⟩⟩

private lemma mem_validSlots_iff {n k : ℕ} {q : List ℕ} (hq : q.length = n) :
    k ∈ validSlots q ↔ 1 ≤ k ∧ k ≤ n ∧ Avoids1342 (q.take k ++ n :: q.drop k) := by
  unfold validSlots
  rw [List.mem_filter, List.mem_map, decide_eq_true_eq, hq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hav⟩
    rw [List.mem_range] at hi
    exact ⟨by omega, by omega, hav⟩
  · rintro ⟨hk1, hkn, hav⟩
    exact ⟨⟨k - 1, List.mem_range.mpr (by omega), by omega⟩, hav⟩

private lemma validSlots_pairwise_lt (q : List ℕ) : (validSlots q).Pairwise (· < ·) := by
  unfold validSlots
  refine List.Pairwise.filter _ ?_
  exact List.pairwise_lt_range.map (· + 1) (fun a b h => by omega)

private lemma filter_le_pairwise_len {l : List ℕ} (hp : l.Pairwise (· < ·))
    {r : ℕ} (hr : r < l.length) :
    (l.filter (fun x => decide (x ≤ l[r]))).length = r + 1 := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    cases r with
    | zero =>
      have hnil : t.filter (fun x => decide (x ≤ a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := (List.pairwise_cons.mp hp).1 x hx
        simp; omega
      simp [hnil]
    | succ r =>
      have hr' : r < t.length := by simp at hr; omega
      have ha : a ≤ t[r]'hr' := ((List.pairwise_cons.mp hp).1 (t[r]'hr') (List.getElem_mem hr')).le
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true ha, ↓reduceIte,
        List.length_cons]
      congr 1
      exact ih (List.pairwise_cons.mp hp).2 hr'

private lemma validSlots_insert_indec {m : ℕ} {q : List ℕ}
    (hperm : q.Perm (List.range m)) (hm : 1 ≤ m) (hav : Avoids1342 q) (hind : IsSkewIndec q)
    {r : ℕ} (hr : r < slots q) :
    let k := (validSlots q)[r]
    slots (q.take k ++ m :: q.drop k) = r + 2 := by
  intro k
  have hpr := (perm_range_iff q).mp hperm
  have hlen : q.length = m := hpr.1
  have hk_mem : k ∈ validSlots q := List.getElem_mem hr
  obtain ⟨hk1, hkm, hav'⟩ := (mem_validSlots_iff hlen).mp hk_mem
  set q' := q.take k ++ m :: q.drop k
  have hperm' : q'.Perm (List.range (m + 1)) := perm_insert_range hperm
  have hlen' : q'.length = m + 1 := (perm_range_iff q').mp hperm' |>.1
  have htake_k : (q.take k).length = k := by simp [hlen, hkm]
  have hq'_lt : ∀ i < k, q'[i]! = q[i]! := fun i hi => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_left (by omega)]
    simp [List.getElem_take]
  have hq'_k : q'[k]! = m := by
    rw [getElem_bang_eq (by omega), List.getElem_append_right (by omega)]
    simp [htake_k]
  have hq'_gt : ∀ t, k ≤ t → t < m → q'[t + 1]! = q[t]! := fun t hkt htm => by
    rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
    rw [List.getElem_append_right (by omega)]
    have hidx : t + 1 - (q.take k).length = (t - k) + 1 := by omega
    have hcongr : ∀ {a b : ℕ} (ha : a < (m :: q.drop k).length) (hb : b < (m :: q.drop k).length),
        a = b → (m :: q.drop k)[a]'ha = (m :: q.drop k)[b]'hb := fun _ _ h => by subst h; rfl
    rw [hcongr _ (by simp [hlen]; omega) hidx, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  have hlt_m : ∀ i < m, q[i]! < m := fun i hi => by
    rw [getElem_bang_eq (by omega)]; exact hpr.2.2 _ (List.getElem_mem _)
  have hc_le : ∀ c, 1 ≤ c → c ≤ k →
      (Avoids1342 (q'.take c ++ (m + 1) :: q'.drop c) ↔ Avoids1342 (q.take c ++ m :: q.drop c)) := by
    intro c hc1 hck
    have h1 := avoids1342_insert_last_iff_left_right hperm' (by omega) (k := c)
    have h2 := avoids1342_insert_last_iff_left_right hperm (by omega) (k := c)
    rw [h1, h2]
    simp only [hav', hav, true_and]
    constructor
    · intro h i j t hij hjc hct htm ⟨h1, h2⟩
      by_cases htk : t < k
      · apply h i j t hij hjc hct (by omega)
        have hi_eq := hq'_lt i (by omega)
        have hj_eq := hq'_lt j (by omega)
        have ht_eq := hq'_lt t htk
        rw [hi_eq, hj_eq, ht_eq]
        exact ⟨h1, h2⟩
      · apply h i j (t + 1) hij hjc (by omega) (by omega)
        have hi_eq := hq'_lt i (by omega)
        have hj_eq := hq'_lt j (by omega)
        have ht_eq := hq'_gt t (by omega) htm
        rw [hi_eq, hj_eq, ht_eq]
        exact ⟨h1, h2⟩
    · intro h i j t hij hjc hct htm1 ⟨h1, h2⟩
      by_cases htk : t < k
      · apply h i j t hij hjc hct (by omega)
        have hi_eq := hq'_lt i (by omega)
        have hj_eq := hq'_lt j (by omega)
        have ht_eq := hq'_lt t htk
        rw [hi_eq] at h1
        rw [hj_eq] at h2
        rw [ht_eq] at h1 h2
        exact ⟨h1, h2⟩
      · by_cases hteq : t = k
        · subst hteq
          rw [hq'_lt j (by omega), hq'_k] at h2
          have := hlt_m j (by omega)
          omega
        · apply h i j (t - 1) hij hjc (by omega) (by omega)
          have hi_eq := hq'_lt i (by omega)
          have hj_eq := hq'_lt j (by omega)
          have ht_eq := hq'_gt (t - 1) (by omega) (by omega)
          rw [show (t - 1) + 1 = t by omega] at ht_eq
          rw [hi_eq] at h1
          rw [hj_eq] at h2
          rw [ht_eq] at h1 h2
          exact ⟨h1, h2⟩
  have hc_gt : ∀ c, k < c → c ≤ m → ¬ Avoids1342 (q'.take c ++ (m + 1) :: q'.drop c) := by
    intro c hkc hcm hc_av
    rw [avoids1342_insert_last_iff_left_right hperm' (by omega)] at hc_av
    have hno := hc_av.2
    have hS : (Finset.Ico (c - 1) m).Nonempty := ⟨c - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨l_star, hl_mem, hl_max⟩ := Finset.exists_max_image (Finset.Ico (c - 1) m) (fun l => q[l]!) hS
    rw [Finset.mem_Ico] at hl_mem
    by_cases hcase1 : ∃ i < k, q[i]! < q[l_star]!
    · rcases hcase1 with ⟨i, hik, hilt⟩
      apply hno i k (l_star + 1) hik hkc (by omega) (by omega)
      rw [hq'_lt i hik, hq'_k, hq'_gt l_star (by omega) hl_mem.2]
      exact ⟨hilt, hlt_m l_star hl_mem.2⟩
    · push Not at hcase1
      have hcase1' : ∀ i < k, q[l_star]! < q[i]! := fun i hik => by
        have hle := hcase1 i hik
        have hne : q[l_star]! ≠ q[i]! := by
          rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
          intro heq
          have := hpr.2.1.getElem_inj_iff.mp heq
          omega
        omega
      let T := (Finset.range (c - 1)).filter (fun j => q[l_star]! < q[j]!)
      have h0T : 0 ∈ T := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hcase1' 0 (by omega)⟩
      set j_star := T.max' ⟨0, h0T⟩
      have hj_mem := Finset.max'_mem T ⟨0, h0T⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj_mem
      have hj_max : ∀ t, j_star < t → t < c - 1 → q[t]! ≤ q[l_star]! := by
        intro t hjt htc
        by_contra hlt
        push Not at hlt
        have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htc, hlt⟩
        have := Finset.le_max' T t htT
        omega
      have hnot_cut : ¬ IsSkewCut q (j_star + 1) :=
        hind.2 (j_star + 1) (by omega) (by rw [hlen]; omega)
      unfold IsSkewCut at hnot_cut
      push Not at hnot_cut
      rcases hnot_cut with ⟨x, y, hx, hy, hylen, hxy⟩
      rw [hlen] at hylen
      have hxy_lt : q[x]! < q[y]! := by
        have hne : q[x]! ≠ q[y]! := by
          rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
          intro heq
          have := hpr.2.1.getElem_inj_iff.mp heq
          omega
        omega
      have hy_le : q[y]! ≤ q[l_star]! := by
        by_cases hyc : y < c - 1
        · exact hj_max y hy hyc
        · exact hl_max y (Finset.mem_Ico.mpr ⟨by omega, hylen⟩)
      have hx_lt : q[x]! < q[l_star]! := lt_of_lt_of_le hxy_lt hy_le
      have hj_gt : q[l_star]! < q[j_star]! := hj_mem.2
      have hx_ne_j : x < j_star := by
        by_contra hge
        have hxj : x = j_star := by omega
        rw [hxj] at hx_lt
        omega
      have hkx : k ≤ x := by
        by_contra hxk
        push Not at hxk
        have := hcase1' x hxk
        omega
      apply hno (x + 1) (j_star + 1) (l_star + 1) (by omega) (by omega) (by omega) (by omega)
      rw [hq'_gt x hkx (by omega), hq'_gt j_star (by omega) (by omega),
        hq'_gt l_star (by omega) hl_mem.2]
      exact ⟨hx_lt, hj_gt⟩
  have hlast : Avoids1342 (q'.take (m + 1) ++ (m + 1) :: q'.drop (m + 1)) := by
    have heq : q'.take (m + 1) ++ (m + 1) :: q'.drop (m + 1) = q' ++ [m + 1] := by
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    rw [heq, avoids1342_append_max hperm']
    exact hav'
  unfold slots validSlots
  rw [hlen', List.range_succ, List.map_append, List.map_singleton, List.filter_append,
    List.length_append]
  have hlast_f : ([m + 1].filter (fun c => decide (Avoids1342 (q'.take c ++ (m + 1) :: q'.drop c)))).length = 1 := by
    simp [hlast]
  rw [hlast_f]
  have hfilt : ((List.range m).map (· + 1)).filter
      (fun c => decide (Avoids1342 (q'.take c ++ (m + 1) :: q'.drop c))) =
      (validSlots q).filter (fun c => decide (c ≤ k)) := by
    unfold validSlots
    rw [hlen, List.filter_filter]
    apply List.filter_congr
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    by_cases hck : i + 1 ≤ k
    · simp only [decide_eq_true hck]
      exact decide_eq_decide.mpr (hc_le (i + 1) (by omega) hck)
    · have hklt : k < i + 1 := by omega
      simp only [decide_eq_false (by omega : ¬ (i + 1 ≤ k))]
      exact decide_eq_false (hc_gt (i + 1) hklt (by omega))
  rw [hfilt, filter_le_pairwise_len (validSlots_pairwise_lt q) hr]

end SkewAndSlots

section DPAndCount

abbrev AvList (n : ℕ) := {l : List ℕ // l.Perm (List.range n) ∧ Avoids1342 l}
abbrev IndecList (n : ℕ) := {l : List ℕ // l.Perm (List.range n) ∧ Avoids1342 l ∧ IsSkewIndec l}

private noncomputable def skewDecomposeEquiv (n : ℕ) (hn : 1 ≤ n) :
    AvList n ≃ Σ m : Fin n, AvList m.1 × IndecList (n - m.1) where
  toFun := fun ⟨l, hperm, hav⟩ =>
    let S := (Finset.range n).filter (IsSkewCut l)
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun _ _ hi _ _ => by omega⟩
    let m := S.max' ⟨0, h0S⟩
    have hm_mem := Finset.max'_mem S ⟨0, h0S⟩
    have hm_lt : m < n := (Finset.mem_filter.mp hm_mem).1 |> Finset.mem_range.mp
    have hm_cut : IsSkewCut l m := (Finset.mem_filter.mp hm_mem).2
    have hdec := skew_cut_decompose hperm hm_lt.le hm_cut
    have hvals := perm_range_skew_cut_values hperm hm_lt.le hm_cut
    have hlen : l.length = n := (perm_range_iff l).mp hperm |>.1
    let P := (l.take m).map (· - (n - m))
    let Q := l.drop m
    have hPQ_eq : P.map (· + (n - m)) ++ Q = l := by
      have hmap : P.map (· + (n - m)) = l.take m := by
        rw [List.map_map]
        trans (l.take m).map id
        · apply List.map_congr_left
          intro x hx
          rw [List.mem_take_iff_getElem] at hx
          rcases hx with ⟨i, hi, rfl⟩
          have hi_lt : i < m := by omega
          have := hvals.1 i hi_lt
          rw [getElem_bang_eq (by omega)] at this
          dsimp; omega
        · exact List.map_id _
      rw [hmap, List.take_append_drop]
    have hav_pq : Avoids1342 P ∧ Avoids1342 Q := by
      rw [← skew_sum_avoids1342 hdec.1 hdec.2, hPQ_eq]
      exact hav
    have hind_Q : IsSkewIndec Q := by
      refine ⟨by simp [Q, hlen]; omega, fun c hc1 hc2 => ?_⟩
      simp only [Q, List.length_drop, hlen] at hc2
      intro hcut_Q
      have hmc_cut : IsSkewCut l (m + c) := by
        intro i j himc hmcj hjlen
        by_cases him : i < m
        · exact hm_cut i j him (by omega) hjlen
        · have := hcut_Q (i - m) (j - m) (by omega) (by omega) (by simp [Q, hlen]; omega)
          have hi_eq : Q[i - m]! = l[i]! := by
            rw [getElem_bang_eq (by simp [Q, hlen]; omega), getElem_bang_eq hjlen |> fun _ => getElem_bang_eq (by omega)]
            simp [Q]; congr 1; omega
          have hj_eq : Q[j - m]! = l[j]! := by
            rw [getElem_bang_eq (by simp [Q, hlen]; omega), getElem_bang_eq hjlen]
            simp [Q]; congr 1; omega
          rwa [hi_eq, hj_eq] at this
      have hmem : m + c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmc_cut⟩
      have := Finset.le_max' S (m + c) hmem
      omega
    ⟨⟨m, hm_lt⟩, ⟨P, hdec.1, hav_pq.1⟩, ⟨Q, hdec.2, hav_pq.2, hind_Q⟩⟩
  invFun := fun ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, _⟩⟩ =>
    ⟨P.map (· + (n - m.1)) ++ Q,
     by simpa [show m.1 + (n - m.1) = n by omega] using skew_sum_perm_range hP hQ,
     (skew_sum_avoids1342 hP hQ).mpr ⟨hAP, hAQ⟩⟩
  left_inv := fun ⟨l, hperm, hav⟩ => by
    apply Subtype.ext
    dsimp only
    set S := (Finset.range n).filter (IsSkewCut l)
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun _ _ hi _ _ => by omega⟩
    set m := S.max' ⟨0, h0S⟩
    have hm_mem := Finset.max'_mem S ⟨0, h0S⟩
    have hm_lt : m < n := (Finset.mem_filter.mp hm_mem).1 |> Finset.mem_range.mp
    have hm_cut : IsSkewCut l m := (Finset.mem_filter.mp hm_mem).2
    have hvals := perm_range_skew_cut_values hperm hm_lt.le hm_cut
    have hlen : l.length = n := (perm_range_iff l).mp hperm |>.1
    have hmap : ((l.take m).map (· - (n - m))).map (· + (n - m)) = l.take m := by
      rw [List.map_map]
      trans (l.take m).map id
      · apply List.map_congr_left
        intro x hx
        rw [List.mem_take_iff_getElem] at hx
        rcases hx with ⟨i, hi, rfl⟩
        have := hvals.1 i (by omega)
        rw [getElem_bang_eq (by omega)] at this
        dsimp; omega
      · exact List.map_id _
    rw [hmap, List.take_append_drop]
  right_inv := fun ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hind_Q⟩⟩ => by
    set L := P.map (· + (n - m.1)) ++ Q
    have hPr := (perm_range_iff P).mp hP
    have hQr := (perm_range_iff Q).mp hQ
    have hlenL : L.length = n := by simp [L, hPr.1, hQr.1]
    set S := (Finset.range n).filter (IsSkewCut L)
    have hmS : m.1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨m.isLt, skew_sum_isSkewCut hP hQ⟩
    have h0S : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun _ _ hi _ _ => by omega⟩
    have hmax_le : S.max' ⟨0, h0S⟩ ≤ m.1 := by
      apply Finset.max'_le
      intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      by_contra hlt
      push Not at hlt
      have hcut_Q : IsSkewCut Q (c - m.1) := by
        intro i j hi hj hjlen
        have := hc.2 (m.1 + i) (m.1 + j) (by omega) (by omega) (by rw [hlenL]; rw [hQr.1] at hjlen; omega)
        have hi_eq : L[m.1 + i]! = Q[i]! := by
          rw [getElem_bang_eq (by rw [hlenL, hQr.1] at *; omega), getElem_bang_eq (by omega)]
          simp [L, hPr.1]
        have hj_eq : L[m.1 + j]! = Q[j]! := by
          rw [getElem_bang_eq (by rw [hlenL, hQr.1] at *; omega), getElem_bang_eq (by omega)]
          simp [L, hPr.1]
        rwa [hi_eq, hj_eq] at this
      exact hind_Q.2 (c - m.1) (by omega) (by rw [hQr.1]; omega) hcut_Q
    have hmax_eq : S.max' ⟨0, h0S⟩ = m.1 := le_antisymm hmax_le (Finset.le_max' S m.1 hmS)
    have hm_fin : (⟨S.max' ⟨0, h0S⟩, (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).1)⟩ : Fin n) = m :=
      Fin.ext hmax_eq
    dsimp only
    refine Sigma.ext hm_fin ?_
    have hPL : (P.map (· + (n - m.1))).length = m.1 := by simp [hPr.1]
    have htakeL : L.take m.1 = P.map (· + (n - m.1)) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdropL : L.drop m.1 = Q := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    have hP_eq : ((L.take m.1).map (· - (n - m.1))) = P := by
      rw [htakeL, List.map_map]
      trans P.map id
      · apply List.map_congr_left
        intro x _; dsimp; omega
      · exact List.map_id P
    have hpair_eq : ∀ (m' : Fin n) (hm' : m' = m)
        (a : AvList m'.1 × IndecList (n - m'.1)) (b : AvList m.1 × IndecList (n - m.1)),
        a.1.1 = b.1.1 → a.2.1 = b.2.1 → HEq a b := by
      intro m' hm' a b ha hb
      subst hm'
      rw [heq_iff_eq]
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    exact hpair_eq _ hm_fin _ _
      (by change List.map (· - (n - S.max' ⟨0, h0S⟩)) (List.take (S.max' ⟨0, h0S⟩) L) = P
          rw [hmax_eq]; exact hP_eq)
      (by change List.drop (S.max' ⟨0, h0S⟩) L = Q
          rw [hmax_eq]; exact hdropL)

private lemma slots_pos_of_indec {n : ℕ} (q : IndecList n) : 0 < slots q.1 := by
  have hpr := (perm_range_iff q.1).mp q.2.1
  have hmem : n ∈ validSlots q.1 := by
    rw [mem_validSlots_iff hpr.1]
    have h1n : 1 ≤ n := by rw [← hpr.1]; exact q.2.2.2.1
    refine ⟨h1n, le_rfl, ?_⟩
    have heq : q.1.take n ++ n :: q.1.drop n = q.1 ++ [n] := by
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    rw [heq]
    exact (avoids1342_append_max q.2.1).mpr q.2.2.1
  exact List.length_pos_of_mem hmem

def combineList (r k : ℕ) (P Q : List ℕ) : List ℕ :=
  P.map (· + r) ++ (Q.take k ++ (P.length + r) :: Q.drop k)

private lemma combineList_perm {m r k : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r)) :
    (combineList r k P Q).Perm (List.range (m + r + 1)) := by
  have hPr := (perm_range_iff P).mp hP
  unfold combineList
  rw [hPr.1]
  have hQins : (Q.take k ++ (m + r) :: Q.drop k).Perm ((m + r) :: Q) := by
    refine List.perm_middle.trans ?_
    rw [List.take_append_drop]
  have hL : (P.map (· + r) ++ (Q.take k ++ (m + r) :: Q.drop k)).Perm
      (P.map (· + r) ++ ((m + r) :: Q)) := List.Perm.append_left _ hQins
  refine hL.trans ?_
  have hL2 : (P.map (· + r) ++ ((m + r) :: Q)).Perm ((m + r) :: (P.map (· + r) ++ Q)) :=
    List.perm_middle
  refine hL2.trans ?_
  rw [List.range_succ]
  exact ((List.Perm.cons (m + r) (skew_sum_perm_range hP hQ)).trans
    (by simpa using List.perm_append_comm (l₁ := [m + r]) (l₂ := List.range (m + r))))

private lemma combineList_get_left {m r k : ℕ} {P Q : List ℕ} (hP : P.length = m)
    {i : ℕ} (hi : i < m) : (combineList r k P Q)[i]! = P[i]! + r := by
  have hPL : (P.map (· + r)).length = m := by simp [hP]
  have hiL : i < (combineList r k P Q).length := by simp [combineList, hP]; omega
  rw [getElem_bang_eq hiL, getElem_bang_eq (by omega)]
  have hiL' : i < (P.map (· + r) ++ (Q.take k ++ (P.length + r) :: Q.drop k)).length := hiL
  change (P.map (· + r) ++ (Q.take k ++ (P.length + r) :: Q.drop k))[i]'hiL' = P[i] + r
  rw [List.getElem_append_left (by omega), List.getElem_map]

private lemma combineList_get_right {m r k : ℕ} {P Q : List ℕ}
    (hP : P.length = m) (hQ : Q.Perm (List.range r)) (hk : k ≤ r) {u : ℕ} (hu : u < r + 1) :
    (combineList r k P Q)[m + u]! =
      if (Q.take k ++ r :: Q.drop k)[u]! = r then m + r else (Q.take k ++ r :: Q.drop k)[u]! := by
  have hQr := (perm_range_iff Q).mp hQ
  have hPL : (P.map (· + r)).length = m := by simp [hP]
  have hQlen : (Q.take k ++ (m + r) :: Q.drop k).length = r + 1 := by
    simp [List.length_take, List.length_drop, hQr.1]; omega
  have hQ'len : (Q.take k ++ r :: Q.drop k).length = r + 1 := by
    simp [List.length_take, List.length_drop, hQr.1]; omega
  have htake : (Q.take k).length = k := by simp [hQr.1, hk]
  have hmuL : m + u < (combineList r k P Q).length := by simp [combineList, hPL]; omega
  rw [getElem_bang_eq hmuL]
  have hmuL' : m + u < (P.map (· + r) ++ (Q.take k ++ (P.length + r) :: Q.drop k)).length := hmuL
  change (P.map (· + r) ++ (Q.take k ++ (P.length + r) :: Q.drop k))[m + u]'hmuL' = _
  rw [List.getElem_append_right (by omega)]
  simp only [hPL, hP, Nat.add_sub_cancel_left]
  rcases Nat.lt_trichotomy u k with huk | rfl | huk
  · have h1 : (Q.take k ++ (m + r) :: Q.drop k)[u]'(by omega) = Q[u]'(by omega) := by
      rw [List.getElem_append_left (by omega), List.getElem_take]
    have h2 : (Q.take k ++ r :: Q.drop k)[u]! = Q[u]'(by omega) := by
      rw [getElem_bang_eq (by omega), List.getElem_append_left (by omega), List.getElem_take]
    have hlt := hQr.2.2 _ (List.getElem_mem (by omega : u < Q.length))
    rw [h1, h2, if_neg (by omega)]
  · have h1 : (Q.take u ++ (m + r) :: Q.drop u)[u]'(by omega) = m + r := by
      rw [List.getElem_append_right (by omega)]; simp [hQr.1, hk]
    have h2 : (Q.take u ++ r :: Q.drop u)[u]! = r := by
      rw [getElem_bang_eq (by omega), List.getElem_append_right (by omega)]; simp [hQr.1, hk]
    rw [h1, h2, if_pos rfl]
  · have hge : (Q.take k).length ≤ u := by omega
    have h1 : (Q.take k ++ (m + r) :: Q.drop k)[u]'(by omega) = Q[u - 1]'(by omega) := by
      rw [List.getElem_append_right hge]
      have hsub : u - (Q.take k).length = (u - 1 - k) + 1 := by omega
      have hc : ((m + r) :: Q.drop k)[u - (Q.take k).length]'(by simp [List.length_drop, hQr.1]; omega) =
          ((m + r) :: Q.drop k)[(u - 1 - k) + 1]'(by simp [List.length_drop, hQr.1]; omega) := by congr 1
      rw [hc, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    have h2 : (Q.take k ++ r :: Q.drop k)[u]! = Q[u - 1]'(by omega) := by
      rw [getElem_bang_eq (by omega), List.getElem_append_right hge]
      have hsub : u - (Q.take k).length = (u - 1 - k) + 1 := by omega
      have hc : (r :: Q.drop k)[u - (Q.take k).length]'(by simp [List.length_drop, hQr.1]; omega) =
          (r :: Q.drop k)[(u - 1 - k) + 1]'(by simp [List.length_drop, hQr.1]; omega) := by congr 1
      rw [hc, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    have hlt := hQr.2.2 _ (List.getElem_mem (by omega : u - 1 < Q.length))
    rw [h1, h2, if_neg (by omega)]

private lemma combineList_isSkewIndec {m r k : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r))
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (hind : IsSkewIndec Q) :
    IsSkewIndec (combineList r k P Q) := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  set L := combineList r k P Q
  have hlenQ' : (Q.take k ++ r :: Q.drop k).length = r + 1 := by
    simp [List.length_take, List.length_drop, hQr.1]; omega
  have hlenL : L.length = m + r + 1 := by
    simp [L, combineList, hPr.1, List.length_take, List.length_drop, hQr.1]; omega
  have hmax_pos : L[m + k]! = m + r := by
    have hr := combineList_get_right hPr.1 hQ hkr (u := k) (by omega)
    have hqk : (Q.take k ++ r :: Q.drop k)[k]! = r := by
      rw [getElem_bang_eq (by omega), List.getElem_append_right (by simp [hQr.1])]
      simp [hQr.1, hkr]
    rw [hqk, if_pos rfl] at hr
    exact hr
  have hlt_max : ∀ i < m + r + 1, i ≠ m + k → L[i]! < m + r := by
    intro i hi hne
    have hprL := (perm_range_iff L).mp (combineList_perm hP hQ)
    have hmkL : m + k < L.length := by omega
    have hle : L[i]! ≤ m + r := by
      have := hprL.2.2 _ (List.getElem_mem (by omega : i < L.length))
      rw [getElem_bang_eq (by omega)]; omega
    have hne_val : L[i]! ≠ m + r := by
      rw [getElem_bang_eq (by omega), ← hmax_pos, getElem_bang_eq hmkL]
      intro heq
      exact hne (hprL.2.1.getElem_inj_iff.mp heq)
    omega
  refine ⟨by omega, fun c hc1 hc2 hcut => ?_⟩
  rw [hlenL] at hc2
  by_cases hcmk : c ≤ m + k
  · have hlt := hcut 0 (m + k) hc1 hcmk (by omega)
    rw [hmax_pos] at hlt
    have := hlt_max 0 (by omega) (by omega)
    omega
  · have hmc : m + k < c := by omega
    set d := c - m - 1
    have hd1 : 0 < d := by omega
    have hdr : d < r := by omega
    have hnot := hind.2 d hd1 (by rw [hQr.1]; exact hdr)
    unfold IsSkewCut at hnot
    push Not at hnot
    rcases hnot with ⟨x, y, hxd, hdy, hyq, hxy⟩
    rw [hQr.1] at hyq
    have hQlt : Q[x]! < Q[y]! := by
      have hne : Q[x]! ≠ Q[y]! := by
        rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
        intro heq; have := hQr.2.1.getElem_inj_iff.mp heq; omega
      omega
    have hQins_get_gt : ∀ z, k ≤ z → z < r → (Q.take k ++ r :: Q.drop k)[z + 1]! = Q[z]! := by
      intro z hzk hzr
      rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
      have htake : (Q.take k).length = k := by simp [hQr.1, hkr]
      rw [List.getElem_append_right (by omega)]
      have hc : (r :: Q.drop k)[z + 1 - (Q.take k).length]'(by simp [List.length_drop, hQr.1]; omega) =
          (r :: Q.drop k)[(z - k) + 1]'(by simp [List.length_drop, hQr.1]; omega) := by congr 1; omega
      rw [hc, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    have hQins_get_lt : ∀ z, z < k → (Q.take k ++ r :: Q.drop k)[z]! = Q[z]! := by
      intro z hzk
      rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
      rw [List.getElem_append_left (by simp [hQr.1]; omega), List.getElem_take]
    have hy_eq : L[m + y + 1]! = Q[y]! := by
      have hr := combineList_get_right hPr.1 hQ hkr (u := y + 1) (by omega)
      rw [hQins_get_gt y (by omega) hyq] at hr
      have hylt : Q[y]! < r := by rw [getElem_bang_eq (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
      rw [if_neg (by omega)] at hr
      simpa [Nat.add_assoc] using hr
    by_cases hxk : x < k
    · have hx_eq : L[m + x]! = Q[x]! := by
        have hr := combineList_get_right hPr.1 hQ hkr (u := x) (by omega)
        rw [hQins_get_lt x hxk] at hr
        have hxlt : Q[x]! < r := by rw [getElem_bang_eq (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
        rw [if_neg (by omega)] at hr
        exact hr
      have hcut_lt := hcut (m + x) (m + y + 1) (by omega) (by omega) (by omega)
      rw [hx_eq, hy_eq] at hcut_lt
      omega
    · have hx_eq : L[m + x + 1]! = Q[x]! := by
        have hr := combineList_get_right hPr.1 hQ hkr (u := x + 1) (by omega)
        rw [hQins_get_gt x (by omega) (by omega)] at hr
        have hxlt : Q[x]! < r := by rw [getElem_bang_eq (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
        rw [if_neg (by omega)] at hr
        simpa [Nat.add_assoc] using hr
      have hcut_lt := hcut (m + x + 1) (m + y + 1) (by omega) (by omega) (by omega)
      rw [hx_eq, hy_eq] at hcut_lt
      omega

private lemma combineList_avoids1342 {m r k : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r)) (hk : k ≤ r) :
    Avoids1342 (combineList r k P Q) ↔
      Avoids1342 P ∧ Avoids1342 (Q.take k ++ r :: Q.drop k) := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  set L0 := P.map (· + r) ++ Q
  have hPL : (P.map (· + r)).length = m := by simp [hPr.1]
  have hL_eq : combineList r k P Q = L0.take (m + k) ++ (m + r) :: L0.drop (m + k) := by
    unfold combineList L0
    rw [List.take_append, List.drop_append]
    simp only [hPL, hPr.1]
    conv_rhs =>
      rw [List.take_of_length_le (by simp [hPL]), List.drop_of_length_le (by simp [hPL]),
        List.nil_append]
    simp only [Nat.add_sub_cancel_left, List.append_assoc]
  have hperm0 := skew_sum_perm_range hP hQ
  have hget0_left : ∀ i < m, L0[i]! = P[i]! + r := fun i hi => by
    rw [getElem_bang_eq (by simp [L0, hPL, hQr.1]; omega), getElem_bang_eq (by omega)]
    dsimp only [L0]
    rw [List.getElem_append_left (by omega), List.getElem_map]
  have hget0_right : ∀ j < r, L0[m + j]! = Q[j]! := fun j hj => by
    rw [getElem_bang_eq (by simp [L0, hPL, hQr.1]; omega), getElem_bang_eq (by omega)]
    simp [L0, hPr.1]
  have hQlt : ∀ j < r, Q[j]! < r := fun j hj => by
    rw [getElem_bang_eq (by omega)]
    exact hQr.2.2 _ (List.getElem_mem _)
  rw [hL_eq, avoids1342_insert_last_iff_left_right hperm0 (by omega),
    skew_sum_avoids1342 hP hQ, avoids1342_insert_last_iff_left_right hQ hk]
  constructor
  · rintro ⟨⟨hAP, hAQ⟩, hno⟩
    refine ⟨hAP, hAQ, fun i j t hij hjk hkt htr ⟨h1, h2⟩ => ?_⟩
    apply hno (m + i) (m + j) (m + t) (by omega) (by omega) (by omega) (by omega)
    rw [hget0_right i (by omega), hget0_right j (by omega), hget0_right t htr]
    exact ⟨h1, h2⟩
  · rintro ⟨hAP, hAQ, hno⟩
    refine ⟨⟨hAP, hAQ⟩, fun i j t hij hjk hkt htmr ⟨h1, h2⟩ => ?_⟩
    by_cases him : i < m
    · have hri : r ≤ L0[i]! := by rw [hget0_left i him]; omega
      have htr : L0[t]! < r := by
        have := hget0_right (t - m) (by omega)
        rw [show m + (t - m) = t by omega] at this
        rw [this]
        exact hQlt (t - m) (by omega)
      dsimp only [L0] at hri htr
      omega
    · apply hno (i - m) (j - m) (t - m) (by omega) (by omega) (by omega) (by omega)
      have hi' := hget0_right (i - m) (by omega)
      have hj' := hget0_right (j - m) (by omega)
      have ht' := hget0_right (t - m) (by omega)
      rw [show m + (i - m) = i by omega] at hi'
      rw [show m + (j - m) = j by omega] at hj'
      rw [show m + (t - m) = t by omega] at ht'
      dsimp only [L0] at hi' hj' ht'
      rw [hi'] at h1
      rw [ht'] at h1 h2
      rw [hj'] at h2
      exact ⟨h1, h2⟩

private lemma combineList_slots {m r k : ℕ} {P Q : List ℕ}
    (hP : P.Perm (List.range m)) (hQ : Q.Perm (List.range r))
    (hAP : Avoids1342 P) (hAQins : Avoids1342 (Q.take k ++ r :: Q.drop k)) (hk : k ≤ r) :
    slots (combineList r k P Q) = slots P + slots (Q.take k ++ r :: Q.drop k) := by
  have hPr := (perm_range_iff P).mp hP
  have hQr := (perm_range_iff Q).mp hQ
  set Q' := Q.take k ++ r :: Q.drop k
  have hpermQ' : Q'.Perm (List.range (r + 1)) := perm_insert_range hQ
  have hlenQ' : Q'.length = r + 1 := (perm_range_iff Q').mp hpermQ' |>.1
  set L := combineList r k P Q
  have hpermL : L.Perm (List.range (m + (r + 1))) := by
    rw [← Nat.add_assoc]; exact combineList_perm hP hQ
  have hlenL : L.length = m + (r + 1) := (perm_range_iff L).mp hpermL |>.1
  have hAL : Avoids1342 L := (combineList_avoids1342 hP hQ hk).mpr ⟨hAP, hAQins⟩
  have hPlt : ∀ i < m, P[i]! < m := fun i hi => by
    rw [getElem_bang_eq (by omega)]; exact hPr.2.2 _ (List.getElem_mem _)
  have hQ'le : ∀ u < r + 1, Q'[u]! ≤ r := fun u hu => by
    have hpr := (perm_range_iff Q').mp hpermQ'
    rw [getElem_bang_eq (by omega)]
    have := hpr.2.2 _ (List.getElem_mem (by omega : u < Q'.length))
    omega
  have hval : validSlots L = validSlots P ++ (validSlots Q').map (· + m) := by
    unfold validSlots
    rw [hlenL, List.range_add, List.map_append, List.filter_append]
    congr 1
    · conv_rhs => rw [hPr.1]
      apply List.filter_congr
      intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h1 := avoids1342_insert_last_iff_left_right hpermL (k := i + 1) (by omega)
      have h2 := avoids1342_insert_last_iff_left_right hP (k := i + 1) (by omega)
      have hiff : Avoids1342 (L.take (i + 1) ++ (m + (r + 1)) :: L.drop (i + 1)) ↔
          Avoids1342 (P.take (i + 1) ++ m :: P.drop (i + 1)) := by
        rw [h1, h2]
        simp only [hAL, hAP, true_and]
        constructor
        · intro h x y t hxy hyi hit htm ⟨hxt, hty⟩
          apply h x y t hxy hyi hit (by omega)
          have hx_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 (by omega : x < m)
          have hy_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 (by omega : y < m)
          have ht_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 htm
          rw [hx_eq, hy_eq, ht_eq]
          omega
        · intro h x y t hxy hyi hit htmr ⟨hxt, hty⟩
          by_cases htm : t < m
          · apply h x y t hxy hyi hit htm
            have hx_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 (by omega : x < m)
            have hy_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 (by omega : y < m)
            have ht_eq := combineList_get_left (r := r) (k := k) (Q := Q) hPr.1 htm
            rw [hx_eq] at hxt
            rw [ht_eq] at hxt hty
            rw [hy_eq] at hty
            omega
          · have hLx : r ≤ L[x]! ∧ L[x]! < m + r := by
              rw [combineList_get_left hPr.1 (by omega)]
              have := hPlt x (by omega); omega
            have hLy : L[y]! < m + r := by
              rw [combineList_get_left hPr.1 (by omega)]
              have := hPlt y (by omega); omega
            have hLt : L[t]! < r ∨ L[t]! = m + r := by
              have hr := combineList_get_right hPr.1 hQ hk (u := t - m) (by omega)
              rw [show m + (t - m) = t by omega] at hr
              rw [hr]
              split_ifs with heq
              · right; rfl
              · left; have := hQ'le (t - m) (by omega); dsimp only [Q'] at this; omega
            omega
      exact decide_eq_decide.mpr hiff
    · rw [List.map_map]
      have hleft_comm : (List.range (r + 1)).map ((fun x => x + 1) ∘ (fun y => m + y)) =
          ((List.range (r + 1)).map (· + 1)).map (· + m) := by
        rw [List.map_map]; congr 1; funext x; dsimp; omega
      rw [hleft_comm, List.filter_map]
      conv_rhs => rw [hlenQ']
      congr 1
      apply List.filter_congr
      intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h1 := avoids1342_insert_last_iff_left_right hpermL (k := i + 1 + m) (by omega)
      have h2 := avoids1342_insert_last_iff_left_right hpermQ' (k := i + 1) (by omega)
      have hiff : Avoids1342 (L.take (i + 1 + m) ++ (m + (r + 1)) :: L.drop (i + 1 + m)) ↔
          Avoids1342 (Q'.take (i + 1) ++ (r + 1) :: Q'.drop (i + 1)) := by
        rw [h1, h2]
        simp only [hAL, hAQins, true_and]
        constructor
        · intro h x y t hxy hyi hit htr ⟨hxt, hty⟩
          apply h (m + x) (m + y) (m + t) (by omega) (by omega) (by omega) (by omega)
          rw [combineList_get_right hPr.1 hQ hk (by omega),
            combineList_get_right hPr.1 hQ hk (by omega),
            combineList_get_right hPr.1 hQ hk (by omega)]
          have hxle := hQ'le x (by omega)
          have hyle := hQ'le y (by omega)
          have htle := hQ'le t (by omega)
          dsimp only [Q'] at hxle hyle htle hxt hty
          split_ifs <;> omega
        · intro h x y t hxy hyi hit htmr ⟨hxt, hty⟩
          by_cases hym : y < m
          · have hLx : r ≤ L[x]! ∧ L[x]! < m + r := by
              rw [combineList_get_left hPr.1 (by omega)]
              have := hPlt x (by omega); omega
            have hLy : L[y]! < m + r := by
              rw [combineList_get_left hPr.1 hym]
              have := hPlt y hym; omega
            have hLt : L[t]! < r ∨ L[t]! = m + r := by
              have hr := combineList_get_right hPr.1 hQ hk (u := t - m) (by omega)
              rw [show m + (t - m) = t by omega] at hr
              rw [hr]
              split_ifs
              · right; rfl
              · left; have := hQ'le (t - m) (by omega); dsimp only [Q'] at this; omega
            omega
          · by_cases hxm : x < m
            · have hLx : r ≤ L[x]! ∧ L[x]! < m + r := by
                rw [combineList_get_left hPr.1 hxm]
                have := hPlt x hxm; omega
              have hLy_bnd : L[y]! < r ∨ L[y]! = m + r := by
                have hr := combineList_get_right hPr.1 hQ hk (u := y - m) (by omega)
                rw [show m + (y - m) = y by omega] at hr
                rw [hr]
                split_ifs
                · right; rfl
                · left; have := hQ'le (y - m) (by omega); dsimp only [Q'] at this; omega
              have hLt_bnd : L[t]! < r ∨ L[t]! = m + r := by
                have hr := combineList_get_right hPr.1 hQ hk (u := t - m) (by omega)
                rw [show m + (t - m) = t by omega] at hr
                rw [hr]
                split_ifs
                · right; rfl
                · left; have := hQ'le (t - m) (by omega); dsimp only [Q'] at this; omega
              have hprL := (perm_range_iff L).mp hpermL
              have hLle : L[t]! ≤ m + r := by
                rw [getElem_bang_eq (by omega)]
                have := hprL.2.2 _ (List.getElem_mem (by omega : t < L.length))
                omega
              have hLyt_ne : L[y]! ≠ L[t]! := by
                rw [getElem_bang_eq (by omega), getElem_bang_eq (by omega)]
                intro heq; have := hprL.2.1.getElem_inj_iff.mp heq; omega
              rcases hLy_bnd with h1' | h1' <;> rcases hLt_bnd with h2' | h2' <;> omega
            · apply h (x - m) (y - m) (t - m) (by omega) (by omega) (by omega) (by omega)
              have hx' := combineList_get_right hPr.1 hQ hk (u := x - m) (by omega)
              have hy' := combineList_get_right hPr.1 hQ hk (u := y - m) (by omega)
              have ht' := combineList_get_right hPr.1 hQ hk (u := t - m) (by omega)
              rw [show m + (x - m) = x by omega] at hx'
              rw [show m + (y - m) = y by omega] at hy'
              rw [show m + (t - m) = t by omega] at ht'
              rw [hx'] at hxt
              rw [ht'] at hxt hty
              rw [hy'] at hty
              have hxle := hQ'le (x - m) (by omega)
              have hyle := hQ'le (y - m) (by omega)
              have htle := hQ'le (t - m) (by omega)
              dsimp only [Q'] at hxle hyle htle ⊢
              split_ifs at hxt hty <;> omega
      exact decide_eq_decide.mpr hiff
  simp [slots, hval]

private lemma slots_le_length (l : List ℕ) : slots l ≤ l.length := by
  unfold slots validSlots
  exact (List.length_filter_le _ _).trans (by simp)

private lemma finite_perm_range (n : ℕ) : Finite {l : List ℕ // l.Perm (List.range n)} := by
  refine Finite.of_injective (fun x : {l : List ℕ // l.Perm (List.range n)} =>
    (⟨x.1, List.mem_toFinset.mpr (List.mem_permutations.mpr x.2)⟩ :
      (List.range n).permutations.toFinset)) (fun x y h => Subtype.ext (Subtype.mk.inj h))

instance (n : ℕ) : Finite (AvList n) := by
  have := finite_perm_range n
  exact Finite.of_injective (fun x : AvList n => (⟨x.1, x.2.1⟩ : {l : List ℕ // l.Perm (List.range n)}))
    (fun x y h => Subtype.ext (Subtype.mk.inj h))

instance (n : ℕ) : Finite (IndecList n) := by
  have := finite_perm_range n
  exact Finite.of_injective (fun x : IndecList n => (⟨x.1, x.2.1⟩ : {l : List ℕ // l.Perm (List.range n)}))
    (fun x y h => Subtype.ext (Subtype.mk.inj h))

private lemma indecMaxPos_exists {n : ℕ} (hn : 1 ≤ n) (q : IndecList n) :
    ∃ i, i < q.1.length ∧ q.1[i]! = n - 1 := by
  have hmem : n - 1 ∈ q.1 := q.2.1.symm.subset (List.mem_range.mpr (by omega))
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hval⟩
  exact ⟨i, hi, by rw [getElem_bang_eq hi]; exact hval⟩

private noncomputable def indecMaxPos {n : ℕ} (hn : 1 ≤ n) (q : IndecList n) : ℕ :=
  Nat.find (indecMaxPos_exists hn q)

private lemma indecMaxPos_spec {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    let pos := indecMaxPos (by omega) q
    pos < q.1.length ∧ q.1[pos]! = n - 1 ∧ 1 ≤ pos := by
  have hspec := Nat.find_spec (indecMaxPos_exists (by omega) q)
  refine ⟨hspec.1, hspec.2, ?_⟩
  by_contra h0
  have hpos0 : indecMaxPos (by omega) q = 0 := by omega
  have hpr := (perm_range_iff q.1).mp q.2.1
  apply q.2.2.2.2 1 (by omega) (by rw [hpr.1]; omega)
  intro i j hi1 h1j hjlen
  have hi0 : i = 0 := by omega
  subst hi0
  have h0eq : q.1[0]! = n - 1 := by rw [← hpos0]; exact hspec.2
  have hj_le : q.1[j]! ≤ n - 1 := by
    rw [getElem_bang_eq hjlen]
    have := hpr.2.2 _ (List.getElem_mem hjlen)
    omega
  have hj_ne : q.1[j]! ≠ q.1[0]! := by
    rw [getElem_bang_eq hjlen, getElem_bang_eq (by omega)]
    intro heq
    have := hpr.2.1.getElem_inj_iff.mp heq
    omega
  omega

private lemma list_drop_eq_cons {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.drop i = l[i]'hi :: l.drop (i + 1) := by
  apply List.ext_getElem
  · simp [List.length_drop]
  · intro j hj1 hj2
    rcases j with _ | j
    · simp
    · simp [List.getElem_drop]

private lemma skewDecomposeEquiv_left_val {n : ℕ} (hn : 1 ≤ n) (x : AvList n) :
    let dec := skewDecomposeEquiv n hn x
    dec.2.1.1.map (· + (n - dec.1.1)) ++ dec.2.2.1 = x.1 := by
  have h := congrArg Subtype.val ((skewDecomposeEquiv n hn).left_inv x)
  rcases hd : skewDecomposeEquiv n hn x with ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩⟩
  change ((skewDecomposeEquiv n hn).symm (skewDecomposeEquiv n hn x)).1 = x.1 at h
  rw [hd] at h
  exact h

private noncomputable def indecEraseMax {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) : AvList (n - 1) :=
  let pos := indecMaxPos (by omega) q
  let l' := q.1.take pos ++ q.1.drop (pos + 1)
  have hspec := indecMaxPos_spec hn q
  have hpr := (perm_range_iff q.1).mp q.2.1
  have htake_pos : (q.1.take pos).length = pos := by simp [hpr.1]; omega
  have hl_eq_ins : q.1 = l'.take pos ++ (n - 1) :: l'.drop pos := by
    have h1 : l'.take pos = q.1.take pos := by
      dsimp only [l']
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : l'.drop pos = q.1.drop (pos + 1) := by
      dsimp only [l']
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [h1, h2]
    have hpos_val : q.1[pos]'hspec.1 = n - 1 := by
      have := hspec.2.1; rwa [getElem_bang_eq hspec.1] at this
    conv_lhs => rw [← List.take_append_drop pos q.1]
    congr 1
    rw [← hpos_val, list_drop_eq_cons hspec.1]
  have hperm_l' : l'.Perm (List.range (n - 1)) := by
    have hcons : ((n - 1) :: l').Perm ((n - 1) :: List.range (n - 1)) := by
      have hp1 : ((n - 1) :: l').Perm q.1 := by
        conv_rhs => rw [hl_eq_ins]
        have hmid : (l'.take pos ++ (n - 1) :: l'.drop pos).Perm ((n - 1) :: (l'.take pos ++ l'.drop pos)) :=
          List.perm_middle
        have heq_s : (n - 1) :: (l'.take pos ++ l'.drop pos) = (n - 1) :: l' := by
          rw [List.take_append_drop pos l']
        exact (heq_s ▸ hmid).symm
      have hp2 : (List.range n).Perm ((n - 1) :: List.range (n - 1)) := by
        rw [show n = (n - 1) + 1 by omega, List.range_succ]
        exact List.perm_append_comm
      exact hp1.trans (q.2.1.trans hp2)
    exact (List.perm_cons (n - 1)).mp hcons
  have hlen_l' : l'.length = n - 1 := (perm_range_iff l').mp hperm_l' |>.1
  have hpos_lt : pos < n := by
    rw [← hpr.1]; exact (Nat.find_spec (indecMaxPos_exists (by omega) q)).1
  have hpos_le : pos ≤ n - 1 := by omega
  have hav_l' : Avoids1342 l' :=
    ((avoids1342_insert_last_iff_left_right hperm_l' (k := pos) hpos_le).mp
      (by rw [← hl_eq_ins]; exact q.2.2.1)).1
  ⟨l', hperm_l', hav_l'⟩

private lemma indecEraseMax_insert {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    let pos := indecMaxPos (by omega) q
    let l' := (indecEraseMax hn q).1
    q.1 = l'.take pos ++ (n - 1) :: l'.drop pos := by
  have hspec := indecMaxPos_spec hn q
  have hpr := (perm_range_iff q.1).mp q.2.1
  have htake_pos : (q.1.take (indecMaxPos (by omega) q)).length = indecMaxPos (by omega) q := by
    simp [hpr.1]; omega
  dsimp only [indecEraseMax]
  have h1 : (q.1.take (indecMaxPos (by omega) q) ++ q.1.drop (indecMaxPos (by omega) q + 1)).take
      (indecMaxPos (by omega) q) = q.1.take (indecMaxPos (by omega) q) := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h2 : (q.1.take (indecMaxPos (by omega) q) ++ q.1.drop (indecMaxPos (by omega) q + 1)).drop
      (indecMaxPos (by omega) q) = q.1.drop (indecMaxPos (by omega) q + 1) := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  rw [h1, h2]
  have hpos_val : q.1[indecMaxPos (by omega) q]'hspec.1 = n - 1 := by
    have := hspec.2.1; rwa [getElem_bang_eq hspec.1] at this
  conv_lhs => rw [← List.take_append_drop (indecMaxPos (by omega) q) q.1]
  congr 1
  rw [← hpos_val, list_drop_eq_cons hspec.1]

private lemma indecMaxPos_gt_cut {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    (skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)).1.1 <
      indecMaxPos (by omega) q := by
  set pos := indecMaxPos (by omega) q
  set l' := (indecEraseMax hn q).1
  have hperm_l' : l'.Perm (List.range (n - 1)) := (indecEraseMax hn q).2.1
  have hlen_l' : l'.length = n - 1 := (perm_range_iff l').mp hperm_l' |>.1
  have hl_eq_ins : q.1 = l'.take pos ++ (n - 1) :: l'.drop pos := indecEraseMax_insert hn q
  have hspec := indecMaxPos_spec hn q
  dsimp only at hspec
  have hqlen : q.1.length = n := (perm_range_iff q.1).mp q.2.1 |>.1
  have hpos_le : pos ≤ n - 1 := by omega
  set dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
  set m := dec.1
  set P := dec.2.1
  set Q := dec.2.2
  have hl'_dec : P.1.map (· + (n - 1 - m.1)) ++ Q.1 = l' :=
    skewDecomposeEquiv_left_val (by omega) (indecEraseMax hn q)
  have hP_vals := perm_range_skew_cut_values hperm_l' (c := m.1) (by omega) (by
    rw [← hl'_dec]; exact skew_sum_isSkewCut P.2.1 Q.2.1)
  by_contra hle
  push Not at hle
  apply q.2.2.2.2 (m.1 + 1) (by omega) (by rw [hqlen]; omega)
  intro i j him1 hm1j hjlen
  have hlen_ins : (l'.take pos ++ (n - 1) :: l'.drop pos).length = n := by
    simp [List.length_take, List.length_drop, hlen_l']; omega
  have htake' : (l'.take pos).length = pos := by simp [hlen_l']; omega
  have hl'i : q.1[i]! = if i < pos then l'[i]! else if i = pos then n - 1 else l'[i - 1]! := by
    have hil : i < (l'.take pos ++ (n - 1) :: l'.drop pos).length := by rw [hlen_ins]; omega
    rw [hl_eq_ins, getElem_bang_eq hil]
    rcases Nat.lt_trichotomy i pos with hip | rfl | hip
    · rw [if_pos hip, List.getElem_append_left (by omega), List.getElem_take,
        getElem_bang_eq (by omega)]
    · rw [if_neg (lt_irrefl _), if_pos rfl, List.getElem_append_right (by omega)]
      simp [htake']
    · rw [if_neg (by omega), if_neg (by omega), List.getElem_append_right (by omega),
        getElem_bang_eq (by omega)]
      have hc : ((n - 1) :: l'.drop pos)[i - (l'.take pos).length]'(by simp [List.length_drop, hlen_l']; omega) =
          ((n - 1) :: l'.drop pos)[(i - 1 - pos) + 1]'(by simp [List.length_drop, hlen_l']; omega) := by
        congr 1; omega
      rw [hc, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  have hl'j : q.1[j]! = l'[j - 1]! := by
    have hjl : j < (l'.take pos ++ (n - 1) :: l'.drop pos).length := by rw [hlen_ins]; omega
    rw [hl_eq_ins, getElem_bang_eq hjl, getElem_bang_eq (by omega), List.getElem_append_right (by omega)]
    have hc : ((n - 1) :: l'.drop pos)[j - (l'.take pos).length]'(by simp [List.length_drop, hlen_l']; omega) =
        ((n - 1) :: l'.drop pos)[(j - 1 - pos) + 1]'(by simp [List.length_drop, hlen_l']; omega) := by
      congr 1; omega
    rw [hc, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  have hj_lt : l'[j - 1]! < n - 1 - m.1 := hP_vals.2 (j - 1) (by omega) (by omega)
  have hi_ge : n - 1 - m.1 ≤ q.1[i]! := by
    rw [hl'i]
    split_ifs with h1 h2
    · exact hP_vals.1 i (by omega)
    · omega
    · exact hP_vals.1 (i - 1) (by omega)
  omega

private lemma indecToTuple_comb_eq {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    let dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
    let m := dec.1
    let r := n - 1 - m.1
    let k := indecMaxPos (by omega) q - m.1
    combineList r k dec.2.1.1 dec.2.2.1 = q.1 := by
  set pos := indecMaxPos (by omega) q
  set dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
  have hspec := indecMaxPos_spec hn q
  dsimp only at hspec
  have hqlen : q.1.length = n := (perm_range_iff q.1).mp q.2.1 |>.1
  have hm_lt : dec.1.1 < pos := indecMaxPos_gt_cut hn q
  have hm_isLt : dec.1.1 < n - 1 := dec.1.isLt
  have hPr := (perm_range_iff dec.2.1.1).mp dec.2.1.2.1
  have hPL : (dec.2.1.1.map (· + (n - 1 - dec.1.1))).length = dec.1.1 := by simp [hPr.1]
  have hl'_dec : dec.2.1.1.map (· + (n - 1 - dec.1.1)) ++ dec.2.2.1 = (indecEraseMax hn q).1 :=
    skewDecomposeEquiv_left_val (by omega) (indecEraseMax hn q)
  have hl_eq_ins : q.1 = (indecEraseMax hn q).1.take pos ++ (n - 1) :: (indecEraseMax hn q).1.drop pos :=
    indecEraseMax_insert hn q
  dsimp only
  rw [hl_eq_ins, ← hl'_dec]
  unfold combineList
  rw [List.take_append, List.drop_append]
  simp only [hPL]
  conv_rhs =>
    rw [List.take_of_length_le (by simp [hPL]; omega),
      List.drop_of_length_le (by simp [hPL]; omega), List.nil_append]
  have hm_len : dec.2.1.1.length + (n - 1 - dec.1.1) = n - 1 := by rw [hPr.1]; omega
  rw [hm_len]
  simp [List.append_assoc]

private lemma indecSlotIdx_exists {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    let dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
    let Q := dec.2.2
    let k := indecMaxPos (by omega) q - dec.1.1
    ∃ j, j < (validSlots Q.1).length ∧ (validSlots Q.1)[j]! = k := by
  set dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
  set r := n - 1 - dec.1.1
  set k := indecMaxPos (by omega) q - dec.1.1
  have hspec := indecMaxPos_spec hn q
  dsimp only at hspec
  have hqlen : q.1.length = n := (perm_range_iff q.1).mp q.2.1 |>.1
  have hm_lt : dec.1.1 < indecMaxPos (by omega) q := indecMaxPos_gt_cut hn q
  have hm_isLt : dec.1.1 < n - 1 := dec.1.isLt
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le : k ≤ r := by omega
  have hQ_len : dec.2.2.1.length = r := (perm_range_iff dec.2.2.1).mp dec.2.2.2.1 |>.1
  have hk_mem : k ∈ validSlots dec.2.2.1 := by
    rw [mem_validSlots_iff hQ_len]
    refine ⟨hk_ge1, hk_le, ?_⟩
    have hav_c : Avoids1342 (combineList r k dec.2.1.1 dec.2.2.1) := by
      have hcomb : combineList r k dec.2.1.1 dec.2.2.1 = q.1 := indecToTuple_comb_eq hn q
      rw [hcomb]; exact q.2.2.1
    exact ((combineList_avoids1342 dec.2.1.2.1 dec.2.2.2.1 hk_le).mp hav_c).2
  rcases List.mem_iff_getElem.mp hk_mem with ⟨j, hj, hval⟩
  exact ⟨j, hj, by rw [getElem_bang_eq hj]; exact hval⟩

private noncomputable def indecSlotIdx {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    Fin (slots (skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)).2.2.1) :=
  ⟨Nat.find (indecSlotIdx_exists hn q), (Nat.find_spec (indecSlotIdx_exists hn q)).1⟩

private lemma indecSlotIdx_val {n : ℕ} (hn : 2 ≤ n) (q : IndecList n) :
    let dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
    (validSlots dec.2.2.1)[(indecSlotIdx hn q).1]'(indecSlotIdx hn q).isLt =
      indecMaxPos (by omega) q - dec.1.1 := by
  calc (validSlots _)[(indecSlotIdx hn q).1]'(indecSlotIdx hn q).isLt
      = (validSlots _)[(indecSlotIdx hn q).1]! := (getElem_bang_eq _).symm
    _ = indecMaxPos (by omega) q - _ := (Nat.find_spec (indecSlotIdx_exists hn q)).2

private noncomputable def indecInsertEquiv (n : ℕ) (hn : 2 ≤ n) :
    IndecList n ≃
      Σ m : Fin (n - 1), AvList m.1 × Σ q : IndecList (n - 1 - m.1), Fin (slots q.1) where
  toFun := fun q =>
    let dec := skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn q)
    ⟨dec.1, dec.2.1, dec.2.2, indecSlotIdx hn q⟩
  invFun := fun x =>
    let m := x.1
    let P := x.2.1
    let Q := x.2.2.1
    let j := x.2.2.2
    let r := n - 1 - m.1
    let k := (validSlots Q.1)[j.1]'j.isLt
    have hk_mem : k ∈ validSlots Q.1 := List.getElem_mem j.isLt
    have hQr := (perm_range_iff Q.1).mp Q.2.1
    have hk_spec : 1 ≤ k ∧ k ≤ r ∧ Avoids1342 (Q.1.take k ++ r :: Q.1.drop k) := by
      have := (mem_validSlots_iff hQr.1).mp hk_mem
      omega
    have hperm_c : (combineList r k P.1 Q.1).Perm (List.range n) := by
      have hc := combineList_perm (k := k) P.2.1 Q.2.1
      rwa [show m.1 + r + 1 = n by omega] at hc
    ⟨combineList r k P.1 Q.1, hperm_c,
     (combineList_avoids1342 P.2.1 Q.2.1 hk_spec.2.1).mpr ⟨P.2.2, hk_spec.2.2⟩,
     combineList_isSkewIndec P.2.1 Q.2.1 hk_spec.1 hk_spec.2.1 Q.2.2.2⟩
  left_inv := fun q => by
    apply Subtype.ext
    dsimp only
    have hval := indecSlotIdx_val hn q
    dsimp only at hval
    rw [hval]
    exact indecToTuple_comb_eq hn q
  right_inv := fun ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩, j⟩ => by
    set r := n - 1 - m.1
    set k := (validSlots Q)[j.1]'j.isLt
    have hk_mem : k ∈ validSlots Q := List.getElem_mem j.isLt
    have hPr := (perm_range_iff P).mp hP
    have hQr := (perm_range_iff Q).mp hQ
    have hk_spec : 1 ≤ k ∧ k ≤ r ∧ Avoids1342 (Q.take k ++ r :: Q.drop k) := by
      have := (mem_validSlots_iff hQr.1).mp hk_mem
      omega
    have hperm_c : (combineList r k P Q).Perm (List.range n) := by
      have hc := combineList_perm (k := k) hP hQ
      rwa [show m.1 + r + 1 = n by omega] at hc
    let L_obj : IndecList n :=
      ⟨combineList r k P Q, hperm_c,
       (combineList_avoids1342 hP hQ hk_spec.2.1).mpr ⟨hAP, hk_spec.2.2⟩,
       combineList_isSkewIndec hP hQ hk_spec.1 hk_spec.2.1 hindQ⟩
    have hL_pr := (perm_range_iff L_obj.1).mp L_obj.2.1
    have hL_mk : L_obj.1[m.1 + k]! = n - 1 := by
      have hr := combineList_get_right hPr.1 hQ hk_spec.2.1 (u := k) (by omega)
      have hqk : (Q.take k ++ r :: Q.drop k)[k]! = r := by
        rw [getElem_bang_eq (by simp [List.length_take, List.length_drop, hQr.1]; omega),
          List.getElem_append_right (by simp [hQr.1])]
        simp [hQr.1, hk_spec.2.1]
      rw [hqk, if_pos rfl] at hr
      change (combineList r k P Q)[m.1 + k]! = n - 1
      rw [hr]; omega
    have hpos_eq : indecMaxPos (by omega) L_obj = m.1 + k := by
      have hspec := indecMaxPos_spec hn L_obj
      dsimp only at hspec
      rw [getElem_bang_eq hspec.1] at hspec
      rw [getElem_bang_eq (by rw [hL_pr.1]; omega)] at hL_mk
      exact hL_pr.2.1.getElem_inj_iff.mp (hspec.2.1.trans hL_mk.symm)
    have hPL : (P.map (· + r)).length = m.1 := by simp [hPr.1]
    have hQ_take : (Q.take k).length = k := by simp [hQr.1, hk_spec.2.1]
    have herase_eq : indecEraseMax hn L_obj =
        ⟨P.map (· + r) ++ Q,
         by simpa [show m.1 + r = n - 1 by omega] using skew_sum_perm_range hP hQ,
         (skew_sum_avoids1342 hP hQ).mpr ⟨hAP, hAQ⟩⟩ := by
      apply Subtype.ext
      dsimp only [indecEraseMax, L_obj]
      rw [hpos_eq]
      unfold combineList
      rw [List.take_append, List.drop_append]
      simp only [hPL, hPr.1]
      rw [List.take_of_length_le (l := P.map (· + r)) (by omega),
        List.drop_of_length_le (l := P.map (· + r)) (by omega), List.nil_append]
      rw [show m.1 + k - m.1 = k by omega, show m.1 + k + 1 - m.1 = k + 1 by omega]
      rw [List.take_append_of_le_length (by omega), List.take_take, min_self]
      have hdrop_q : (Q.take k ++ (m.1 + r) :: Q.drop k).drop (k + 1) = Q.drop k := by
        have hlen1 : (Q.take k ++ [m.1 + r]).length = k + 1 := by simp [hQ_take]
        have heq_app : Q.take k ++ (m.1 + r) :: Q.drop k = (Q.take k ++ [m.1 + r]) ++ Q.drop k := by
          simp
        rw [heq_app, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          show k + 1 - (Q.take k ++ [m.1 + r]).length = 0 by omega, List.drop_zero]
      rw [hdrop_q, List.append_assoc, List.take_append_drop]
    have hdec_eq : skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn L_obj) =
        ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩⟩ := by
      have heq_sub :
          (⟨P.map (· + r) ++ Q,
            by simpa [show m.1 + r = n - 1 by omega] using skew_sum_perm_range hP hQ,
            (skew_sum_avoids1342 hP hQ).mpr ⟨hAP, hAQ⟩⟩ : AvList (n - 1)) =
          (skewDecomposeEquiv (n - 1) (by omega)).symm
            ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩⟩ :=
        Subtype.ext rfl
      rw [herase_eq, heq_sub]
      exact (skewDecomposeEquiv (n - 1) (by omega)).apply_symm_apply _
    dsimp only
    change (⟨(skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn L_obj)).1,
      (skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn L_obj)).2.1,
      ⟨(skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn L_obj)).2.2,
        indecSlotIdx hn L_obj⟩⟩ :
      Σ m : Fin (n - 1), AvList m.1 × Σ q : IndecList (n - 1 - m.1), Fin (slots q.1)) =
      ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩, j⟩
    have hlift : ∀ (x : Σ m : Fin (n - 1), AvList m.1 × IndecList (n - 1 - m.1))
        (m0 : Fin (n - 1)) (P0 : AvList m0.1) (Q0 : IndecList (n - 1 - m0.1)) (j0 : Fin (slots Q0.1))
        (hxy : x = ⟨m0, P0, Q0⟩) (j' : Fin (slots x.2.2.1))
        (hj' : (validSlots x.2.2.1)[j'.1]'j'.isLt = (validSlots Q0.1)[j0.1]'j0.isLt),
        (⟨x.1, x.2.1, ⟨x.2.2, j'⟩⟩ :
          Σ m : Fin (n - 1), AvList m.1 × Σ q : IndecList (n - 1 - m.1), Fin (slots q.1)) =
        ⟨m0, P0, ⟨Q0, j0⟩⟩ := by
      rintro x m0 P0 Q0 j0 rfl j' hj'
      congr 1
      dsimp only
      congr 1
      refine Sigma.ext rfl ?_
      rw [heq_iff_eq]
      apply Fin.ext
      have hpw := List.pairwise_iff_getElem.mp (validSlots_pairwise_lt Q0.1)
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact (Nat.ne_of_lt (hpw j'.1 j0.1 j'.isLt j0.isLt hlt)) hj'
      · exact (Nat.ne_of_lt (hpw j0.1 j'.1 j0.isLt j'.isLt hgt)) hj'.symm
    refine hlift _ m ⟨P, hP, hAP⟩ ⟨Q, hQ, hAQ, hindQ⟩ j hdec_eq (indecSlotIdx hn L_obj) ?_
    have hval := indecSlotIdx_val hn L_obj
    dsimp only at hval
    rw [hval, hpos_eq]
    have hm_eq : (skewDecomposeEquiv (n - 1) (by omega) (indecEraseMax hn L_obj)).1 = m :=
      congrArg Sigma.fst hdec_eq
    rw [hm_eq]
    change (m.1 + k) - m.1 = k
    omega

def dpPair : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (fun _ => 0, fun s => if s = 0 then 1 else 0)
  | 1 => (fun s => if s = 1 then 1 else 0, fun s => if s = 1 then 1 else 0)
  | n + 2 =>
    let I := fun s =>
      if s < 2 then 0
      else ∑ m ∈ Finset.range (n + 1), if _hm : m < n + 2 then
        ∑ t ∈ Finset.range (s - 1),
          (dpPair m).2 t * ∑ u ∈ Finset.Ico (s - t - 1) (n + 2 - m), (dpPair (n + 1 - m)).1 u
      else 0
    let A := fun s =>
      I s + ∑ m ∈ Finset.Ico 1 (n + 2), if _hm : 1 ≤ m ∧ m < n + 2 then
        ∑ t ∈ Finset.range (s + 1),
          (dpPair m).2 t * (dpPair (n + 2 - m)).1 (s - t)
      else 0
    (I, A)

private lemma dpPair_indec_succ_succ (n s : ℕ) :
    (dpPair (n + 2)).1 s =
      if s < 2 then 0
      else ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (s - 1),
        (dpPair m).2 t * ∑ u ∈ Finset.Ico (s - t - 1) (n + 2 - m), (dpPair (n + 1 - m)).1 u := by
  simp only [dpPair]
  split_ifs with hs
  · rfl
  · refine Finset.sum_congr rfl fun m hm => ?_
    exact dif_pos (by rw [Finset.mem_range] at hm; omega)

private lemma dpPair_av_succ_succ (n s : ℕ) :
    (dpPair (n + 2)).2 s =
      (dpPair (n + 2)).1 s + ∑ m ∈ Finset.Ico 1 (n + 2), ∑ t ∈ Finset.range (s + 1),
        (dpPair m).2 t * (dpPair (n + 2 - m)).1 (s - t) := by
  simp only [dpPair]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  exact dif_pos hm

private lemma nat_card_sigma_fin {k : ℕ} {β : Fin k → Type*} [∀ i, Finite (β i)] :
    Nat.card (Σ i : Fin k, β i) = ∑ i : Fin k, Nat.card (β i) := by
  let : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => (Nat.card_eq_fintype_card).symm

private lemma dpPair_card (n s : ℕ) :
    Nat.card {q : IndecList n // slots q.1 = s} = (dpPair n).1 s ∧
    Nat.card {p : AvList n // slots p.1 = s} = (dpPair n).2 s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases n with _ | _ | n
    · constructor
      · have h_empty : IsEmpty {q : IndecList 0 // slots q.1 = s} := ⟨fun q => by
          have h1 := q.1.2.2.2.1
          have h0 := (perm_range_iff q.1.1).mp q.1.2.1 |>.1
          omega⟩
        let : Fintype {q : IndecList 0 // slots q.1 = s} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; simp [dpPair]
      · simp only [dpPair]
        by_cases hs : s = 0
        · subst hs
          have h_uniq : Unique {p : AvList 0 // slots p.1 = 0} :=
            { default := ⟨⟨[], List.Perm.refl _, fun _ _ _ _ _ _ _ ht _ => by simp at ht⟩,
                by simp [slots, validSlots]⟩
              uniq := fun ⟨⟨l, hl, _⟩, _⟩ => by
                apply Subtype.ext; apply Subtype.ext
                exact List.eq_nil_of_length_eq_zero ((perm_range_iff l).mp hl).1 }
          simp
        · have h_empty : IsEmpty {p : AvList 0 // slots p.1 = s} := ⟨fun p => by
            have h0 : p.1.1 = [] := List.eq_nil_of_length_eq_zero ((perm_range_iff p.1.1).mp p.1.2.1).1
            have hs0 : slots p.1.1 = 0 := by simp [h0, slots, validSlots]
            exact hs (p.2.symm.trans hs0)⟩
          let : Fintype {p : AvList 0 // slots p.1 = s} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, if_neg hs]
    · have h_av1 : ∀ p : AvList 1, p.1 = [0] ∧ slots p.1 = 1 := fun ⟨l, hperm, hav⟩ => by
        have hlen := (perm_range_iff l).mp hperm |>.1
        rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
        have ha : a = 0 := by have := (perm_range_iff [a]).mp hperm |>.2.2 a (by simp); omega
        subst ha
        refine ⟨rfl, ?_⟩
        have hav01 : Avoids1342 [0, 1] := fun i j k t hij hjk hkt ht ⟨h1, h2, h3⟩ => by
          simp at ht; omega
        simp [slots, validSlots, hav01]
      have h_ind1 : IsSkewIndec [0] := ⟨by simp, fun c hc1 hc2 => by simp at hc2; omega⟩
      have hdp1_1 : (dpPair 1).1 s = if s = 1 then 1 else 0 := by unfold dpPair; rfl
      have hdp1_2 : (dpPair 1).2 s = if s = 1 then 1 else 0 := by unfold dpPair; rfl
      constructor
      · rw [hdp1_1]
        by_cases hs : s = 1
        · subst hs
          have h_uniq : Unique {q : IndecList 1 // slots q.1 = 1} :=
            { default := ⟨⟨[0], List.Perm.refl _, fun _ _ _ _ hij hjk hkt ht _ => by simp at ht; omega, h_ind1⟩,
                (h_av1 ⟨[0], List.Perm.refl _, fun _ _ _ _ hij hjk hkt ht _ => by simp at ht; omega⟩).2⟩
              uniq := fun ⟨⟨l, hp, ha, hi⟩, _⟩ => by
                apply Subtype.ext; apply Subtype.ext
                exact (h_av1 ⟨l, hp, ha⟩).1 }
          let : Unique {q : IndecList 1 // slots q.1 = 1} := h_uniq
          exact Nat.card_unique
        · have h_empty : IsEmpty {q : IndecList 1 // slots q.1 = s} := ⟨fun q =>
            hs (q.2.symm.trans (h_av1 ⟨q.1.1, q.1.2.1, q.1.2.2.1⟩).2)⟩
          let : Fintype {q : IndecList 1 // slots q.1 = s} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, if_neg hs]
      · rw [hdp1_2]
        by_cases hs : s = 1
        · subst hs
          have h_uniq : Unique {p : AvList 1 // slots p.1 = 1} :=
            { default := ⟨⟨[0], List.Perm.refl _, fun _ _ _ _ hij hjk hkt ht _ => by simp at ht; omega⟩,
                (h_av1 ⟨[0], List.Perm.refl _, fun _ _ _ _ hij hjk hkt ht _ => by simp at ht; omega⟩).2⟩
              uniq := fun ⟨p, _⟩ => by
                apply Subtype.ext; apply Subtype.ext
                exact (h_av1 p).1 }
          let : Unique {p : AvList 1 // slots p.1 = 1} := h_uniq
          exact Nat.card_unique
        · have h_empty : IsEmpty {p : AvList 1 // slots p.1 = s} := ⟨fun p =>
            hs (p.2.symm.trans (h_av1 p.1).2)⟩
          let : Fintype {p : AvList 1 // slots p.1 = s} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, if_neg hs]
    · have h_ind_card : Nat.card {q : IndecList (n + 2) // slots q.1 = s} = (dpPair (n + 2)).1 s := by
        rw [dpPair_indec_succ_succ]
        have heq_slots : ∀ (x : Σ m : Fin (n + 1), AvList m.1 × Σ q : IndecList (n + 1 - m.1), Fin (slots q.1)),
            slots ((indecInsertEquiv (n + 2) (by omega)).symm x).1 =
              slots x.2.1.1 + x.2.2.2.1 + 2 := by
          rintro ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩, j⟩
          set r := n + 1 - m.1
          set k := (validSlots Q)[j.1]'j.isLt
          have h_comb_eq : ((indecInsertEquiv (n + 2) (by omega)).symm
              ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, hindQ⟩, j⟩).1 = combineList r k P Q := rfl
          rw [h_comb_eq]
          have hk_mem : k ∈ validSlots Q := List.getElem_mem j.isLt
          have hQr := (perm_range_iff Q).mp hQ
          have hk_spec : 1 ≤ k ∧ k ≤ r ∧ Avoids1342 (Q.take k ++ r :: Q.drop k) := by
            have := (mem_validSlots_iff hQr.1).mp hk_mem; omega
          rw [combineList_slots hP hQ hAP hk_spec.2.2 hk_spec.2.1]
          have h1r : 1 ≤ r := by rw [← hQr.1]; exact hindQ.1
          rw [validSlots_insert_indec hQ h1r hAQ hindQ j.isLt]
          dsimp only
          omega
        have e0 : {q : IndecList (n + 2) // slots q.1 = s} ≃
            {x : Σ m : Fin (n + 1), AvList m.1 × Σ q : IndecList (n + 1 - m.1), Fin (slots q.1) //
              slots x.2.1.1 + x.2.2.2.1 + 2 = s} :=
          Equiv.subtypeEquiv (indecInsertEquiv (n + 2) (by omega)) fun q => by
            have hinv : (indecInsertEquiv (n + 2) (by omega)).symm
                ((indecInsertEquiv (n + 2) (by omega)) q) = q :=
              (indecInsertEquiv (n + 2) (by omega)).left_inv q
            rw [← heq_slots ((indecInsertEquiv (n + 2) (by omega)) q), hinv]
        have e1 : {q : IndecList (n + 2) // slots q.1 = s} ≃
            Σ m : Fin (n + 1), {y : AvList m.1 × Σ q : IndecList (n + 1 - m.1), Fin (slots q.1) //
              slots y.1.1 + y.2.2.1 + 2 = s} :=
          Equiv.trans e0
            { toFun := fun ⟨⟨m, y⟩, hy⟩ => ⟨m, ⟨y, hy⟩⟩
              invFun := fun ⟨m, ⟨y, hy⟩⟩ => ⟨⟨m, y⟩, hy⟩
              left_inv := fun ⟨⟨m, y⟩, hy⟩ => rfl
              right_inv := fun ⟨m, ⟨y, hy⟩⟩ => rfl }
        by_cases hs2 : s < 2
        · rw [if_pos hs2]
          have h_empty : IsEmpty {q : IndecList (n + 2) // slots q.1 = s} := ⟨fun q => by
            rcases e1 q with ⟨m, ⟨y, hy⟩⟩
            omega⟩
          let : Fintype {q : IndecList (n + 2) // slots q.1 = s} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
        · rw [if_neg hs2]
          have hpair_prod : ∀ (m : Fin (n + 1)) (t' t : Fin (s - 1)) (ht : t' = t)
              (u' : Finset.Ico (s - t'.1 - 1) (n + 2 - m.1))
              (u : Finset.Ico (s - t.1 - 1) (n + 2 - m.1)) (hu : u'.1 = u.1)
              (p' : {p : AvList m.1 // slots p.1 = t'.1}) (p : {p : AvList m.1 // slots p.1 = t.1}) (hp : p'.1 = p.1)
              (q' : {q : IndecList (n + 1 - m.1) // slots q.1 = u'.1}) (q : {q : IndecList (n + 1 - m.1) // slots q.1 = u.1}) (hq : q'.1 = q.1),
              HEq (⟨u', p', q'⟩ : Σ u : Finset.Ico (s - t'.1 - 1) (n + 2 - m.1),
                {p : AvList m.1 // slots p.1 = t'.1} × {q : IndecList (n + 1 - m.1) // slots q.1 = u.1})
                (⟨u, p, q⟩ : Σ u : Finset.Ico (s - t.1 - 1) (n + 2 - m.1),
                {p : AvList m.1 // slots p.1 = t.1} × {q : IndecList (n + 1 - m.1) // slots q.1 = u.1}) := by
            rintro m t' t rfl u' u hu p' p hp q' q hq
            rw [heq_iff_eq]
            have hu_eq : u' = u := Subtype.ext hu
            subst hu_eq
            exact Sigma.ext rfl (by rw [heq_iff_eq]; exact Prod.ext (Subtype.ext hp) (Subtype.ext hq))
          have e2 (m : Fin (n + 1)) :
              {y : AvList m.1 × Σ q : IndecList (n + 1 - m.1), Fin (slots q.1) //
                slots y.1.1 + y.2.2.1 + 2 = s} ≃
              Σ t : Fin (s - 1), Σ u : Finset.Ico (s - t.1 - 1) (n + 2 - m.1),
                {p : AvList m.1 // slots p.1 = t.1} ×
                {q : IndecList (n + 1 - m.1) // slots q.1 = u.1} :=
            { toFun := fun ⟨⟨p, ⟨q, j⟩⟩, hpj⟩ =>
                have hpj' : slots p.1 + j.1 + 2 = s := hpj
                have hqlen : q.1.length = n + 1 - m.1 := (perm_range_iff q.1).mp q.2.1 |>.1
                have hq_le : slots q.1 ≤ n + 1 - m.1 := (slots_le_length q.1).trans hqlen.le
                have hm_lt := m.isLt
                have hj_lt := j.isLt
                ⟨⟨slots p.1, by omega⟩,
                 ⟨slots q.1, Finset.mem_Ico.mpr (by change s - slots p.1 - 1 ≤ slots q.1 ∧ slots q.1 < n + 2 - m.1; omega)⟩,
                 ⟨p, rfl⟩, ⟨q, rfl⟩⟩
              invFun := fun ⟨t, u, ⟨p, hp⟩, ⟨q, hq⟩⟩ =>
                have hu := Finset.mem_Ico.mp u.2
                ⟨⟨p, ⟨q, ⟨s - t.1 - 2, by rw [hq]; omega⟩⟩⟩, by dsimp only; rw [hp]; omega⟩
              left_inv := fun ⟨⟨p, ⟨q, j⟩⟩, hpj⟩ => by
                apply Subtype.ext
                dsimp only
                congr 1
                refine Sigma.ext rfl ?_
                rw [heq_iff_eq]
                apply Fin.ext
                dsimp only at hpj ⊢
                omega
              right_inv := fun ⟨t, u, ⟨p, hp⟩, ⟨q, hq⟩⟩ => by
                refine Sigma.ext (Fin.ext hp) ?_
                exact hpair_prod m ⟨slots p.1, _⟩ t (Fin.ext hp) ⟨slots q.1, _⟩ u hq
                  ⟨p, rfl⟩ ⟨p, hp⟩ rfl ⟨q, rfl⟩ ⟨q, hq⟩ rfl }
          rw [Nat.card_congr e1, nat_card_sigma_fin]
          rw [Fin.sum_univ_eq_sum_range (fun m => Nat.card
            {y : AvList m × Σ q : IndecList (n + 1 - m), Fin (slots q.1) //
              slots y.1.1 + y.2.2.1 + 2 = s}) (n + 1)]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          let mfin : Fin (n + 1) := ⟨m, hm⟩
          rw [Nat.card_congr (e2 mfin), nat_card_sigma_fin]
          rw [Fin.sum_univ_eq_sum_range (fun t => Nat.card
            (Σ u : Finset.Ico (s - t - 1) (n + 2 - m),
              {p : AvList m // slots p.1 = t} × {q : IndecList (n + 1 - m) // slots q.1 = u.1})) (s - 1)]
          refine Finset.sum_congr rfl fun t ht => ?_
          let : ∀ u : Finset.Ico (s - t - 1) (n + 2 - m), Fintype
              ({p : AvList m // slots p.1 = t} × {q : IndecList (n + 1 - m) // slots q.1 = u.1}) :=
            fun u => Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
          have hsum : (∑ u : Finset.Ico (s - t - 1) (n + 2 - m),
              Fintype.card ({p : AvList m // slots p.1 = t} × {q : IndecList (n + 1 - m) // slots q.1 = u.1})) =
              ∑ u ∈ Finset.Ico (s - t - 1) (n + 2 - m),
                Nat.card {p : AvList m // slots p.1 = t} * Nat.card {q : IndecList (n + 1 - m) // slots q.1 = u} := by
            rw [← Finset.sum_coe_sort (Finset.Ico (s - t - 1) (n + 2 - m)) (fun u =>
              Nat.card {p : AvList m // slots p.1 = t} * Nat.card {q : IndecList (n + 1 - m) // slots q.1 = u})]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Nat.card_eq_fintype_card, Nat.card_prod]
          rw [hsum, ← Finset.mul_sum]
          rw [(ih m (by omega) t).2]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          exact (ih (n + 1 - m) (by omega) u).1
      refine ⟨h_ind_card, ?_⟩
      rw [dpPair_av_succ_succ]
      have heq_skew : ∀ (x : Σ m : Fin (n + 2), AvList m.1 × IndecList (n + 2 - m.1)),
          slots ((skewDecomposeEquiv (n + 2) (by omega)).symm x).1 =
            slots x.2.1.1 + slots x.2.2.1 := by
        rintro ⟨m, ⟨P, hP, hAP⟩, ⟨Q, hQ, hAQ, _⟩⟩
        exact slots_skew_sum hP hQ hAP hAQ
      have e0 : {p : AvList (n + 2) // slots p.1 = s} ≃
          {x : Σ m : Fin (n + 2), AvList m.1 × IndecList (n + 2 - m.1) //
            slots x.2.1.1 + slots x.2.2.1 = s} :=
        Equiv.subtypeEquiv (skewDecomposeEquiv (n + 2) (by omega)) fun p => by
          have hinv : (skewDecomposeEquiv (n + 2) (by omega)).symm
              ((skewDecomposeEquiv (n + 2) (by omega)) p) = p :=
            (skewDecomposeEquiv (n + 2) (by omega)).left_inv p
          rw [← heq_skew ((skewDecomposeEquiv (n + 2) (by omega)) p), hinv]
      have e1 : {p : AvList (n + 2) // slots p.1 = s} ≃
          Σ m : Fin (n + 2), {y : AvList m.1 × IndecList (n + 2 - m.1) //
            slots y.1.1 + slots y.2.1 = s} :=
        Equiv.trans e0
          { toFun := fun ⟨⟨m, y⟩, hy⟩ => ⟨m, ⟨y, hy⟩⟩
            invFun := fun ⟨m, ⟨y, hy⟩⟩ => ⟨⟨m, y⟩, hy⟩
            left_inv := fun ⟨⟨m, y⟩, hy⟩ => rfl
            right_inv := fun ⟨m, ⟨y, hy⟩⟩ => rfl }
      have e2 (m : ℕ) :
          {y : AvList m × IndecList (n + 2 - m) // slots y.1.1 + slots y.2.1 = s} ≃
          Σ t : Fin (s + 1), {p : AvList m // slots p.1 = t.1} ×
            {q : IndecList (n + 2 - m) // slots q.1 = s - t.1} :=
        { toFun := fun ⟨⟨p, q⟩, hpq⟩ =>
            have hpq' : slots p.1 + slots q.1 = s := hpq
            ⟨⟨slots p.1, by omega⟩, ⟨p, rfl⟩, ⟨q, by change slots q.1 = s - slots p.1; omega⟩⟩
          invFun := fun ⟨t, ⟨p, hp⟩, ⟨q, hq⟩⟩ => ⟨⟨p, q⟩, by dsimp only; rw [hp, hq]; omega⟩
          left_inv := fun ⟨⟨p, q⟩, hpq⟩ => by apply Subtype.ext; rfl
          right_inv := fun ⟨t, ⟨p, hp⟩, ⟨q, hq⟩⟩ => by
            refine Sigma.ext (Fin.ext hp) ?_
            have hpr : ∀ (t' t : Fin (s + 1)) (ht : t' = t)
                (p' : {p : AvList m // slots p.1 = t'.1}) (p : {p : AvList m // slots p.1 = t.1}) (hp' : p'.1 = p.1)
                (q' : {q : IndecList (n + 2 - m) // slots q.1 = s - t'.1})
                (q : {q : IndecList (n + 2 - m) // slots q.1 = s - t.1}) (hq' : q'.1 = q.1),
                HEq (p', q') (p, q) := by
              rintro t' t rfl p' p hp' q' q hq'
              rw [heq_iff_eq]
              exact Prod.ext (Subtype.ext hp') (Subtype.ext hq')
            exact hpr ⟨slots p.1, _⟩ t (Fin.ext hp) ⟨p, rfl⟩ ⟨p, hp⟩ rfl ⟨q, _⟩ ⟨q, hq⟩ rfl }
      rw [Nat.card_congr e1, nat_card_sigma_fin]
      rw [Fin.sum_univ_eq_sum_range (fun m => Nat.card
        {y : AvList m × IndecList (n + 2 - m) // slots y.1.1 + slots y.2.1 = s}) (n + 2)]
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2)]
      congr 1
      · rw [Nat.card_congr (e2 0), nat_card_sigma_fin]
        rw [Fin.sum_univ_eq_sum_range (fun t => Nat.card
          ({p : AvList 0 // slots p.1 = t} × {q : IndecList (n + 2 - 0) // slots q.1 = s - t})) (s + 1)]
        have h0_sum : (∑ t ∈ Finset.range (s + 1), Nat.card
            ({p : AvList 0 // slots p.1 = t} × {q : IndecList (n + 2 - 0) // slots q.1 = s - t})) =
            Nat.card {q : IndecList (n + 2) // slots q.1 = s} := by
          trans ∑ t ∈ Finset.range (s + 1),
              (if t = 0 then Nat.card {q : IndecList (n + 2) // slots q.1 = s} else 0)
          · refine Finset.sum_congr rfl fun t _ => ?_
            rw [Nat.card_prod, (ih 0 (by omega) t).2]
            simp only [dpPair]
            split_ifs with ht0
            · subst ht0; simp
            · simp
          · simp
        rw [h0_sum, h_ind_card]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        rw [Nat.card_congr (e2 m), nat_card_sigma_fin]
        rw [Fin.sum_univ_eq_sum_range (fun t => Nat.card
          ({p : AvList m // slots p.1 = t} × {q : IndecList (n + 2 - m) // slots q.1 = s - t})) (s + 1)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.card_prod, (ih m (by omega) t).2, (ih (n + 2 - m) (by omega) (s - t)).1]

end DPAndCount

section AlgebraicPart

private lemma dpPair_gt_zero {n s : ℕ} (hs : n < s) :
    (dpPair n).1 s = 0 ∧ (dpPair n).2 s = 0 := by
  have h1 := dpPair_card n s
  have h_empty1 : IsEmpty {q : IndecList n // slots q.1 = s} := ⟨fun q => by
    have hlen : q.1.1.length = n := (perm_range_iff q.1.1).mp q.1.2.1 |>.1
    have hle : slots q.1.1 ≤ n := (slots_le_length q.1.1).trans hlen.le
    omega⟩
  have h_empty2 : IsEmpty {p : AvList n // slots p.1 = s} := ⟨fun p => by
    have hlen : p.1.1.length = n := (perm_range_iff p.1.1).mp p.1.2.1 |>.1
    have hle : slots p.1.1 ≤ n := (slots_le_length p.1.1).trans hlen.le
    omega⟩
  let : Fintype {q : IndecList n // slots q.1 = s} := Fintype.ofFinite _
  let : Fintype {p : AvList n // slots p.1 = s} := Fintype.ofFinite _
  constructor
  · rw [← h1.1, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [← h1.2, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

private lemma card_avList_eq_sum_dp (n : ℕ) :
    Nat.card (AvList n) = ∑ s ∈ Finset.range (n + 1), (dpPair n).2 s := by
  have e : AvList n ≃ Σ s : Fin (n + 1), {p : AvList n // slots p.1 = s.1} :=
    { toFun := fun p =>
        have hlen : p.1.length = n := (perm_range_iff p.1).mp p.2.1 |>.1
        have hle : slots p.1 ≤ n := (slots_le_length p.1).trans hlen.le
        ⟨⟨slots p.1, by omega⟩, ⟨p, rfl⟩⟩
      invFun := fun ⟨_, p⟩ => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨s, ⟨p, hp⟩⟩ => by
        refine Sigma.ext (Fin.ext hp) ?_
        have hpr : ∀ (s' s : Fin (n + 1)) (hs : s' = s)
            (p' : {p : AvList n // slots p.1 = s'.1}) (p : {p : AvList n // slots p.1 = s.1}),
            p'.1 = p.1 → HEq p' p := by
          rintro s' s rfl p' p hpp
          rw [heq_iff_eq]
          exact Subtype.ext hpp
        exact hpr ⟨slots p.1, _⟩ s (Fin.ext hp) ⟨p, rfl⟩ ⟨p, hp⟩ rfl }
  rw [Nat.card_congr e, nat_card_sigma_fin]
  rw [Fin.sum_univ_eq_sum_range (fun s => Nat.card {p : AvList n // slots p.1 = s}) (n + 1)]
  refine Finset.sum_congr rfl fun s _ => (dpPair_card n s).2

private lemma ps_coeff_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i PowerSeries.X * PowerSeries.coeff j f)]
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hi; simp [PowerSeries.coeff_X, hi]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma ps_coeff_X_mul_zero {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma ps_deriv_mul (f g : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f * g) = f * PowerSeries.derivative ℚ g + g * PowerSeries.derivative ℚ f :=
  (PowerSeries.derivative ℚ).leibniz f g

private lemma ps_coeff_mul_X {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (f * PowerSeries.X) = PowerSeries.coeff n f := by
  rw [mul_comm, ps_coeff_X_mul]

private lemma ps_constantCoeff_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma powerSeries_mul_eq_zero_of_const_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {h g : PowerSeries R} (hc : PowerSeries.constantCoeff h ≠ 0) (h0 : h * g = 0) : g = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc0 : PowerSeries.coeff n (h * g) = 0 := by rw [h0, map_zero]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i h * PowerSeries.coeff j g)] at hc0
    rw [Finset.sum_range_succ'] at hc0
    have hrest : (∑ i ∈ Finset.range n,
        PowerSeries.coeff (i + 1) h * PowerSeries.coeff (n - (i + 1)) g) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        rw [ih (n - (i + 1)) (by omega), map_zero, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hc0
    rw [map_zero]
    exact (mul_eq_zero.mp hc0).resolve_left hc

private lemma powerSeries_X_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {c : R} (hc : c ≠ 0) {g : PowerSeries R}
    (h0 : PowerSeries.C c * PowerSeries.X * g = 0) : g = 0 := by
  ext n
  have h1 : PowerSeries.coeff (n + 1) (PowerSeries.C c * PowerSeries.X * g) = 0 := by
    rw [h0, map_zero]
  rw [mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_mul] at h1
  rw [map_zero]
  exact (mul_eq_zero.mp h1).resolve_left hc

private noncomputable def eval1 : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 1)

private noncomputable def liftC : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) :=
  PowerSeries.map Polynomial.C

private lemma eval1_liftC (f : PowerSeries ℚ) : eval1 (liftC f) = f := by
  ext n
  simp [eval1, liftC, PowerSeries.coeff_map]

private lemma eval1_X : eval1 (PowerSeries.X : PowerSeries (Polynomial ℚ)) = PowerSeries.X := by
  ext n
  simp [eval1, PowerSeries.coeff_X]

private lemma eval1_C (p : Polynomial ℚ) :
    eval1 (PowerSeries.C p) = PowerSeries.C (Polynomial.eval 1 p) := by
  ext n
  simp [eval1, PowerSeries.coeff_C]

private lemma liftC_X : liftC (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X := by
  ext n
  simp [liftC, PowerSeries.coeff_X]

private def catCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => ∑ i ∈ Finset.range (n + 1), if _hi : i < n + 1 then catCoeff i * catCoeff (n - i) else 0

private lemma catCoeff_succ (n : ℕ) :
    catCoeff (n + 1) = ∑ i ∈ Finset.range (n + 1), catCoeff i * catCoeff (n - i) := by
  simp only [catCoeff]
  refine Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)

private noncomputable def catQ : PowerSeries ℚ := PowerSeries.mk catCoeff

private lemma catQ_eq : catQ = 1 + PowerSeries.X * catQ ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [catQ, catCoeff]
  · rw [catQ, PowerSeries.coeff_mk, catCoeff_succ, map_add, PowerSeries.coeff_one,
      if_neg (by omega), zero_add, ps_coeff_X_mul, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk catCoeff) * PowerSeries.coeff j (PowerSeries.mk catCoeff))]
    simp [PowerSeries.coeff_mk]

private noncomputable def C2 : PowerSeries ℚ :=
  catQ.subst (2 * PowerSeries.X)

private lemma C2_eq : C2 = 1 + 2 * PowerSeries.X * C2 ^ 2 := by
  have hhas : PowerSeries.HasSubst (2 * PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h := congrArg (PowerSeries.substAlgHom hhas) catQ_eq
  rw [map_add, map_one, map_mul, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at h
  simpa [C2, mul_assoc] using h

private noncomputable def R_ps : PowerSeries ℚ := 1 - 4 * PowerSeries.X * C2

private lemma R_ps_const : PowerSeries.constantCoeff R_ps = 1 := by
  simp [R_ps]

private lemma R_ps_sq : R_ps ^ 2 = 1 - 8 * PowerSeries.X := by
  have hC : C2 - 2 * PowerSeries.X * C2 ^ 2 = 1 := by
    calc C2 - 2 * PowerSeries.X * C2 ^ 2 = (1 + 2 * PowerSeries.X * C2 ^ 2) - 2 * PowerSeries.X * C2 ^ 2 := by
          rw [← C2_eq]
      _ = 1 := by ring
  calc R_ps ^ 2 = 1 - 8 * PowerSeries.X * (C2 - 2 * PowerSeries.X * C2 ^ 2) := by
        simp only [R_ps]; ring
    _ = 1 - 8 * PowerSeries.X := by rw [hC, mul_one]

private noncomputable def d_sol : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff (n + 1) (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2 - (1 - 8 * PowerSeries.X) * R_ps) / 32

private lemma d_sol_mul :
    32 * PowerSeries.X * d_sol =
      1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2 - (1 - 8 * PowerSeries.X) * R_ps := by
  ext n
  rcases n with _ | n
  · simp [R_ps_const, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [mul_assoc, show (32 : PowerSeries ℚ) = PowerSeries.C 32 from rfl,
      PowerSeries.coeff_C_mul, ps_coeff_X_mul, d_sol, PowerSeries.coeff_mk]
    ring

private lemma d_sol_quad :
    16 * PowerSeries.X * d_sol ^ 2 -
      (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * d_sol + (1 + PowerSeries.X) ^ 3 = 0 := by
  refine powerSeries_X_mul_eq_zero (c := 64) (by norm_num) ?_
  set P : PowerSeries ℚ := 1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2
  have h_id : (PowerSeries.C (64 : ℚ)) * PowerSeries.X *
      (16 * PowerSeries.X * d_sol ^ 2 - P * d_sol + (1 + PowerSeries.X) ^ 3) =
      (32 * PowerSeries.X * d_sol) ^ 2 - 2 * P * (32 * PowerSeries.X * d_sol) +
        64 * PowerSeries.X * (1 + PowerSeries.X) ^ 3 := by
    change (64 : PowerSeries ℚ) * PowerSeries.X * _ = _
    ring
  rw [h_id, d_sol_mul]
  have h_diff : (P - (1 - 8 * PowerSeries.X) * R_ps) ^ 2 -
      2 * P * (P - (1 - 8 * PowerSeries.X) * R_ps) + 64 * PowerSeries.X * (1 + PowerSeries.X) ^ 3 =
      -P ^ 2 + (1 - 8 * PowerSeries.X) ^ 2 * R_ps ^ 2 + 64 * PowerSeries.X * (1 + PowerSeries.X) ^ 3 := by
    ring
  rw [h_diff, R_ps_sq]
  dsimp only [P]
  ring

private lemma d_sol_const : PowerSeries.constantCoeff d_sol = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, d_sol, PowerSeries.coeff_mk]
  have hc1R : PowerSeries.coeff 1 R_ps = -4 := by
    have hC2_0 : PowerSeries.coeff 0 C2 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      have := congrArg PowerSeries.constantCoeff C2_eq
      simpa using this
    rw [R_ps, map_sub, PowerSeries.coeff_one, if_neg (by omega), zero_sub,
      show (4 : PowerSeries ℚ) * PowerSeries.X * C2 = PowerSeries.C 4 * (PowerSeries.X * C2) from by
        rw [mul_assoc, (map_ofNat PowerSeries.C 4).symm],
      PowerSeries.coeff_C_mul, ps_coeff_X_mul, hC2_0]
    norm_num
  have h1 : PowerSeries.coeff 1 ((1 - 8 * PowerSeries.X) * R_ps) = -12 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (1 - 8 * PowerSeries.X) * PowerSeries.coeff j R_ps),
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : PowerSeries.coeff 0 (1 - 8 * PowerSeries.X : PowerSeries ℚ) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    have h1c : PowerSeries.coeff 1 (1 - 8 * PowerSeries.X : PowerSeries ℚ) = -8 := by
      rw [map_sub, PowerSeries.coeff_one, if_neg one_ne_zero, zero_sub,
        (map_ofNat PowerSeries.C 8).symm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp
    rw [h0, h1c, PowerSeries.coeff_zero_eq_constantCoeff, R_ps_const, hc1R]
    norm_num
  change (PowerSeries.coeff 1 (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2 - (1 - 8 * PowerSeries.X) * R_ps)) / 32 = 1
  rw [map_sub, map_sub, map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add,
    (map_ofNat PowerSeries.C 20).symm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    show (8 : PowerSeries ℚ) * PowerSeries.X ^ 2 = PowerSeries.C 8 * (PowerSeries.X * PowerSeries.X) from by
      rw [pow_two, (map_ofNat PowerSeries.C 8).symm],
    PowerSeries.coeff_C_mul, ps_coeff_X_mul, PowerSeries.coeff_X, h1]
  norm_num

private noncomputable def uP : Polynomial ℚ := Polynomial.X
private noncomputable def uS : PowerSeries (Polynomial ℚ) := PowerSeries.C uP
private noncomputable def xS : PowerSeries (Polynomial ℚ) := PowerSeries.X

private lemma eval1_uS : eval1 uS = 1 := by
  rw [uS, eval1_C]
  simp [uP]

private lemma eval1_xS : eval1 xS = PowerSeries.X := eval1_X

private noncomputable def J_sol_num : PowerSeries (Polynomial ℚ) :=
  let R_p := liftC R_ps
  let α_p := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * (3 + R_p)
  let β_p := PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * (1 + 4 * xS - R_p)
  let t_sub := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * β_p * uS
  let C_p := (liftC catQ).subst t_sub
  let S_p := 1 - 2 * t_sub * C_p
  (1 - α_p * uS) * S_p - (1 + (xS - 1) * uS)

private lemma J_sol_num_props :
    let R_p := liftC R_ps
    let α_p := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * (3 + R_p)
    let β_p := PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * (1 + 4 * xS - R_p)
    eval1 J_sol_num = 0 ∧
    PowerSeries.constantCoeff J_sol_num = 0 ∧
    (J_sol_num + (1 + (xS - 1) * uS)) ^ 2 = (1 - α_p * uS) ^ 2 * (1 - β_p * uS) := by
  set R_p := liftC R_ps
  set α_p := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * (3 + R_p)
  set β_p := PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * (1 + 4 * xS - R_p)
  set t_sub := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * β_p * uS
  set C_p := (liftC catQ).subst t_sub
  set S_p := 1 - 2 * t_sub * C_p
  have hR_const : PowerSeries.constantCoeff R_p = 1 := by
    dsimp only [R_p]
    rw [liftC, ps_constantCoeff_map, R_ps_const, map_one]
  have ht_const : PowerSeries.constantCoeff t_sub = 0 := by
    simp [t_sub, β_p, xS, hR_const]
  have hS_const : PowerSeries.constantCoeff S_p = 1 := by
    dsimp only [S_p]
    rw [map_sub, map_one, map_mul, map_mul, ht_const, mul_zero, zero_mul, sub_zero]
  have hhas : PowerSeries.HasSubst t_sub := PowerSeries.HasSubst.of_constantCoeff_zero' ht_const
  have hcat_p : liftC catQ = 1 + xS * (liftC catQ) ^ 2 := by
    have := congrArg liftC catQ_eq
    simpa [liftC, xS, liftC_X] using this
  have hC_p : C_p = 1 + t_sub * C_p ^ 2 := by
    have := congrArg (PowerSeries.substAlgHom hhas) hcat_p
    rw [map_add, map_one, map_mul, map_pow, xS, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at this
    simpa [C_p, mul_assoc] using this
  have hS_sq : S_p ^ 2 = 1 - β_p * uS := by
    have h4 : 4 * t_sub = β_p * uS := by
      have h4c : (4 : PowerSeries (Polynomial ℚ)) * PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) = 1 := by
        rw [(map_ofNat (PowerSeries.C.comp Polynomial.C) 4).symm]
        change PowerSeries.C (Polynomial.C 4) * PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) = 1
        rw [← map_mul, ← map_mul]
        norm_num
      dsimp only [t_sub]
      rw [← mul_assoc, ← mul_assoc, h4c, one_mul]
    have hsub : C_p - t_sub * C_p ^ 2 = 1 := by
      calc C_p - t_sub * C_p ^ 2 = (1 + t_sub * C_p ^ 2) - t_sub * C_p ^ 2 := by rw [← hC_p]
        _ = 1 := by ring
    calc S_p ^ 2 = 1 - 4 * t_sub * (C_p - t_sub * C_p ^ 2) := by
          simp only [S_p]; ring
      _ = 1 - 4 * t_sub := by rw [hsub, mul_one]
      _ = 1 - β_p * uS := by rw [h4]
  have heval_S : eval1 S_p = PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps) := by
    have hev_sq : (eval1 S_p) ^ 2 = (PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) ^ 2 := by
      rw [← map_pow, hS_sq]
      simp only [map_sub, map_one, map_mul, map_add, map_ofNat, eval1_uS, mul_one, β_p, xS, R_p]
      rw [eval1_liftC, eval1_C, eval1_X]
      simp only [Polynomial.eval_C]
      have h_alg : (PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) ^ 2 =
          PowerSeries.C (1 / 4 : ℚ) * (1 + 2 * R_ps + R_ps ^ 2) := by
        rw [mul_pow, ← map_pow]; ring
      rw [h_alg, R_ps_sq]
      change 1 - PowerSeries.C (1 / 2 : ℚ) * (1 + 4 * PowerSeries.X - R_ps) =
        PowerSeries.C (1 / 4 : ℚ) * (1 + 2 * R_ps + (1 - 8 * PowerSeries.X))
      have h_one_sub : (1 : PowerSeries ℚ) - PowerSeries.C (1 / 2 : ℚ) = PowerSeries.C (1 / 2 : ℚ) := by
        rw [show (1 : PowerSeries ℚ) = PowerSeries.C 1 from rfl, ← map_sub]; norm_num
      have h12 : PowerSeries.C (1 / 2 : ℚ) = PowerSeries.C (1 / 4 : ℚ) * 2 := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
      calc (1 : PowerSeries ℚ) - PowerSeries.C (1 / 2 : ℚ) * (1 + 4 * PowerSeries.X - R_ps)
          = ((1 : PowerSeries ℚ) - PowerSeries.C (1 / 2 : ℚ)) -
              PowerSeries.C (1 / 2 : ℚ) * (4 * PowerSeries.X - R_ps) := by ring
        _ = PowerSeries.C (1 / 2 : ℚ) - PowerSeries.C (1 / 2 : ℚ) * (4 * PowerSeries.X - R_ps) := by
            rw [h_one_sub]
        _ = PowerSeries.C (1 / 4 : ℚ) * (1 + 2 * R_ps + (1 - 8 * PowerSeries.X)) := by
            rw [h12]; ring
    have hmul0 : (eval1 S_p + PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) *
        (eval1 S_p - PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) = 0 := by
      linear_combination hev_sq
    have hconst_S : PowerSeries.constantCoeff (eval1 S_p) = 1 := by
      rw [eval1, ps_constantCoeff_map, hS_const, map_one]
    have hconst_sum : PowerSeries.constantCoeff (eval1 S_p + PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) ≠ 0 := by
      simp only [map_add, map_mul, map_one, hconst_S, PowerSeries.constantCoeff_C, R_ps_const]
      norm_num
    exact sub_eq_zero.mp (powerSeries_mul_eq_zero_of_const_ne_zero hconst_sum hmul0)
  have hJ_unfold : J_sol_num = (1 - α_p * uS) * S_p - (1 + (xS - 1) * uS) := rfl
  have heval_N : eval1 J_sol_num = 0 := by
    rw [hJ_unfold, map_sub, map_mul, heval_S]
    simp only [map_sub, map_add, map_one, map_mul, map_ofNat, eval1_uS, eval1_xS,
      mul_one, α_p, R_p, eval1_C, Polynomial.eval_C, eval1_liftC]
    have h14 : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = PowerSeries.C (1 / 8 : ℚ) := by
      rw [← map_mul]; norm_num
    have h12 : PowerSeries.C (1 / 2 : ℚ) = PowerSeries.C (1 / 8 : ℚ) * 4 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num
    have hX : PowerSeries.X = PowerSeries.C (1 / 8 : ℚ) * (8 * PowerSeries.X) := by
      rw [← mul_assoc, ← map_ofNat PowerSeries.C 8, ← map_mul]; norm_num
    have hsq : R_ps * R_ps = 1 - 8 * PowerSeries.X := by rw [← pow_two, R_ps_sq]
    calc (1 - PowerSeries.C (1 / 4 : ℚ) * (3 + R_ps)) * (PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps)) -
          (1 + (PowerSeries.X - 1))
        = (PowerSeries.C (1 / 2 : ℚ) * (1 + R_ps) -
            (PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (1 / 2 : ℚ)) * (3 + R_ps) * (1 + R_ps)) -
            PowerSeries.X := by ring
      _ = PowerSeries.C (1 / 8 : ℚ) * (4 * (1 + R_ps) - (3 + R_ps) * (1 + R_ps) - 8 * PowerSeries.X) := by
          rw [h14]
          conv_lhs => rw [h12, hX]
          ring
      _ = PowerSeries.C (1 / 8 : ℚ) * (1 - R_ps * R_ps - 8 * PowerSeries.X) := by ring
      _ = PowerSeries.C (1 / 8 : ℚ) * (1 - (1 - 8 * PowerSeries.X) - 8 * PowerSeries.X) := by rw [hsq]
      _ = 0 := by ring
  have hconst_N : PowerSeries.constantCoeff J_sol_num = 0 := by
    have hc4p : Polynomial.C (1 / 4 : ℚ) * ((3 : Polynomial ℚ) + 1) = 1 := by
      rw [show (3 : Polynomial ℚ) + 1 = Polynomial.C 4 from by
        rw [← map_ofNat Polynomial.C 3, ← map_one Polynomial.C, ← map_add]; norm_num,
        ← map_mul]
      norm_num
    rw [hJ_unfold, map_sub, map_mul, hS_const, mul_one]
    simp only [map_sub, map_add, map_one, map_mul, map_ofNat, PowerSeries.constantCoeff_C,
      xS, PowerSeries.constantCoeff_X, uS, α_p, hR_const, hc4p]
    ring
  have hsq_N : (J_sol_num + (1 + (xS - 1) * uS)) ^ 2 = (1 - α_p * uS) ^ 2 * (1 - β_p * uS) := by
    have h_eq : J_sol_num + (1 + (xS - 1) * uS) = (1 - α_p * uS) * S_p := by
      dsimp only [J_sol_num]; ring
    rw [h_eq, mul_pow, hS_sq]
  exact ⟨heval_N, hconst_N, hsq_N⟩

private noncomputable def J_sol : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    Polynomial.C (1 / 2 : ℚ) * ((PowerSeries.coeff n J_sol_num) / (uP - 1))

private lemma J_sol_mul : 2 * (uS - 1) * J_sol = J_sol_num := by
  refine PowerSeries.ext fun n => ?_
  have h_ev1 : Polynomial.eval 1 (PowerSeries.coeff n J_sol_num) = 0 := by
    have := congrArg (PowerSeries.coeff n) J_sol_num_props.1
    simpa [eval1, PowerSeries.coeff_map] using this
  have h_dvd : (uP - 1) ∣ PowerSeries.coeff n J_sol_num := by
    simpa [uP] using (Polynomial.dvd_iff_isRoot).mpr h_ev1
  have hne : uP - 1 ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [uP] at this
  have h_mul : (uP - 1) * (PowerSeries.coeff n J_sol_num / (uP - 1)) =
      PowerSeries.coeff n J_sol_num :=
    EuclideanDomain.mul_div_cancel' hne h_dvd
  rw [mul_assoc, uS, show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl,
    ← map_sub, (map_ofNat PowerSeries.C 2).symm,
    ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, J_sol, PowerSeries.coeff_mk]
  have h2c : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
  calc ((2 : Polynomial ℚ) * (uP - 1)) * (Polynomial.C (1 / 2 : ℚ) * (PowerSeries.coeff n J_sol_num / (uP - 1)))
      = ((2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ)) *
          ((uP - 1) * (PowerSeries.coeff n J_sol_num / (uP - 1))) := by ring
    _ = 1 * PowerSeries.coeff n J_sol_num := by rw [h2c, h_mul]
    _ = PowerSeries.coeff n J_sol_num := one_mul _

private lemma J_sol_const : PowerSeries.constantCoeff J_sol = 0 := by
  have h0 := congrArg PowerSeries.constantCoeff J_sol_mul
  rw [map_mul, map_mul, J_sol_num_props.2.1] at h0
  have hne : (2 : Polynomial ℚ) * (uP - 1) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [uP] at this
  simp only [uS, map_sub, PowerSeries.constantCoeff_C, map_one, map_ofNat] at h0
  exact (mul_eq_zero.mp h0).resolve_left hne

private lemma J_sol_quad :
    (uS - 1) * J_sol ^ 2 + (1 + (xS - 1) * uS) * J_sol +
      xS * uS * (liftC d_sol * uS - 1) = 0 := by
  set R_p := liftC R_ps
  set α_p := PowerSeries.C (Polynomial.C (1 / 4 : ℚ)) * (3 + R_p)
  set β_p := PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * (1 + 4 * xS - R_p)
  set d_p := liftC d_sol
  have hR_sq : R_p ^ 2 = 1 - 8 * xS := by
    have := congrArg liftC R_ps_sq
    rw [map_pow, map_sub, map_one, map_mul, map_ofNat, liftC_X] at this
    exact this
  have hd_mul : 32 * xS * d_p = 1 + 20 * xS - 8 * xS ^ 2 - (1 - 8 * xS) * R_p := by
    have := congrArg liftC d_sol_mul
    simp only [map_sub, map_add, map_one, map_mul, map_pow, map_ofNat, liftC_X] at this
    dsimp only [xS, d_p, R_p]
    exact this
  have h_num_sq := J_sol_num_props.2.2
  rw [← J_sol_mul] at h_num_sq
  have h_lhs : (2 * (uS - 1) * J_sol + (1 + (xS - 1) * uS)) ^ 2 -
      (1 - α_p * uS) ^ 2 * (1 - β_p * uS) = 0 := sub_eq_zero.mpr h_num_sq
  have h_poly : (1 + (xS - 1) * uS) ^ 2 - (1 - α_p * uS) ^ 2 * (1 - β_p * uS) =
      4 * (uS - 1) * xS * uS * (d_p * uS - 1) := by
    have h4_eq : (4 : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 4) :=
      (map_ofNat (PowerSeries.C.comp Polynomial.C) 4).symm
    have h2_eq : (2 : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 2) :=
      (map_ofNat (PowerSeries.C.comp Polynomial.C) 2).symm
    have h32_eq : (32 : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 32) :=
      (map_ofNat (PowerSeries.C.comp Polynomial.C) 32).symm
    have h32 : PowerSeries.C (Polynomial.C (32 : ℚ)) *
        ((1 + (xS - 1) * uS) ^ 2 - (1 - α_p * uS) ^ 2 * (1 - β_p * uS) -
         4 * (uS - 1) * xS * uS * (d_p * uS - 1)) = 0 := by
      have hα : 4 * α_p = 3 + R_p := by
        simp only [α_p]; rw [h4_eq, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
      have hβ : 2 * β_p = 1 + 4 * xS - R_p := by
        simp only [β_p]; rw [h2_eq, ← mul_assoc, ← map_mul, ← map_mul]; norm_num
      have h_exp : PowerSeries.C (Polynomial.C (32 : ℚ)) *
          ((1 + (xS - 1) * uS) ^ 2 - (1 - α_p * uS) ^ 2 * (1 - β_p * uS) -
           4 * (uS - 1) * xS * uS * (d_p * uS - 1)) =
          32 * (1 + (xS - 1) * uS) ^ 2 - (4 - (4 * α_p) * uS) ^ 2 * (2 - (2 * β_p) * uS) -
            4 * (uS - 1) * uS * (32 * xS * d_p * uS - 32 * xS) := by
        rw [← h32_eq]; ring
      rw [h_exp, hα, hβ, hd_mul]
      linear_combination (-uS ^ 3 * R_p + 6 * uS ^ 2 - (5 - 4 * xS) * uS ^ 3) * hR_sq
    have h_diff0 := congrArg (PowerSeries.C (Polynomial.C (1 / 32 : ℚ)) * ·) h32
    have h_canc : PowerSeries.C (Polynomial.C (1 / 32 : ℚ)) * PowerSeries.C (Polynomial.C (32 : ℚ)) = 1 := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [← mul_assoc, h_canc, one_mul, mul_zero] at h_diff0
    exact sub_eq_zero.mp h_diff0
  have h4_mul : 4 * (uS - 1) *
      ((uS - 1) * J_sol ^ 2 + (1 + (xS - 1) * uS) * J_sol + xS * uS * (d_p * uS - 1)) = 0 := by
    calc 4 * (uS - 1) *
          ((uS - 1) * J_sol ^ 2 + (1 + (xS - 1) * uS) * J_sol + xS * uS * (d_p * uS - 1))
        = (2 * (uS - 1) * J_sol + (1 + (xS - 1) * uS)) ^ 2 -
            ((1 + (xS - 1) * uS) ^ 2 - 4 * (uS - 1) * xS * uS * (d_p * uS - 1)) := by ring
      _ = (2 * (uS - 1) * J_sol + (1 + (xS - 1) * uS)) ^ 2 - (1 - α_p * uS) ^ 2 * (1 - β_p * uS) := by
            rw [← h_poly]; ring
      _ = 0 := h_lhs
  refine powerSeries_mul_eq_zero_of_const_ne_zero ?_ h4_mul
  simp only [uS, map_mul, map_sub, PowerSeries.constantCoeff_C, map_one, map_ofNat]
  intro h
  have := congrArg (Polynomial.eval 0) h
  norm_num [uP] at this

private lemma eval1_J_sol : eval1 J_sol = 1 - d_sol := by
  have h := congrArg eval1 J_sol_quad
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_zero, eval1_uS, eval1_xS,
    eval1_liftC, sub_self, zero_mul, zero_add, mul_one] at h
  have h2 : PowerSeries.C (1 : ℚ) * PowerSeries.X * (eval1 J_sol - (1 - d_sol)) = 0 := by
    simpa using show PowerSeries.X * (eval1 J_sol - (1 - d_sol)) = 0 by linear_combination h
  exact sub_eq_zero.mp (powerSeries_X_mul_eq_zero one_ne_zero h2)

private noncomputable def F_dp : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    ∑ s ∈ Finset.range (n + 1), Polynomial.C ((dpPair n).2 s : ℚ) * uP ^ s

private noncomputable def J_dp : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    ∑ s ∈ Finset.range (n + 1), Polynomial.C ((dpPair n).1 s : ℚ) * uP ^ s

private lemma poly_coeff_dp_av (n s : ℕ) :
    Polynomial.coeff (PowerSeries.coeff n F_dp) s = ((dpPair n).2 s : ℚ) := by
  rw [F_dp, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
  simp only [uP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hs : s < n + 1
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
  · rw [Finset.sum_eq_zero]
    · rw [(dpPair_gt_zero (by omega)).2, Nat.cast_zero]
    · intro b hb
      rw [Finset.mem_range] at hb
      simp [show s ≠ b by omega]

private lemma poly_coeff_dp_indec (n s : ℕ) :
    Polynomial.coeff (PowerSeries.coeff n J_dp) s = ((dpPair n).1 s : ℚ) := by
  rw [J_dp, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
  simp only [uP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hs : s < n + 1
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
  · rw [Finset.sum_eq_zero]
    · rw [(dpPair_gt_zero (by omega)).1, Nat.cast_zero]
    · intro b hb
      rw [Finset.mem_range] at hb
      simp [show s ≠ b by omega]

private lemma eval1_F_dp_coeff (n : ℕ) :
    PowerSeries.coeff n (eval1 F_dp) = (Nat.card {perm : Equiv.Perm (Fin n) // AvoidsPattern perm ![1, 3, 4, 2]} : ℚ) := by
  rw [eval1, PowerSeries.coeff_map, F_dp, PowerSeries.coeff_mk, Polynomial.coe_evalRingHom,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    uP, one_pow, mul_one]
  rw [← Nat.cast_sum, ← card_avList_eq_sum_dp, Nat.card_congr (avEquivList n)]

private lemma J_dp_const : PowerSeries.constantCoeff J_dp = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  ext s
  rw [poly_coeff_dp_indec]
  simp [dpPair]

private lemma F_dp_eq : F_dp = 1 + F_dp * J_dp := by
  ext n s
  rcases n with _ | _ | n
  · rw [map_add, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i F_dp * PowerSeries.coeff j J_dp),
      Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
      J_dp_const, mul_zero, add_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
      poly_coeff_dp_av, Polynomial.coeff_one]
    simp [dpPair]
  · rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i F_dp * PowerSeries.coeff j J_dp),
      Finset.sum_range_succ, Finset.sum_range_one, Polynomial.coeff_add,
      poly_coeff_dp_av, Polynomial.coeff_zero, zero_add, Polynomial.coeff_add,
      Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        Polynomial.coeff (PowerSeries.coeff 0 F_dp) i * Polynomial.coeff (PowerSeries.coeff 1 J_dp) j),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        Polynomial.coeff (PowerSeries.coeff 1 F_dp) i * Polynomial.coeff (PowerSeries.coeff 0 J_dp) j)]
    simp only [poly_coeff_dp_av, poly_coeff_dp_indec]
    have h01 : (dpPair 1).2 s = (if s = 1 then 1 else 0) ∧ (dpPair 1).1 s = (if s = 1 then 1 else 0) := by
      unfold dpPair; exact ⟨rfl, rfl⟩
    have h1_ind : ∀ t, (dpPair 1).1 t = if t = 1 then 1 else 0 := fun t => by unfold dpPair; rfl
    have h00 : ∀ t, (dpPair 0).1 t = 0 ∧ (dpPair 0).2 t = (if t = 0 then 1 else 0) := fun t => by
      unfold dpPair; exact ⟨rfl, rfl⟩
    simp only [h01, h1_ind, h00, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero]
  · rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i F_dp * PowerSeries.coeff j J_dp),
      Polynomial.finsetSum_coeff, poly_coeff_dp_av, dpPair_av_succ_succ]
    have h_mul_c : ∀ m, Polynomial.coeff (PowerSeries.coeff m F_dp * PowerSeries.coeff (n + 2 - m) J_dp) s =
        ∑ t ∈ Finset.range (s + 1), ((dpPair m).2 t : ℚ) * ((dpPair (n + 2 - m)).1 (s - t) : ℚ) := by
      intro m
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        Polynomial.coeff (PowerSeries.coeff m F_dp) i * Polynomial.coeff (PowerSeries.coeff (n + 2 - m) J_dp) j)]
      simp only [poly_coeff_dp_av, poly_coeff_dp_indec]
    simp_rw [h_mul_c]
    rw [show (n + 1 + 1).succ = n + 3 from rfl,
      ← Nat.Ico_zero_eq_range (a := n + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 3),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2)]
    have hm0 : (∑ t ∈ Finset.range (s + 1), ((dpPair 0).2 t : ℚ) * ((dpPair (n + 2 - 0)).1 (s - t) : ℚ)) =
        ((dpPair (n + 2)).1 s : ℚ) := by
      have h0 : ∀ t, (dpPair 0).2 t = if t = 0 then 1 else 0 := fun t => by unfold dpPair; rfl
      simp [h0]
    have hmt : (∑ t ∈ Finset.range (s + 1), ((dpPair (n + 2)).2 t : ℚ) * ((dpPair (n + 2 - (n + 2))).1 (s - t) : ℚ)) = 0 := by
      have h0 : ∀ u, (dpPair 0).1 u = 0 := fun u => by unfold dpPair; rfl
      simp [h0]
    rw [hm0, hmt, add_zero]
    push_cast
    ring_nf

private lemma J_dp_eq :
    (uS - 1) * (J_dp - xS * uS) = xS * uS ^ 2 * F_dp * (J_dp - liftC (eval1 J_dp)) := by
  ext n s
  rcases n with _ | _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, J_dp_const, xS,
      PowerSeries.constantCoeff_X, zero_mul, sub_self, mul_zero]
  · have hc1_J : PowerSeries.coeff 1 J_dp = uP := by
      ext t
      rw [poly_coeff_dp_indec]
      have h1 : (dpPair 1).1 t = if t = 1 then 1 else 0 := by unfold dpPair; rfl
      rw [h1]
      simp [uP, Polynomial.coeff_X, eq_comm]
    have hev0 : PowerSeries.constantCoeff (eval1 J_dp) = 0 := by
      rw [eval1, ps_constantCoeff_map, J_dp_const, map_zero]
    rw [uS, show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
      PowerSeries.coeff_C_mul, map_sub, hc1_J, xS, mul_comm PowerSeries.X _,
      ps_coeff_mul_X, PowerSeries.coeff_C, if_pos rfl, sub_self, mul_zero,
      mul_assoc PowerSeries.X, mul_assoc PowerSeries.X, ps_coeff_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_mul, map_sub, J_dp_const, liftC, ps_constantCoeff_map,
      hev0, map_zero, sub_self, mul_zero]
  · have h_px : ∀ (p : Polynomial ℚ) (t : ℕ),
        (Polynomial.X * p).coeff t = if t = 0 then 0 else p.coeff (t - 1) := by
      intro p t
      rcases t with _ | t <;> simp [Polynomial.coeff_X_mul]
    have h_lhs : Polynomial.coeff (PowerSeries.coeff (n + 2) ((uS - 1) * (J_dp - xS * uS))) s =
        (if s = 0 then 0 else ((dpPair (n + 2)).1 (s - 1) : ℚ)) - ((dpPair (n + 2)).1 s : ℚ) := by
      rw [uS, show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
        PowerSeries.coeff_C_mul, map_sub, xS, mul_comm PowerSeries.X _,
        ps_coeff_mul_X, PowerSeries.coeff_C, if_neg (by omega), sub_zero,
        sub_mul, one_mul, Polynomial.coeff_sub, uP, h_px,
        poly_coeff_dp_indec, poly_coeff_dp_indec]
    have h_rhs : Polynomial.coeff (PowerSeries.coeff (n + 2) (xS * uS ^ 2 * F_dp * (J_dp - liftC (eval1 J_dp)))) s =
        if s < 2 then 0 else
          ∑ m ∈ Finset.range (n + 2), ∑ t ∈ Finset.range (s - 1),
            ((dpPair m).2 t : ℚ) *
              (((dpPair (n + 1 - m)).1 (s - 2 - t) : ℚ) -
                if s - 2 - t = 0 then ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) else 0) := by
      rw [mul_assoc xS, mul_assoc xS, xS, ps_coeff_X_mul, mul_assoc (uS ^ 2),
        show uS ^ 2 = PowerSeries.C (uP ^ 2) from by rw [uS, map_pow],
        PowerSeries.coeff_C_mul, show uP ^ 2 = Polynomial.X ^ 2 from rfl,
        Polynomial.coeff_X_pow_mul']
      by_cases hs2 : s < 2
      · rw [if_neg (by omega), if_pos hs2]
      · rw [if_pos (by omega), if_neg hs2]
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i F_dp * PowerSeries.coeff j (J_dp - liftC (eval1 J_dp))),
          Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          Polynomial.coeff (PowerSeries.coeff m F_dp) i *
            Polynomial.coeff (PowerSeries.coeff (n + 1 - m) (J_dp - liftC (eval1 J_dp))) j),
          show (s - 2).succ = s - 1 by omega]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [poly_coeff_dp_av, map_sub, Polynomial.coeff_sub, poly_coeff_dp_indec]
        congr 1
        rw [liftC, PowerSeries.coeff_map, Polynomial.coeff_C]
        congr 1
        rw [eval1, PowerSeries.coeff_map, J_dp, PowerSeries.coeff_mk, Polynomial.coe_evalRingHom,
          Polynomial.eval_finsetSum]
        simp [uP]
        rw [show n + 1 - m + 1 = n + 2 - m by omega]
    rw [h_lhs, h_rhs]
    rcases s with _ | _ | s
    · simp [dpPair_indec_succ_succ]
    · simp [dpPair_indec_succ_succ]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show s + 1 + 1 - 1 = s + 1 by omega, show ¬ s + 1 + 1 < 2 by omega]
      have h_prev : ((dpPair (n + 2)).1 (s + 1) : ℚ) =
          if s = 0 then 0 else
            ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range s,
              ((dpPair m).2 t : ℚ) * ∑ u ∈ Finset.Ico (s - t) (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) := by
        rw [dpPair_indec_succ_succ]
        rcases s with _ | s
        · simp
        · simp [show ¬ s + 2 < 2 by omega]
          push_cast
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
          congr 2
          ext u
          simp [Finset.mem_Ico]
          omega
      rw [h_prev, dpPair_indec_succ_succ]
      simp only [show ¬ s + 1 + 1 < 2 by omega, ↓reduceIte,
        show ∀ t, s + 1 + 1 - 2 - t = s - t by intro t; omega,
        show ∀ t, s + 1 + 1 - t - 1 = s + 1 - t by intro t; omega,
        show s + 1 + 1 - 1 = s + 1 by omega]
      have h_drop_top : (∑ m ∈ Finset.range (n + 2), ∑ t ∈ Finset.range (s + 1),
          ((dpPair m).2 t : ℚ) *
            (((dpPair (n + 1 - m)).1 (s - t) : ℚ) -
              if s - t = 0 then ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) else 0)) =
          ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (s + 1),
            ((dpPair m).2 t : ℚ) *
              (((dpPair (n + 1 - m)).1 (s - t) : ℚ) -
                if s - t = 0 then ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) else 0) := by
        rw [Finset.sum_range_succ]
        have h0_dp : ∀ u, (dpPair 0).1 u = 0 := fun u => by unfold dpPair; rfl
        simp [h0_dp]
      rw [h_drop_top]
      have hz0 : ∀ k, (dpPair k).1 0 = 0 := by
        intro k
        rcases k with _ | _ | k
        · unfold dpPair; rfl
        · unfold dpPair; rfl
        · rw [dpPair_indec_succ_succ]; simp
      rcases s with _ | s
      · simp [hz0]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        congr 1
        rw [← Nat.Ico_zero_eq_range (a := n + 2 - m),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2 - m), hz0, Nat.cast_zero, zero_add]
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [Finset.sum_range_succ _ (s + 1), Finset.sum_range_succ _ (s + 1)]
        simp_rw [Finset.sum_range_succ _ s]
        have h_mid : (∑ x ∈ Finset.range s,
            ((dpPair m).2 x : ℚ) * ∑ u ∈ Finset.Ico (s + 1 - x) (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ)) -
            (∑ x ∈ Finset.range s,
            ((dpPair m).2 x : ℚ) * ∑ u ∈ Finset.Ico (s + 2 - x) (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ)) =
            ∑ x ∈ Finset.range s,
              ((dpPair m).2 x : ℚ) *
                (((dpPair (n + 1 - m)).1 (s + 1 - x) : ℚ) - 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [← mul_sub, sub_zero]
          congr 1
          by_cases hbound : s + 1 - x < n + 2 - m
          · rw [Finset.sum_eq_sum_Ico_succ_bot hbound]
            simp [show s + 1 - x + 1 = s + 2 - x by omega]
          · have he1 : Finset.Ico (s + 1 - x) (n + 2 - m) = ∅ := Finset.Ico_eq_empty (by omega)
            have he2 : Finset.Ico (s + 2 - x) (n + 2 - m) = ∅ := Finset.Ico_eq_empty (by omega)
            have hz : (dpPair (n + 1 - m)).1 (s + 1 - x) = 0 :=
              (dpPair_gt_zero (by omega)).1
            rw [he1, he2, hz]; simp
        have h_mid_zero : (∑ x ∈ Finset.range s, ((dpPair m).2 x : ℚ) *
            (((dpPair (n + 1 - m)).1 (s + 1 - x) : ℚ) -
              if s + 1 - x = 0 then ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) else 0)) =
            ∑ x ∈ Finset.range s, ((dpPair m).2 x : ℚ) * (((dpPair (n + 1 - m)).1 (s + 1 - x) : ℚ) - 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [if_neg (by omega)]
        have h_tail_eq :
            ((dpPair m).2 s : ℚ) * ∑ u ∈ Finset.Ico 1 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) -
            (((dpPair m).2 s : ℚ) * ∑ u ∈ Finset.Ico 2 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) +
             ((dpPair m).2 (s + 1) : ℚ) * ∑ u ∈ Finset.Ico 1 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ)) =
            ((dpPair m).2 s : ℚ) * ((dpPair (n + 1 - m)).1 1 : ℚ) +
            ((dpPair m).2 (s + 1) : ℚ) * (((dpPair (n + 1 - m)).1 0 : ℚ) -
              ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ)) := by
          have h01_m : 1 < n + 2 - m →
              ∑ u ∈ Finset.Ico 1 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) =
                ((dpPair (n + 1 - m)).1 1 : ℚ) + ∑ u ∈ Finset.Ico 2 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) := by
            intro h1
            simpa using Finset.sum_eq_sum_Ico_succ_bot h1 (f := fun u => ((dpPair (n + 1 - m)).1 u : ℚ))
          have h_full : ∑ u ∈ Finset.range (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) =
              ((dpPair (n + 1 - m)).1 0 : ℚ) + ∑ u ∈ Finset.Ico 1 (n + 2 - m), ((dpPair (n + 1 - m)).1 u : ℚ) := by
            rw [← Nat.Ico_zero_eq_range (a := n + 2 - m)]
            simpa using Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2 - m)
              (f := fun u => ((dpPair (n + 1 - m)).1 u : ℚ))
          have h1lt : 1 < n + 2 - m := by omega
          rw [h_full, h01_m h1lt]; ring
        simp only [show s + 1 - s = 1 by omega, show s + 2 - (s + 1) = 1 by omega,
          show s + 1 - (s + 1) = 0 by omega, show s + 1 + 1 - s = 2 by omega,
          one_ne_zero, ↓reduceIte]
        rw [h_mid_zero, ← h_mid]
        linear_combination h_tail_eq

private lemma J_dp_quad :
    (uS - 1) * J_dp ^ 2 + (1 + (xS - 1) * uS) * J_dp +
      xS * uS * ((1 - liftC (eval1 J_dp)) * uS - 1) = 0 := by
  have h1 : F_dp * (1 - J_dp) = 1 := by
    calc F_dp * (1 - J_dp) = F_dp - F_dp * J_dp := by ring
      _ = (1 + F_dp * J_dp) - F_dp * J_dp := by rw [← F_dp_eq]
      _ = 1 := by ring
  have hmul := congrArg (· * (1 - J_dp)) J_dp_eq
  have hr : xS * uS ^ 2 * F_dp * (J_dp - liftC (eval1 J_dp)) * (1 - J_dp) =
      xS * uS ^ 2 * (F_dp * (1 - J_dp)) * (J_dp - liftC (eval1 J_dp)) := by ring
  rw [hr, h1, mul_one] at hmul
  linear_combination -hmul

private lemma J_dp_eq_J_sol : J_dp = J_sol := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n J_dp = PowerSeries.coeff n J_sol := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, J_dp_const, J_sol_const]
      · have h_dp := congrArg (PowerSeries.coeff (n + 1)) J_dp_quad
        have h_sol := congrArg (PowerSeries.coeff (n + 1)) J_sol_quad
        have h_ev_n : PowerSeries.coeff n (eval1 J_dp) = PowerSeries.coeff n (eval1 J_sol) := by
          simp only [eval1, PowerSeries.coeff_map, ih n (by omega)]
        have h_c_dp_sq : PowerSeries.coeff (n + 1) ((uS - 1) * J_dp ^ 2) =
            (uP - 1) * ∑ i ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff i J_dp * PowerSeries.coeff (n + 1 - i) J_dp := by
          rw [uS, show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
            PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              PowerSeries.coeff i J_dp * PowerSeries.coeff j J_dp),
            ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
          simp [PowerSeries.coeff_zero_eq_constantCoeff, J_dp_const]
        have h_c_sol_sq : PowerSeries.coeff (n + 1) ((uS - 1) * J_sol ^ 2) =
            (uP - 1) * ∑ i ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff i J_sol * PowerSeries.coeff (n + 1 - i) J_sol := by
          rw [uS, show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
            PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              PowerSeries.coeff i J_sol * PowerSeries.coeff j J_sol),
            ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
          simp [PowerSeries.coeff_zero_eq_constantCoeff, J_sol_const]
        have h_sq_eq : PowerSeries.coeff (n + 1) ((uS - 1) * J_dp ^ 2) =
            PowerSeries.coeff (n + 1) ((uS - 1) * J_sol ^ 2) := by
          rw [h_c_dp_sq, h_c_sol_sq]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [ih i (by omega), ih (n + 1 - i) (by omega)]
        have h_lin_dp : PowerSeries.coeff (n + 1) ((1 + (xS - 1) * uS) * J_dp) =
            (1 - uP) * PowerSeries.coeff (n + 1) J_dp + uP * PowerSeries.coeff n J_dp := by
          have h_exp : (1 + (xS - 1) * uS) * J_dp = (1 - uS) * J_dp + xS * (uS * J_dp) := by ring
          rw [h_exp, map_add, uS,
            show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
            PowerSeries.coeff_C_mul, xS, ps_coeff_X_mul, PowerSeries.coeff_C_mul]
        have h_lin_sol : PowerSeries.coeff (n + 1) ((1 + (xS - 1) * uS) * J_sol) =
            (1 - uP) * PowerSeries.coeff (n + 1) J_sol + uP * PowerSeries.coeff n J_sol := by
          have h_exp : (1 + (xS - 1) * uS) * J_sol = (1 - uS) * J_sol + xS * (uS * J_sol) := by ring
          rw [h_exp, map_add, uS,
            show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from rfl, ← map_sub,
            PowerSeries.coeff_C_mul, xS, ps_coeff_X_mul, PowerSeries.coeff_C_mul]
        have h_tail_eq : PowerSeries.coeff (n + 1) (xS * uS * ((1 - liftC (eval1 J_dp)) * uS - 1)) =
            PowerSeries.coeff (n + 1) (xS * uS * (liftC d_sol * uS - 1)) := by
          rw [mul_assoc xS, mul_assoc xS, xS, ps_coeff_X_mul, ps_coeff_X_mul,
            uS, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
            map_sub, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
            map_sub, PowerSeries.coeff_one, liftC, PowerSeries.coeff_map,
            PowerSeries.coeff_map, h_ev_n]
          have hev_sol : PowerSeries.coeff n (eval1 J_sol) = PowerSeries.coeff n (1 - d_sol) := by
            rw [eval1_J_sol]
          rw [hev_sol, map_sub, PowerSeries.coeff_one]
          simp [map_sub]
        have h_diff : (1 - uP) * (PowerSeries.coeff (n + 1) J_dp - PowerSeries.coeff (n + 1) J_sol) = 0 := by
          have hsub : PowerSeries.coeff (n + 1) ((uS - 1) * J_dp ^ 2 + (1 + (xS - 1) * uS) * J_dp +
              xS * uS * ((1 - liftC (eval1 J_dp)) * uS - 1)) -
              PowerSeries.coeff (n + 1) ((uS - 1) * J_sol ^ 2 + (1 + (xS - 1) * uS) * J_sol +
              xS * uS * (liftC d_sol * uS - 1)) = 0 := by
            rw [h_dp, h_sol, sub_self]
          simp only [map_add] at hsub
          rw [h_sq_eq, h_lin_dp, h_lin_sol, h_tail_eq, ih n (by omega)] at hsub
          linear_combination hsub
        have hne : (1 - uP : Polynomial ℚ) ≠ 0 := by
          intro h
          have := congrArg (Polynomial.eval 0) h
          norm_num [uP] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp h_diff).resolve_left hne)
  ext n s
  rw [hcoeff n]

private lemma eval1_F_dp_ode :
    (1 - 7 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * PowerSeries.derivative ℚ (eval1 F_dp) +
      (15 - 12 * PowerSeries.X) * eval1 F_dp = 16 := by
  set a := eval1 F_dp
  have ha_mul : a * d_sol = 1 := by
    have h1 := congrArg eval1 F_dp_eq
    rw [map_add, map_one, map_mul, J_dp_eq_J_sol, eval1_J_sol] at h1
    change a = 1 + a * (1 - d_sol) at h1
    linear_combination h1
  have ha_quad : (1 + PowerSeries.X) ^ 3 * a ^ 2 -
      (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * a + 16 * PowerSeries.X = 0 := by
    calc (1 + PowerSeries.X) ^ 3 * a ^ 2 - (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * a +
          16 * PowerSeries.X
        = (1 + PowerSeries.X) ^ 3 * a ^ 2 - (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * (a * d_sol) * a +
            16 * PowerSeries.X * (a * d_sol) ^ 2 := by rw [ha_mul]; ring
      _ = (16 * PowerSeries.X * d_sol ^ 2 - (1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * d_sol +
            (1 + PowerSeries.X) ^ 3) * a ^ 2 := by ring
      _ = 0 := by rw [d_sol_quad, zero_mul]
  set P : PowerSeries ℚ := 1 + 20 * PowerSeries.X - 8 * PowerSeries.X ^ 2
  set Q : PowerSeries ℚ := (1 + PowerSeries.X) ^ 3
  set Y : PowerSeries ℚ := 2 * Q * a - P
  have hY_sq : Y ^ 2 = (1 - 8 * PowerSeries.X) ^ 3 := by
    calc Y ^ 2 = 4 * Q * (Q * a ^ 2 - P * a + 16 * PowerSeries.X) + (P ^ 2 - 64 * PowerSeries.X * Q) := by
          dsimp only [Y]; ring
      _ = P ^ 2 - 64 * PowerSeries.X * Q := by rw [ha_quad, mul_zero, zero_add]
      _ = (1 - 8 * PowerSeries.X) ^ 3 := by dsimp only [P, Q]; ring
  have hY_deriv : (1 - 8 * PowerSeries.X) * PowerSeries.derivative ℚ Y = -12 * Y := by
    have hd := congrArg (PowerSeries.derivative ℚ) hY_sq
    have h_lhs : PowerSeries.derivative ℚ (Y ^ 2) = 2 * Y * PowerSeries.derivative ℚ Y := by
      rw [pow_two, ps_deriv_mul]; ring
    have h_rhs : PowerSeries.derivative ℚ ((1 - 8 * PowerSeries.X) ^ 3) =
        -24 * (1 - 8 * PowerSeries.X) ^ 2 := by
      rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, zero_sub,
        (map_ofNat PowerSeries.C 8).symm,
        ps_deriv_mul, PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_X, mul_one,
        map_ofNat PowerSeries.C 8]
      push_cast; ring
    rw [h_lhs, h_rhs] at hd
    have hdY := congrArg (· * Y) hd
    have h_re : 2 * Y * PowerSeries.derivative ℚ Y * Y = 2 * Y ^ 2 * PowerSeries.derivative ℚ Y := by ring
    rw [h_re, hY_sq] at hdY
    have hmul0 : 2 * (1 - 8 * PowerSeries.X) ^ 2 *
        ((1 - 8 * PowerSeries.X) * PowerSeries.derivative ℚ Y + 12 * Y) = 0 := by
      linear_combination hdY
    have hc : PowerSeries.constantCoeff (2 * (1 - 8 * PowerSeries.X) ^ 2 : PowerSeries ℚ) ≠ 0 := by
      simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_X]
      norm_num
    have hadd0 := powerSeries_mul_eq_zero_of_const_ne_zero hc hmul0
    linear_combination hadd0
  have h_dQ : PowerSeries.derivative ℚ Q = 3 * (1 + PowerSeries.X) ^ 2 := by
    dsimp only [Q]
    rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one, zero_add,
      PowerSeries.derivative_X, mul_one]
    push_cast; ring
  have h_dP : PowerSeries.derivative ℚ P = 20 - 16 * PowerSeries.X := by
    dsimp only [P]
    rw [map_sub, map_add, PowerSeries.derivative_one, zero_add,
      (map_ofNat PowerSeries.C 20).symm,
      ps_deriv_mul, PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_X, mul_one,
      map_ofNat PowerSeries.C 20, (map_ofNat PowerSeries.C 8).symm,
      ps_deriv_mul, PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, map_ofNat PowerSeries.C 8]
    push_cast; ring
  have h_dY : PowerSeries.derivative ℚ Y =
      2 * Q * PowerSeries.derivative ℚ a + 6 * (1 + PowerSeries.X) ^ 2 * a - (20 - 16 * PowerSeries.X) := by
    dsimp only [Y]
    rw [map_sub, show (2 : PowerSeries ℚ) * Q * a = PowerSeries.C 2 * (Q * a) from by
        rw [mul_assoc, (map_ofNat PowerSeries.C 2).symm],
      ps_deriv_mul, PowerSeries.derivative_C, mul_zero, add_zero, ps_deriv_mul, h_dQ, h_dP,
      map_ofNat PowerSeries.C 2]
    ring
  rw [h_dY] at hY_deriv
  have h_fac : 2 * (1 + PowerSeries.X) ^ 2 *
      ((1 - 7 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * PowerSeries.derivative ℚ a +
        (15 - 12 * PowerSeries.X) * a - 16) = 0 := by
    dsimp only [Y, P, Q] at hY_deriv
    linear_combination hY_deriv
  have hc2 : PowerSeries.constantCoeff (2 * (1 + PowerSeries.X) ^ 2 : PowerSeries ℚ) ≠ 0 := by
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_X]
    norm_num
  exact sub_eq_zero.mp (powerSeries_mul_eq_zero_of_const_ne_zero hc2 h_fac)

end AlgebraicPart

end A022558H1Proof

theorem OMA.solution : OMA.R_oeis_a022558_R1.H1 := by
  intro k
  set a := A022558H1Proof.eval1 A022558H1Proof.F_dp
  have hode := congrArg (PowerSeries.coeff (k + 3)) A022558H1Proof.eval1_F_dp_ode
  have h_lhs : PowerSeries.coeff (k + 3)
      ((1 - 7 * PowerSeries.X - 8 * PowerSeries.X ^ 2) * PowerSeries.derivative ℚ a +
        (15 - 12 * PowerSeries.X) * a) =
      ((k : ℚ) + 4) * PowerSeries.coeff (k + 4) a -
        (7 * (k : ℚ) + 6) * PowerSeries.coeff (k + 3) a -
        (8 * (k : ℚ) + 28) * PowerSeries.coeff (k + 2) a := by
    rw [map_add, sub_mul, sub_mul, one_mul, map_sub, map_sub, sub_mul, map_sub]
    rw [show (7 : PowerSeries ℚ) * PowerSeries.X * PowerSeries.derivative ℚ a =
      PowerSeries.C 7 * (PowerSeries.X * PowerSeries.derivative ℚ a) from by
        rw [mul_assoc, (map_ofNat PowerSeries.C 7).symm]]
    rw [show (8 : PowerSeries ℚ) * PowerSeries.X ^ 2 * PowerSeries.derivative ℚ a =
      PowerSeries.C 8 * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℚ a)) from by
        rw [pow_two, mul_assoc, mul_assoc, (map_ofNat PowerSeries.C 8).symm]]
    rw [show (15 : PowerSeries ℚ) * a = PowerSeries.C 15 * a from by
      rw [(map_ofNat PowerSeries.C 15).symm]]
    rw [show (12 : PowerSeries ℚ) * PowerSeries.X * a = PowerSeries.C 12 * (PowerSeries.X * a) from by
      rw [mul_assoc, (map_ofNat PowerSeries.C 12).symm]]
    simp only [PowerSeries.coeff_C_mul, A022558H1Proof.ps_coeff_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring
  have h_rhs : PowerSeries.coeff (k + 3) (16 : PowerSeries ℚ) = 0 := by
    rw [show (16 : PowerSeries ℚ) = PowerSeries.C 16 from rfl, PowerSeries.coeff_C, if_neg (by omega)]
  rw [h_lhs, h_rhs] at hode
  have h_eq_q : ((k + 4 : ℕ) : ℚ) * PowerSeries.coeff (k + 4) a =
      ((7 * k + 6 : ℕ) : ℚ) * PowerSeries.coeff (k + 3) a +
      ((8 * k + 28 : ℕ) : ℚ) * PowerSeries.coeff (k + 2) a := by
    push_cast
    linear_combination hode
  rw [A022558H1Proof.eval1_F_dp_coeff, A022558H1Proof.eval1_F_dp_coeff,
    A022558H1Proof.eval1_F_dp_coeff] at h_eq_q
  exact_mod_cast h_eq_q
