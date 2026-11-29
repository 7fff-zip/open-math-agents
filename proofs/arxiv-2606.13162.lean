import OMAStatements.S_arxiv_2606_13162
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The initial-interval permanent inequality

Adapted from the Apache-2.0 licensed Lean formalization in
the-omega-institute/trureturing, commit 687878cf845802aba2692eeb304cb960d1306431,
in D5/S3/Combinatorics/PanSkanderaWangBruhat*.lean and
D5/S3/Combinatorics/Permanental/PanSkanderaWangAllSplits*.lean.
Copyright 2026 The Omega Institute.

This adaptation combines the modules, adjusts the proof for the sandbox toolchain,
and connects it to the given definitions of total nonnegativity and principal permanent.

For a balanced split, Algorithm 7.5 pairs block-preserving permutations with
parity-preserving permutations above them in Bruhat order. Increasing
transpositions decrease each monomial by the two-by-two minor inequality.
Left identity padding and simultaneous row and column reversal give every split.
The mathematical source is Pan, Skandera and Wang, arXiv:2606.13162 and arXiv:2610.04809v2.
-/

namespace Proof_S_arxiv_2606_13162

section


namespace Bruhat

/-! Fixed public statement for Pan-Skandera-Wang Conjecture 7.8 (arXiv:2606.13162v1, Section 7).
    Permutations are lists in one-line notation, positions numbered from 1. -/

/-- `rank x p q = #{j <= p : x_j >= q}` (Bjorner-Brenti, Theorem 2.1.5 notation `x[p,q]`). -/
def rank (x : List ℕ) (p q : ℕ) : ℕ := ((x.take p).filter (fun v => decide (q ≤ v))).length

/-- `x` is a permutation of `[n] = {1, ..., n}` in one-line notation. -/
def IsPerm (n : ℕ) (x : List ℕ) : Prop := x.Perm (List.range' 1 n)

/-- Strong Bruhat order on `S_n`, by the rank (Ehresmann tableau) criterion
    (Bjorner-Brenti, *Combinatorics of Coxeter Groups*, Theorem 2.1.5). -/
def BruhatLE (n : ℕ) (x y : List ℕ) : Prop :=
  IsPerm n x ∧ IsPerm n y ∧ ∀ p q : ℕ, rank x p q ≤ rank y p q

/-- `A_n` (7.3): `w_1 ... w_t` permutes `[t]`, `t = floor(n/2)`. -/
def A (n : ℕ) (w : List ℕ) : Prop :=
  IsPerm n w ∧ (w.take (n / 2)).Perm (List.range' 1 (n / 2))

/-- `w ↦ w^{RU}`: reverse, then complement `v ↦ n + 1 - v`. -/
def RU (n : ℕ) (w : List ℕ) : List ℕ := w.reverse.map (fun v => n + 1 - v)

/-- `[a, b, c, d, ...] ↦ [b, a, d, c, ...]`. -/
def swapPairs : List ℕ → List ℕ
  | a :: b :: t => b :: a :: swapPairs t
  | t => t

/-- `inss_q : S_n → S_{n+1}`,
    `w ↦ w_1 ... w_{q-1} (n+1) w_{q+1} w_q w_{q+3} w_{q+2} ... w_n w_{n-1}`. -/
def inss (q : ℕ) (w : List ℕ) : List ℕ :=
  w.take (q - 1) ++ (w.length + 1) :: swapPairs (w.drop (q - 1))

/-- The base map (7.7). -/
def f4 (w : List ℕ) : List ℕ :=
  if w = [1, 2, 3, 4] then [1, 2, 3, 4]
  else if w = [1, 2, 4, 3] then [1, 4, 3, 2]
  else if w = [2, 1, 3, 4] then [3, 2, 1, 4]
  else if w = [2, 1, 4, 3] then [3, 4, 1, 2]
  else w

/-- Algorithm 7.5. For `w in A_{m+1}`, `w = ins_p(a)` exactly when `p` is the position
    of the maximum `m + 1` in `w` and `a` is `w` with that entry erased.
    Odd `m + 1` (`m = 2k`): `f_{m+1}(w) = inss_{2(p-k)-1}(f_m(a))`.
    Even `m + 1` (`m = 2k+1`): `f_{m+1}(u) = inss_{2(q-k-1)}(f_tilde_m(w_tilde))`,
    `f_tilde_m(w_tilde) = (f_m(w_tilde^{RU}))^{RU}` (7.6). -/
def f : ℕ → List ℕ → List ℕ
  | 0 => id
  | m + 1 => fun w =>
      if m + 1 ≤ 4 then f4 w
      else
        let p := w.idxOf (m + 1) + 1
        let a := w.eraseIdx (p - 1)
        if m % 2 = 0 then inss (2 * (p - m / 2) - 1) (f m a)
        else inss (2 * (p - m / 2 - 1)) (RU m (f m (RU m a)))

/-- Conjecture 7.8: for all `n` (Algorithm 7.5 defines `f_n` for `n >= 4`) and all
    `w in A_n`, `w <= f_n(w)` in the Bruhat order. -/
def claim : Prop := ∀ n : ℕ, 4 ≤ n → ∀ w : List ℕ, A n w → BruhatLE n w (f n w)

end Bruhat

end

section


namespace Bruhat

/-- Zero-based positions in the selection set `S_n(p,d)` from the rank proof. -/
def selectionPositions (p d : ℕ) : List ℕ :=
  List.range (p - d) ++ (List.range d).map (fun k => p - d + 2 * k + 1)

/-- Entries of a word selected by `S_n(p,d)`. Out-of-range positions use zero. -/
def selection (x : List ℕ) (p d : ℕ) : List ℕ :=
  (selectionPositions p d).map (fun i => x.getD i 0)
/-- Number of entries of a word that are at least the threshold `q`. -/
def countGE (q : ℕ) (x : List ℕ) : ℕ :=
  x.countP (fun v => decide (q ≤ v))

/-- The strengthened selection invariant (F). -/
def SelectionInvariant (n : ℕ) (x y : List ℕ) : Prop :=
  ∀ p d q : ℕ, p ≤ n → d ≤ p → d ≤ n - p →
    1 ≤ q → q ≤ n + 1 → countGE q (x.take p) ≤ countGE q (selection y p d)
private def reverseSelectionPositions (n p d : ℕ) : List ℕ :=
  (selectionPositions p d).map (fun i => n - 1 - i)
private lemma reverseSelectionPositions_partition {n p d : ℕ}
    (hp : p ≤ n) (hdp : d ≤ p) (hdn : d ≤ n - p) :
    List.Perm
      (reverseSelectionPositions n p d ++ selectionPositions (n - p) d)
      (List.range n) := by
  have hreverseMem : ∀ {j : ℕ}, j < n →
      (n - 1 - j ∈ selectionPositions p d ↔ j ∉ selectionPositions (n - p) d) := by
    intro j hj
    have hmem : ∀ {p d i : ℕ},
        i ∈ selectionPositions p d ↔
          i < p - d ∨ ∃ k < d, i = p - d + 2 * k + 1 := by
      intro p d i
      simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map]
      constructor
      · rintro (h | ⟨k, hk, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, hk, rfl⟩
      · rintro (h | ⟨k, hk, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, hk, rfl⟩
    rw [hmem]
    simp only [hmem, not_or, not_exists, not_and, not_lt]
    constructor
    · intro h
      constructor
      · rcases h with h | ⟨i, hi, heq⟩ <;> omega
      · intro k hk heqk
        rcases h with h | ⟨i, hi, heqi⟩ <;> omega
    · rintro ⟨hleft, hstep⟩
      by_cases hprefix : n - 1 - j < p - d
      · exact Or.inl hprefix
      · right
        have hspan : n - 1 - j < p + d := by omega
        let off := n - 1 - j - (p - d)
        have hoff : n - 1 - j = p - d + off := by simp only [off]; omega
        have hofflt : off < 2 * d := by simp only [off]; omega
        obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' off
        · have hklt : k < d := by omega
          have hbad := hstep (d - k - 1) (by omega)
          exfalso
          apply hbad
          omega
        · refine ⟨k, ?_, ?_⟩ <;> omega
  have hbound : ∀ {p d i : ℕ}, d ≤ p → i ∈ selectionPositions p d → i < p + d := by
    intro p d i hdp hi
    simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map] at hi
    rcases hi with hi | ⟨k, hk, rfl⟩ <;> omega
  have hselNodup : ∀ p d : ℕ, (selectionPositions p d).Nodup := by
    intro p d
    rw [selectionPositions, List.nodup_append]
    refine ⟨List.nodup_range, List.nodup_range.map ?_, ?_⟩
    · intro a b h
      change p - d + 2 * a + 1 = p - d + 2 * b + 1 at h
      omega
    · intro i hi k hk
      simp only [List.mem_range] at hi
      simp only [List.mem_map, List.mem_range] at hk
      rcases hk with ⟨j, hj, rfl⟩
      omega
  have hleft : (reverseSelectionPositions n p d).Nodup := by
    unfold reverseSelectionPositions
    apply (hselNodup p d).map_on
    intro i hi j hj heq
    have hi' := hbound hdp hi
    have hj' := hbound hdp hj
    have hsum : p + d ≤ n := by omega
    omega
  have hright := hselNodup (n - p) d
  have happ :
      (reverseSelectionPositions n p d ++ selectionPositions (n - p) d).Nodup := by
    rw [List.nodup_append]
    refine ⟨hleft, hright, ?_⟩
    intro j hjleft k hk heq
    subst k
    simp only [reverseSelectionPositions, List.mem_map] at hjleft
    rcases hjleft with ⟨i, hi, rfl⟩
    have hi' := hbound hdp hi
    have hsum : p + d ≤ n := by omega
    have hjlt : n - 1 - i < n := by omega
    have hback : n - 1 - (n - 1 - i) = i := by omega
    have hirev : n - 1 - (n - 1 - i) ∈ selectionPositions p d := by
      simpa only [hback] using hi
    exact (hreverseMem hjlt).mp hirev hk
  apply (List.perm_ext_iff_of_nodup happ List.nodup_range).mpr
  intro j
  simp only [List.mem_append, List.mem_range]
  constructor
  · rintro (hj | hj)
    · simp only [reverseSelectionPositions, List.mem_map] at hj
      rcases hj with ⟨i, hi, rfl⟩
      have hi' := hbound hdp hi
      omega
    · have hj' := hbound hdn hj
      omega
  · intro hj
    by_cases hsel : j ∈ selectionPositions (n - p) d
    · exact Or.inr hsel
    · left
      simp only [reverseSelectionPositions, List.mem_map]
      refine ⟨n - 1 - j, (hreverseMem hj).mpr hsel, ?_⟩
      omega
/-- Reverse-complementation preserves permutations of `[n]`. -/
theorem ru_isPerm {n : ℕ} {x : List ℕ} (hx : IsPerm n x) : IsPerm n (RU n x) := by
  unfold IsPerm at hx ⊢
  unfold RU
  have hrev : x.reverse.Perm (List.range' 1 n).reverse :=
    x.reverse_perm.trans (hx.trans (List.reverse_perm _).symm)
  have h := hrev.map (fun v => n + 1 - v)
  have hr : RU n (List.range' 1 n) = List.range' 1 n := by
    apply List.ext_getElem
    · simp [RU]
    · intro i hi h'i
      simp only [RU, List.length_map, List.length_reverse, List.length_range'] at hi
      simp only [RU, List.getElem_map, List.getElem_reverse]
      rw [List.getElem_range'_1, List.getElem_range'_1]
      simp only [List.length_range']
      omega
  unfold RU at hr
  rw [hr] at h
  exact h
private def valuesAt (x : List ℕ) (is : List ℕ) : List ℕ :=
  is.map (fun i => x.getD i 0)
private def reverseSelectionValues (n : ℕ) (x : List ℕ) (p d : ℕ) : List ℕ :=
  valuesAt x (reverseSelectionPositions n p d)
private lemma countGE_complement_add {n q : ℕ} {z : List ℕ}
    (_hq1 : 1 ≤ q) (hqn : q ≤ n + 1) (hz : ∀ v ∈ z, 1 ≤ v ∧ v ≤ n) :
    countGE q (z.map (fun v => n + 1 - v)) + countGE (n + 2 - q) z = z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
      have ha := hz a (by simp)
      have hz' : ∀ v ∈ z, 1 ≤ v ∧ v ≤ n := by
        intro v hv
        exact hz v (by simp [hv])
      have := ih hz'
      simp only [List.map_cons, countGE, List.countP_cons, List.length_cons] at ⊢
      by_cases h : n + 2 - q ≤ a
      · have hn : ¬q ≤ n + 1 - a := by omega
        have h1 : decide (q ≤ n + 1 - a) = false := by simp [hn]
        have h2 : decide (n + 2 - q ≤ a) = true := by simp [h]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [countGE] at this
        omega
      · have hy : q ≤ n + 1 - a := by omega
        have h1 : decide (q ≤ n + 1 - a) = true := by simp [hy]
        have h2 : decide (n + 2 - q ≤ a) = false := by simp [h]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [countGE] at this
        omega
/-- Reverse-complementation preserves the full selection invariant (Lemma 2). -/
theorem selectionInvariant_ru {n : ℕ} {x y : List ℕ}
    (hx : IsPerm n x) (hy : IsPerm n y) (hF : SelectionInvariant n x y) :
    SelectionInvariant n (RU n x) (RU n y) := by
  have hbound : ∀ {p d i : ℕ}, d ≤ p → i ∈ selectionPositions p d → i < p + d := by
    intro p d i hdp hi
    simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map] at hi
    rcases hi with hi | ⟨k, hk, rfl⟩ <;> omega
  have hmapRange : ∀ (z : List ℕ) (k : ℕ), k ≤ z.length →
      (List.range k).map (fun i => z.getD i 0) = z.take k := by
    intro z k hk
    apply List.ext_getElem
    · simp [hk]
    · intro i hi h'i
      simp only [List.length_map, List.length_range] at hi
      have hiz : i < z.length := lt_of_lt_of_le hi hk
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem z 0 hiz]
      exact z.getElem_take' hiz hi
  have hselectionZero : ∀ (z : List ℕ) (k : ℕ), k ≤ z.length →
      selection z k 0 = z.take k := by
    intro z k hk
    unfold selection selectionPositions
    simp only [Nat.sub_zero, List.range_zero, List.map_nil, List.append_nil]
    exact hmapRange z k hk
  have hreversePerm : ∀ {p d : ℕ} {z : List ℕ}, z.length = n → p ≤ n → d ≤ p →
      d ≤ n - p →
      List.Perm (reverseSelectionValues n z p d ++ selection z (n - p) d) z := by
    intro p d z hzlen hp hdp hdn
    have hpos := reverseSelectionPositions_partition hp hdp hdn
    have hmap := hpos.map (fun i => z.getD i 0)
    rw [List.map_append] at hmap
    rw [hmapRange z n (by omega)] at hmap
    have htake : z.take n = z := by rw [← hzlen, List.take_length]
    rw [htake] at hmap
    exact hmap
  have hvaluesBounds : ∀ {p d : ℕ} {z : List ℕ}, IsPerm n z → p ≤ n → d ≤ p →
      ∀ v ∈ reverseSelectionValues n z p d, 1 ≤ v ∧ v ≤ n := by
    intro p d z hz hp hdp v hv
    have hzlen : z.length = n := by simpa [IsPerm] using hz.length_eq
    have hvz : v ∈ z := by
      simp only [reverseSelectionValues, valuesAt, List.mem_map] at hv
      rcases hv with ⟨i, hi, rfl⟩
      simp only [reverseSelectionPositions, List.mem_map] at hi
      rcases hi with ⟨j, hj, rfl⟩
      have hj' := hbound hdp hj
      rw [List.getD_eq_getElem z 0 (by omega)]
      exact List.getElem_mem _
    have hv' : v ∈ List.range' 1 n := hz.subset hvz
    simp only [List.mem_range'] at hv'
    rcases hv' with ⟨i, hi, rfl⟩
    omega
  have hselectionRU : ∀ {p d : ℕ} {z : List ℕ}, z.length = n → p ≤ n → d ≤ p →
      d ≤ n - p →
      selection (RU n z) p d =
        (reverseSelectionValues n z p d).map (fun v => n + 1 - v) := by
    intro p d z hzlen hp hdp hdn
    unfold selection reverseSelectionValues valuesAt reverseSelectionPositions RU
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := hbound hdp hi
    have hsum : p + d ≤ n := by omega
    simp only [Function.comp_apply]
    have hiru : i < (z.reverse.map (fun v => n + 1 - v)).length := by simp [hzlen]; omega
    rw [List.getD_eq_getElem _ 0 hiru, List.getElem_map, List.getElem_reverse]
    have hiz : n - 1 - i < z.length := by omega
    rw [List.getD_eq_getElem z 0 hiz]
    have hind : z.length - 1 - i = n - 1 - i := by omega
    simp only [hind]
  intro p d q hp hdp hdn hq1 hqn
  let Q := n + 2 - q
  have hQ1 : 1 ≤ Q := by simp only [Q]; omega
  have hQn : Q ≤ n + 1 := by simp only [Q]; omega
  have hnp : n - p ≤ n := Nat.sub_le _ _
  have hrest : n - (n - p) = p := by omega
  have hold := hF (n - p) d Q hnp hdn (by simpa only [hrest] using hdp) hQ1 hQn
  have hxlen : x.length = n := by simpa [IsPerm] using hx.length_eq
  have hylen : y.length = n := by simpa [IsPerm] using hy.length_eq
  have hruXlen : (RU n x).length = n := by simp [RU, hxlen]
  rw [← hselectionZero (RU n x) p (by omega)]
  rw [hselectionRU hxlen hp (Nat.zero_le _) (Nat.zero_le _)]
  rw [hselectionRU hylen hp hdp hdn]
  have hcompX := countGE_complement_add hq1 hqn
    (hvaluesBounds hx hp (Nat.zero_le _))
  have hcompY := countGE_complement_add hq1 hqn
    (hvaluesBounds hy hp hdp)
  have hrevLen : ∀ {p d : ℕ} {z : List ℕ}, d ≤ p →
      (reverseSelectionValues n z p d).length = p := by
    intro p d z hdp
    simp [reverseSelectionValues, valuesAt, reverseSelectionPositions, selectionPositions]
    omega
  rw [hrevLen (Nat.zero_le p)] at hcompX
  rw [hrevLen hdp] at hcompY
  have hpartX : countGE Q (reverseSelectionValues n x p 0 ++ selection x (n - p) 0) =
      countGE Q x := (hreversePerm hxlen hp (Nat.zero_le _) (Nat.zero_le _)).countP_eq _
  have hpartY : countGE Q (reverseSelectionValues n y p d ++ selection y (n - p) d) =
      countGE Q y := (hreversePerm hylen hp hdp hdn).countP_eq _
  have happend : ∀ (q : ℕ) (u v : List ℕ),
      countGE q (u ++ v) = countGE q u + countGE q v := by
    intro q u v
    simp [countGE]
  rw [happend] at hpartX hpartY
  rw [hselectionZero x (n - p) (by omega)] at hpartX
  have htotal : countGE Q x = countGE Q y := (hx.trans hy.symm).countP_eq _
  simp only [Q] at hold hpartX hpartY htotal
  omega
private def oldPosition (s j : ℕ) : ℕ :=
  if j < s - 1 then j else if (j - (s - 1)) % 2 = 0 then j + 2 else j
private def selectedOldPositions (m s p d : ℕ) : List ℕ :=
  (List.range m).filter (fun j => decide (oldPosition s j ∈ selectionPositions p d))
private def oldPositionInv (s k : ℕ) : ℕ :=
  if k < s - 1 then k else if (k - s) % 2 = 0 then k else k - 2
private lemma selected_position_decomposition {n m s p d : ℕ}
    (hn : n = m + 1) (hs1 : 1 ≤ s) (hsn : s ≤ n) (hns : (n - s) % 2 = 0)
    (hp : p ≤ n) (hdp : d ≤ p) (hdn : d ≤ n - p) :
    List.Perm (selectionPositions p d)
      ((if s - 1 ∈ selectionPositions p d then [s - 1] else []) ++
        (selectedOldPositions m s p d).map (oldPosition s)) := by
  have hinjective : ∀ {i j : ℕ}, oldPosition s i = oldPosition s j → i = j := by
    intro i j hij
    unfold oldPosition at hij
    split_ifs at hij with hi hip hj hjp <;> omega
  have hneMax : ∀ {j : ℕ}, oldPosition s j ≠ s - 1 := by
    intro j
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hinv : ∀ {k : ℕ}, k < n → k ≠ s - 1 →
      oldPositionInv s k < m ∧ oldPosition s (oldPositionInv s k) = k := by
    intro k hk hne
    unfold oldPositionInv oldPosition
    split_ifs with hkpre hkpar hjpre hjpar <;> omega
  have hselMem : ∀ {j : ℕ}, j ∈ selectedOldPositions m s p d ↔
      j < m ∧ oldPosition s j ∈ selectionPositions p d := by
    intro j
    simp [selectedOldPositions]
  have hselNodup : ∀ p d : ℕ, (selectionPositions p d).Nodup := by
    intro p d
    rw [selectionPositions, List.nodup_append]
    refine ⟨List.nodup_range, List.nodup_range.map ?_, ?_⟩
    · intro a b h
      change p - d + 2 * a + 1 = p - d + 2 * b + 1 at h
      omega
    · intro i hi k hk
      simp only [List.mem_range] at hi
      simp only [List.mem_map, List.mem_range] at hk
      rcases hk with ⟨j, hj, rfl⟩
      omega
  have himage : ((selectedOldPositions m s p d).map (oldPosition s)).Nodup := by
    exact (List.Nodup.filter _ List.nodup_range).map (by
      intro i j h
      exact hinjective h)
  have hright :
      (((if s - 1 ∈ selectionPositions p d then [s - 1] else []) ++
        (selectedOldPositions m s p d).map (oldPosition s))).Nodup := by
    split_ifs with hmax
    · rw [List.nodup_append]
      refine ⟨by simp, himage, ?_⟩
      intro i hi j hj heq
      simp only [List.mem_singleton] at hi
      subst i
      subst j
      simp only [List.mem_map] at hj
      rcases hj with ⟨k, hk, hkeq⟩
      exact hneMax hkeq
    · simpa using himage
  apply (List.perm_ext_iff_of_nodup (hselNodup p d) hright).mpr
  intro k
  simp only [List.mem_append, List.mem_map]
  constructor
  · intro hk
    by_cases heq : k = s - 1
    · left
      split_ifs with hmax
      · simp [heq]
      · exact False.elim (hmax (heq ▸ hk))
    · right
      have hkb : k < p + d := by
        simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map] at hk
        rcases hk with hk | ⟨i, hi, rfl⟩ <;> omega
      have hsum : p + d ≤ n := by omega
      obtain ⟨hj, hpos⟩ := hinv (by omega) heq
      refine ⟨oldPositionInv s k, ?_, hpos⟩
      rw [hselMem]
      refine ⟨hj, ?_⟩
      rw [hpos]
      exact hk
  · rintro (hk | ⟨j, hj, rfl⟩)
    · split_ifs at hk with hmax
      · simp only [List.mem_singleton] at hk
        subst k
        exact hmax
      · simp at hk
    · rw [hselMem] at hj
      exact hj.2
lemma swapPairs_length : ∀ x : List ℕ, (swapPairs x).length = x.length
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by simp [swapPairs, swapPairs_length t]
private lemma swapPairs_perm : ∀ x : List ℕ, (swapPairs x).Perm x
  | [] => .refl []
  | [a] => .refl [a]
  | a :: b :: t => by
      simpa [swapPairs] using
        (List.Perm.swap a b (swapPairs t)).trans ((swapPairs_perm t).cons b |>.cons a)
private def pairPosition (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1
private lemma swapPairs_getD : ∀ (x : List ℕ) (k : ℕ),
    x.length % 2 = 0 → k < x.length →
      (swapPairs x).getD (pairPosition k) 0 = x.getD k 0
  | [], k => by simp
  | [a], k => by simp
  | a :: b :: t, k => by
      intro heven hk
      cases k with
      | zero => simp [swapPairs, pairPosition]
      | succ k =>
          cases k with
          | zero => simp [swapPairs, pairPosition]
          | succ k =>
              have ht : t.length % 2 = 0 := by
                change (t.length + 2) % 2 = 0 at heven
                omega
              have hk' : k < t.length := by simp at hk; omega
              have ih := swapPairs_getD t k ht hk'
              have hpair : pairPosition (k + 2) = pairPosition k + 2 := by
                unfold pairPosition
                split_ifs <;> omega
              simpa [swapPairs, hpair] using ih
/-- Ordinary insertion of a new maximum at the one-based position `r`. -/
def insertMax (n r : ℕ) (a : List ℕ) : List ℕ :=
  a.take (r - 1) ++ n :: a.drop (r - 1)
private lemma countGE_take_le_succ (q p : ℕ) (x : List ℕ) :
    countGE q (x.take p) ≤ countGE q (x.take (p - 1)) + 1 := by
  induction p generalizing x with
  | zero => simp [countGE]
  | succ p ih =>
      cases x with
      | nil => simp [countGE]
      | cons a x =>
          cases p with
          | zero =>
              by_cases h : q ≤ a <;> simp [countGE, h]
          | succ p =>
              have htail : countGE q (x.take (p + 1)) ≤ countGE q (x.take p) + 1 := by
                simpa using ih x
              simpa [countGE, List.countP_cons, Nat.add_comm, Nat.add_left_comm,
                Nat.add_assoc] using
                Nat.add_le_add_left htail (if decide (q ≤ a) then 1 else 0)

/-- Matched ordinary and suffix-swapping insertion preserves the full selection invariant
    (Lemma 4). -/
theorem selectionInvariant_insert {n m r s : ℕ} {a b : List ℕ}
    (hn : n = m + 1) (ha : IsPerm m a) (hb : IsPerm m b)
    (hF : SelectionInvariant m a b) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hs : s = 2 * r - n) (hs1 : 1 ≤ s) :
    SelectionInvariant n (insertMax n r a) (inss s b) := by
  have halen : a.length = m := by simpa [IsPerm] using ha.length_eq
  have hblen : b.length = m := by simpa [IsPerm] using hb.length_eq
  have hsn : s ≤ n := by omega
  have hsr : s ≤ r := by omega
  have hns : (n - s) % 2 = 0 := by
    have heq : n - s = 2 * (n - r) := by omega
    rw [heq]
    omega
  have hbound : ∀ {p d i : ℕ}, d ≤ p → i ∈ selectionPositions p d → i < p + d := by
    intro p d i hdp hi
    simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map] at hi
    rcases hi with hi | ⟨k, hk, rfl⟩ <;> omega
  have hselNodup : ∀ p d : ℕ, (selectionPositions p d).Nodup := by
    intro p d
    rw [selectionPositions, List.nodup_append]
    refine ⟨List.nodup_range, List.nodup_range.map ?_, ?_⟩
    · intro u v huv
      change p - d + 2 * u + 1 = p - d + 2 * v + 1 at huv
      omega
    · intro i hi k hk
      simp only [List.mem_range] at hi
      simp only [List.mem_map, List.mem_range] at hk
      rcases hk with ⟨j, hj, rfl⟩
      omega
  have hinterval : ∀ {p d i : ℕ}, d ≤ p →
      (i ∈ selectionPositions p d ↔ i < p - d ∨
        (p - d < i ∧ i < p + d ∧ (i - (p - d)) % 2 = 1)) := by
    intro p d i hdp
    simp only [selectionPositions, List.mem_append, List.mem_range, List.mem_map]
    constructor
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact Or.inl h
      · right
        constructor
        · omega
        constructor <;> omega
    · rintro (h | ⟨hlo, hhi, hodd⟩)
      · exact Or.inl h
      · right
        refine ⟨(i - (p - d)) / 2, ?_, ?_⟩ <;> omega
  have hrowF0 : ∀ {p d : ℕ}, d ≤ p → p + d < s →
      List.Perm (selectedOldPositions m s p d) (selectionPositions p d) := by
    intro p d hdp hzs
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup p d)).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hj⟩
      unfold oldPosition at hj
      split_ifs at hj with hpre heven
      · exact hj
      · have := hbound hdp hj
        omega
      · have := hbound hdp hj
        omega
    · intro hj
      have hjb := hbound hdp hj
      refine ⟨by omega, ?_⟩
      unfold oldPosition
      rw [if_pos (by omega)]
      exact hj
  have hrowF1 : ∀ {p : ℕ}, s ≤ p → (p - s) % 2 = 0 → p ≤ m + 1 →
      List.Perm (selectedOldPositions m s p 0) (selectionPositions (p - 1) 0) := by
    intro p hsp hpar hp
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup (p - 1) 0)).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      selectionPositions, List.mem_append, List.mem_map]
    simp only [Nat.sub_zero, not_lt_zero, false_and, exists_const, or_false]
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hrowF2 : ∀ {p d : ℕ}, s ≤ p - d → (p - d - s) % 2 = 0 → 1 ≤ d →
      p ≤ n → d ≤ p → d ≤ n - p →
      List.Perm (selectedOldPositions m s p d) (selectionPositions (p - 1) (d - 1)) := by
    intro p d hsp hpar hd1 hp hdp hdn
    obtain ⟨t, ht⟩ : ∃ t, p - d - s = 2 * t := ⟨(p - d - s) / 2, by omega⟩
    have hdp' : d - 1 ≤ p - 1 := by omega
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup (p - 1) (d - 1))).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    rw [hinterval hdp, hinterval hdp']
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hrowF3 : ∀ {p d : ℕ}, s ≤ p - d → (p - d - s) % 2 = 1 →
      p ≤ n → d ≤ p → d ≤ n - p →
      List.Perm (selectedOldPositions m s p d) (selectionPositions (p - 1) (d + 1)) := by
    intro p d hsp hpar hp hdp hdn
    obtain ⟨t, ht⟩ : ∃ t, p - d - s = 2 * t + 1 := ⟨(p - d - s) / 2, by omega⟩
    obtain ⟨h, hh⟩ : ∃ h, n - s = 2 * h := ⟨(n - s) / 2, by omega⟩
    have hdp' : d + 1 ≤ p - 1 := by omega
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup (p - 1) (d + 1))).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    rw [hinterval hdp, hinterval hdp']
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hrowF4 : ∀ {p d : ℕ}, p - d < s → s ≤ p + d →
      (s - (p - d)) % 2 = 0 → p ≤ n → d ≤ p → d ≤ n - p →
      List.Perm (selectedOldPositions m s p d) (selectionPositions (p - 1) (d - 1)) := by
    intro p d hu hz hpar hp hdp hdn
    obtain ⟨t, ht⟩ : ∃ t, s - (p - d) = 2 * t :=
      ⟨(s - (p - d)) / 2, by omega⟩
    have hdp' : d - 1 ≤ p - 1 := by omega
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup (p - 1) (d - 1))).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    rw [hinterval hdp, hinterval hdp']
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hrowF5 : ∀ {p d : ℕ}, p - d < s → s ≤ p + d →
      (s - (p - d)) % 2 = 1 → p ≤ n → d ≤ p → d ≤ n - p →
      List.Perm (selectedOldPositions m s p d) (selectionPositions p d) := by
    intro p d hu hz hpar hp hdp hdn
    obtain ⟨t, ht⟩ : ∃ t, s - (p - d) = 2 * t + 1 :=
      ⟨(s - (p - d)) / 2, by omega⟩
    obtain ⟨h, hh⟩ : ∃ h, n - s = 2 * h := ⟨(n - s) / 2, by omega⟩
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (hselNodup p d)).mpr
    intro j
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    rw [hinterval hdp, hinterval hdp]
    unfold oldPosition
    split_ifs with hpre heven <;> omega
  have hinsertPerm : (insertMax n r a).Perm (n :: a) := by
    unfold insertMax
    have hsplit : a.take (r - 1) ++ a.drop (r - 1) = a := List.take_append_drop _ _
    have hmid : (a.take (r - 1) ++ n :: a.drop (r - 1)).Perm
        (n :: (a.take (r - 1) ++ a.drop (r - 1))) := List.perm_middle
    simpa only [hsplit] using hmid
  have hinssPerm : (inss s b).Perm ((b.length + 1) :: b) := by
    unfold inss
    have hswap := swapPairs_perm (b.drop (s - 1))
    have hsplit : b.take (s - 1) ++ b.drop (s - 1) = b := List.take_append_drop _ _
    have happ := (hswap.cons (b.length + 1)).append_left (b.take (s - 1))
    exact happ.trans (by
      simpa only [hsplit] using
        (List.perm_middle (l₁ := b.take (s - 1)) (l₂ := b.drop (s - 1))
          (a := b.length + 1)))
  have hcountZero : ∀ {q : ℕ} {z : List ℕ}, (∀ v ∈ z, v < q) → countGE q z = 0 := by
    intro q z hz
    induction z with
    | nil => rfl
    | cons c z ih =>
        have hc := hz c (by simp)
        have hz' : ∀ v ∈ z, v < q := by intro v hv; exact hz v (by simp [hv])
        have hdec : decide (q ≤ c) = false := by simp [Nat.not_le.mpr hc]
        simp only [countGE, List.countP_cons, hdec, Bool.false_eq_true, ↓reduceIte]
        exact ih hz'
  have hgetOld : ∀ {j : ℕ}, j < m →
      (inss s b).getD (oldPosition s j) 0 = b.getD j 0 := by
    intro j hj
    by_cases hpre : j < s - 1
    · have hslen : s - 1 ≤ b.length := by omega
      have hjtake : j < (b.take (s - 1)).length := by simp; omega
      unfold inss oldPosition
      rw [if_pos hpre]
      rw [List.getD_append _ _ 0 j hjtake]
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getD_eq_getElem b 0 (by omega)]
      exact (b.getElem_take' (by omega) hpre).symm
    · have hslen : s - 1 ≤ b.length := by omega
      have hsuflen : (b.drop (s - 1)).length = n - s := by simp [hblen]; omega
      have hseven : (b.drop (s - 1)).length % 2 = 0 := by rw [hsuflen]; exact hns
      have hjge : s - 1 ≤ j := Nat.le_of_not_gt hpre
      have hkj : j = s - 1 + (j - (s - 1)) := by omega
      have hklt : j - (s - 1) < (b.drop (s - 1)).length := by simp [hblen]; omega
      have hsuf : s ≤ oldPosition s j ∧
          oldPosition s j - s = pairPosition (j - (s - 1)) := by
        unfold oldPosition pairPosition
        split_ifs <;> omega
      unfold inss
      rw [List.getD_append_right _ _ 0 _ (by simp; omega)]
      have htakelen : (b.take (s - 1)).length = s - 1 := by simp [hslen]
      rw [htakelen]
      have hrel : oldPosition s j - (s - 1) = pairPosition (j - (s - 1)) + 1 := by
        omega
      rw [hrel]
      simp only [List.getD_cons_succ]
      rw [swapPairs_getD _ _ hseven hklt]
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getD_eq_getElem b 0 (by omega)]
      simp only [List.getElem_drop]
      congr 1
      omega
  have hselectionPerm : ∀ {p d : ℕ}, p ≤ n → d ≤ p → d ≤ n - p →
      List.Perm (selection (inss s b) p d)
        ((if s - 1 ∈ selectionPositions p d then [n] else []) ++
          valuesAt b (selectedOldPositions m s p d)) := by
    intro p d hp hdp hdn
    have hpos := (selected_position_decomposition hn hs1 hsn hns hp hdp hdn).map
      (fun i => (inss s b).getD i 0)
    unfold selection valuesAt at ⊢
    rw [List.map_append, List.map_map] at hpos
    have holdmap :
        List.map ((fun i => (inss s b).getD i 0) ∘ oldPosition s)
            (selectedOldPositions m s p d) =
          List.map (fun i => b.getD i 0) (selectedOldPositions m s p d) := by
      apply List.map_congr_left
      intro j hj
      simp only [selectedOldPositions, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      exact hgetOld hj.1
    rw [holdmap] at hpos
    split_ifs at hpos ⊢ with hmax
    · have hmaxval : (inss s b).getD (s - 1) 0 = n := by
        unfold inss
        have hslen : s - 1 ≤ b.length := by omega
        rw [List.getD_append_right _ _ 0 _ (by simp [hslen])]
        have htakelen : (b.take (s - 1)).length = s - 1 := by simp [hslen]
        rw [htakelen]
        simp [hblen, hn]
      simp only [List.map_cons, List.map_nil] at hpos ⊢
      rw [hmaxval] at hpos
      exact hpos
    · simpa using hpos
  have hcountMem : ∀ {p d p' d' q : ℕ}, p ≤ n → d ≤ p → d ≤ n - p →
      s - 1 ∈ selectionPositions p d → q ≤ n →
      List.Perm (selectedOldPositions m s p d) (selectionPositions p' d') →
      countGE q (selection (inss s b) p d) = 1 + countGE q (selection b p' d') := by
    intro p d p' d' q hp hdp hdn hmax hq hrow
    have hsel : countGE q (selection (inss s b) p d) =
        countGE q ((if s - 1 ∈ selectionPositions p d then [n] else []) ++
          valuesAt b (selectedOldPositions m s p d)) :=
      (hselectionPerm hp hdp hdn).countP_eq _
    have hold : countGE q (valuesAt b (selectedOldPositions m s p d)) =
        countGE q (selection b p' d') := (hrow.map (fun i => b.getD i 0)).countP_eq _
    rw [if_pos hmax] at hsel
    rw [show countGE q ([n] ++ valuesAt b (selectedOldPositions m s p d)) =
        countGE q [n] + countGE q (valuesAt b (selectedOldPositions m s p d)) by
      simp [countGE, hq, Nat.add_comm]] at hsel
    rw [hold] at hsel
    simpa [countGE, hq, Nat.add_comm] using hsel
  have hcountNotMem : ∀ {p d p' d' q : ℕ}, p ≤ n → d ≤ p → d ≤ n - p →
      s - 1 ∉ selectionPositions p d →
      List.Perm (selectedOldPositions m s p d) (selectionPositions p' d') →
      countGE q (selection (inss s b) p d) = countGE q (selection b p' d') := by
    intro p d p' d' q hp hdp hdn hmax hrow
    have hsel : countGE q (selection (inss s b) p d) =
        countGE q ((if s - 1 ∈ selectionPositions p d then [n] else []) ++
          valuesAt b (selectedOldPositions m s p d)) :=
      (hselectionPerm hp hdp hdn).countP_eq _
    have hold : countGE q (valuesAt b (selectedOldPositions m s p d)) =
        countGE q (selection b p' d') := (hrow.map (fun i => b.getD i 0)).countP_eq _
    rw [if_neg hmax] at hsel
    rw [show countGE q ([] ++ valuesAt b (selectedOldPositions m s p d)) =
        countGE q [] + countGE q (valuesAt b (selectedOldPositions m s p d)) by
      simp [countGE]] at hsel
    rw [hold] at hsel
    simpa [countGE] using hsel
  intro p d q hp hdp hdn hq1 hqn
  by_cases hq : q ≤ n
  · have hsourceBefore : p < r →
        countGE q ((insertMax n r a).take p) = countGE q (a.take p) := by
      intro hpr
      have htake : (insertMax n r a).take p = a.take p := by
        unfold insertMax
        rw [List.take_append_of_le_length]
        · rw [List.take_take]
          congr 1
          omega
        · simp
          omega
      rw [htake]
    have hsourceAfter :
        countGE q ((insertMax n r a).take p) ≤ 1 + countGE q (a.take (p - 1)) := by
      by_cases hpr : p < r
      · rw [hsourceBefore hpr]
        have := countGE_take_le_succ q p a
        omega
      · have hperm : ((insertMax n r a).take p).Perm (n :: a.take (p - 1)) := by
          unfold insertMax
          have hpre : (a.take (r - 1)).length = r - 1 := by simp; omega
          rw [List.take_append]
          simp only [hpre]
          have hsub : p - (r - 1) = p - r + 1 := by omega
          rw [hsub]
          simp only [List.take_succ_cons]
          have htakepre : (a.take (r - 1)).take p = a.take (r - 1) :=
            (List.take_eq_self_iff _).mpr (by simp; omega)
          have hmid :
              (a.take (r - 1) ++ n :: (a.drop (r - 1)).take (p - r)).Perm
                (n :: (a.take (r - 1) ++ (a.drop (r - 1)).take (p - r))) :=
            List.perm_middle
          have hjoin : a.take (r - 1) ++ (a.drop (r - 1)).take (p - r) =
              a.take (p - 1) := by
            have hadd : a.take ((r - 1) + (p - r)) =
                a.take (r - 1) ++ (a.drop (r - 1)).take (p - r) := List.take_add
            have hsum : (r - 1) + (p - r) = p - 1 := by omega
            rw [← hsum]
            exact hadd.symm
          rw [htakepre]
          simpa only [hjoin] using hmid
        have hc : countGE q ((insertMax n r a).take p) =
            countGE q (n :: a.take (p - 1)) := hperm.countP_eq _
        rw [hc]
        simp [countGE, hq, Nat.add_comm]
    by_cases hF0 : p + d < s
    · have hrow := hrowF0 hdp hF0
      have hmax : s - 1 ∉ selectionPositions p d := by
        intro hmem
        have := hbound hdp hmem
        omega
      have ht := hcountNotMem (q := q) hp hdp hdn hmax hrow
      have hold := hF p d q (by omega) hdp (by omega) hq1 (by omega)
      rw [hsourceBefore (by omega), ht]
      exact hold
    · have hsz : s ≤ p + d := Nat.le_of_not_gt hF0
      by_cases hsu : s ≤ p - d
      · rcases Nat.mod_two_eq_zero_or_one (p - d - s) with hpar | hpar
        · by_cases hd0 : d = 0
          · subst d
            have hrow := hrowF1 (by simpa using hsu) hpar (by omega)
            have hmax : s - 1 ∈ selectionPositions p 0 := by
              rw [hinterval (Nat.zero_le p)]
              simp
              omega
            have ht := hcountMem hp (Nat.zero_le _) (Nat.zero_le _) hmax hq hrow
            have hold := hF (p - 1) 0 q (by omega) (Nat.zero_le _) (Nat.zero_le _) hq1 (by omega)
            rw [ht]
            simp only [Nat.sub_zero] at hsourceAfter hold ⊢
            omega
          · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            have hrow := hrowF2 hsu hpar hd1 hp hdp hdn
            have hmax : s - 1 ∈ selectionPositions p d := by
              rw [hinterval hdp]
              omega
            have ht := hcountMem hp hdp hdn hmax hq hrow
            have hold := hF (p - 1) (d - 1) q (by omega) (by omega) (by omega) hq1 (by omega)
            rw [ht]
            omega
        · have hrow := hrowF3 hsu hpar hp hdp hdn
          have hmax : s - 1 ∈ selectionPositions p d := by
            rw [hinterval hdp]
            omega
          have ht := hcountMem hp hdp hdn hmax hq hrow
          have hold := hF (p - 1) (d + 1) q (by omega) (by omega) (by omega) hq1 (by omega)
          rw [ht]
          omega
      · have hus : p - d < s := Nat.lt_of_not_ge hsu
        rcases Nat.mod_two_eq_zero_or_one (s - (p - d)) with hpar | hpar
        · have hrow := hrowF4 hus hsz hpar hp hdp hdn
          have hmax : s - 1 ∈ selectionPositions p d := by
            rw [hinterval hdp]
            omega
          have ht := hcountMem hp hdp hdn hmax hq hrow
          have hold := hF (p - 1) (d - 1) q (by omega) (by omega) (by omega) hq1 (by omega)
          rw [ht]
          omega
        · have hrow := hrowF5 hus hsz hpar hp hdp hdn
          have hmax : s - 1 ∉ selectionPositions p d := by
            rw [hinterval hdp]
            omega
          have ht := hcountNotMem (q := q) hp hdp hdn hmax hrow
          have hold := hF p d q (by omega) hdp (by omega) hq1 (by omega)
          rw [hsourceBefore (by omega), ht]
          exact hold
  · have hqeq : q = n + 1 := by omega
    subst q
    apply Nat.le_of_eq
    have hsourceZero : countGE (n + 1) ((insertMax n r a).take p) = 0 := by
      apply hcountZero
      intro v hv
      have hv' : v ∈ insertMax n r a := (List.take_sublist p _).subset hv
      have hpins := hinsertPerm.subset hv'
      simp only [List.mem_cons] at hpins
      rcases hpins with hvn | hva
      · omega
      · have hva' : v ∈ List.range' 1 m := ha.subset hva
        simp only [List.mem_range'] at hva'
        rcases hva' with ⟨i, hi, rfl⟩
        omega
    have htargetZero : countGE (n + 1) (selection (inss s b) p d) = 0 := by
      apply hcountZero
      intro v hv
      simp only [selection, List.mem_map] at hv
      rcases hv with ⟨i, hi, rfl⟩
      have hib := hbound hdp hi
      have hisum : p + d ≤ n := by omega
      have houtlen : (inss s b).length = n := by
        simp [inss, swapPairs_length, hblen, hn]
        omega
      rw [List.getD_eq_getElem _ 0 (by omega)]
      have hvout : (inss s b)[i] ∈ inss s b := List.getElem_mem _
      have hpout := hinssPerm.subset hvout
      simp only [List.mem_cons] at hpout
      rcases hpout with hvmax | hvb
      · omega
      · have hvb' := hb.subset hvb
        simp only [List.mem_range'] at hvb'
        rcases hvb' with ⟨j, hj, hval⟩
        rw [hval]
        omega
    rw [hsourceZero, htargetZero]

end Bruhat

end

section


namespace Bruhat

/-- For odd size, reverse-complementation sends the long-prefix source family to `A`. -/
theorem ru_mem_A_of_longPrefix {m : ℕ} {a : List ℕ}
    (ha : IsPerm m a) (hodd : m % 2 = 1)
    (hpre : (a.take (m / 2 + 1)).Perm (List.range' 1 (m / 2 + 1))) :
    A m (RU m a) := by
  let k := m / 2
  have hm : m = 2 * k + 1 := by simp only [k]; omega
  have halen : a.length = m := by simpa [IsPerm] using ha.length_eq
  have hrangeSplit :
      List.range' 1 m = List.range' 1 (k + 1) ++ List.range' (k + 2) k := by
    rw [hm, show 2 * k + 1 = (k + 1) + k by omega, ← List.range'_append]
    congr 2
    omega
  have hprefix : (a.take (k + 1)).Perm ((List.range' 1 m).take (k + 1)) := by
    rw [hrangeSplit]
    simpa [k] using hpre
  have htail := ha.drop hprefix
  rw [hrangeSplit] at htail
  simp at htail
  have hcomp :
      (List.range' (k + 2) k).reverse.map (fun v => m + 1 - v) = List.range' 1 k := by
    apply List.ext_getElem
    · simp
    · intro i hi h'i
      simp only [List.length_map, List.length_reverse, List.length_range'] at hi
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range'_1,
        List.length_range']
      omega
  have hrev : (a.drop (k + 1)).reverse.Perm (List.range' (k + 2) k).reverse :=
    (a.drop (k + 1)).reverse_perm.trans (htail.trans (List.reverse_perm _).symm)
  have hmapped := hrev.map (fun v => m + 1 - v)
  rw [hcomp] at hmapped
  refine ⟨ru_isPerm ha, ?_⟩
  change ((a.reverse.map (fun v => m + 1 - v)).take k).Perm (List.range' 1 k)
  rw [← List.map_take, List.take_reverse]
  have hdrop : a.length - k = k + 1 := by omega
  rw [hdrop]
  exact hmapped

set_option maxHeartbeats 4000000 in
-- The four explicit base words require bounded normalization of all legal selection shapes.
/-- Pan-Skandera-Wang Conjecture 7.8. -/
theorem result : claim := by
  have hinsert : ∀ (l : List ℕ) (j x : ℕ), j ≤ l.length →
      l.insertIdx j x = l.take j ++ x :: l.drop j := by
    intro l j x hj
    induction l generalizing j with
    | nil => simp at hj; subst j; rfl
    | cons y l ih =>
        cases j with
        | zero => rfl
        | succ j =>
            simp only [List.insertIdx_succ_cons, List.take_succ_cons,
              List.drop_succ_cons, List.cons_append, List.cons.injEq, true_and,
              List.length_cons] at hj ⊢
            exact ih j (by omega)
  let rec swapPerm : ∀ x : List ℕ, (swapPairs x).Perm x
    | [] => .refl []
    | [a] => .refl [a]
    | a :: b :: t => by
        simpa [swapPairs] using
          (List.Perm.swap a b (swapPairs t)).trans (((swapPerm t).cons b).cons a)
  have hinss : ∀ (q : ℕ) (x : List ℕ),
      (inss q x).Perm ((x.length + 1) :: x) := by
    intro q x
    unfold inss
    have hs := swapPerm (x.drop (q - 1))
    have hsplit : x.take (q - 1) ++ x.drop (q - 1) = x := List.take_append_drop _ _
    have happ := (hs.cons (x.length + 1)).append_left (x.take (q - 1))
    exact happ.trans (by
      simpa only [hsplit] using
        (List.perm_middle (l₁ := x.take (q - 1)) (l₂ := x.drop (q - 1))
          (a := x.length + 1)))
  have hcountMono : ∀ (q : ℕ) {x y : List ℕ}, List.Forall₂ (· ≤ ·) x y →
      countGE q x ≤ countGE q y := by
    intro q x y hxy
    induction x generalizing y with
    | nil => cases hxy; rfl
    | cons a x ih =>
        cases y with
        | nil => cases hxy
        | cons b y =>
            cases hxy with
            | cons hab htail =>
                have hrest := ih htail
                unfold countGE at hrest ⊢
                simp only [List.countP_cons]
                by_cases ha : q ≤ a
                · have hb : q ≤ b := le_trans ha hab
                  simp only [decide_eq_true_eq, if_pos ha, if_pos hb]
                  exact Nat.add_le_add_right hrest 1
                · by_cases hb : q ≤ b
                  · simp only [decide_eq_true_eq, if_neg ha, if_pos hb, Nat.add_zero]
                    omega
                  · simpa only [decide_eq_true_eq, if_neg ha, if_neg hb, Nat.add_zero] using hrest
  have hcountSort : ∀ (q : ℕ) (x y : List ℕ),
      List.Forall₂ (· ≤ ·)
        (x.mergeSort (fun a b => decide (a ≤ b)))
        (y.mergeSort (fun a b => decide (a ≤ b))) → countGE q x ≤ countGE q y := by
    intro q x y hxy
    have h := hcountMono q hxy
    unfold countGE at h ⊢
    rw [← (List.mergeSort_perm x (fun a b => decide (a ≤ b))).countP_eq,
      ← (List.mergeSort_perm y (fun a b => decide (a ≤ b))).countP_eq]
    exact h
  have hmain : ∀ n : ℕ, 4 ≤ n → ∀ w : List ℕ, A n w →
      IsPerm n (f n w) ∧ SelectionInvariant n w (f n w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn w hw
      by_cases hn4 : n = 4
      · subst n
        rcases hw with ⟨hperm, htake⟩
        have hprefix : (w.take 2).Perm ((List.range' 1 4).take 2) := by
          simpa using htake
        have hdrop := hperm.drop hprefix
        have htakeCases : w.take 2 = [1, 2] ∨ w.take 2 = [2, 1] := by
          apply List.perm_pair.mp
          rw [show List.range' 1 2 = [1, 2] by decide] at htake
          exact htake
        have hdropCases : w.drop 2 = [3, 4] ∨ w.drop 2 = [4, 3] := by
          apply List.perm_pair.mp
          rw [show (List.range' 1 4).drop 2 = [3, 4] by decide] at hdrop
          exact hdrop
        have hsplit := (List.take_append_drop 2 w).symm
        rcases htakeCases with htakeCases | htakeCases <;>
          rcases hdropCases with hdropCases | hdropCases <;>
          simp only [htakeCases, hdropCases] at hsplit <;> subst w
        all_goals
          refine ⟨?_, ?_⟩
          · unfold IsPerm
            norm_num [f, f4, List.range'_succ] <;>
              apply (List.perm_ext_iff_of_nodup (by decide) (by decide)).mpr <;>
              intro x <;> simp only [List.mem_cons] <;> aesop
          intro p d q hp hdp hdn hq1 hqn
          interval_cases p <;> interval_cases d <;> try omega
          all_goals
            apply hcountSort
            norm_num [f, f4, selection, selectionPositions, List.range_succ,
              List.getD, List.Forall₂, List.mergeSort]
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hm4 : 4 ≤ m := by omega
        have hrec := ih m (by omega)
        let nn := m + 1
        let i := w.idxOf nn
        let r := i + 1
        let a := w.eraseIdx i
        have hnrange : nn ∈ List.range' 1 nn :=
          List.mem_range'.mpr ⟨nn - 1, by omega, by omega⟩
        have hnmem : nn ∈ w := hw.1.symm.subset hnrange
        have hi : i < w.length := List.idxOf_lt_length_iff.mpr hnmem
        have hget : w[i] = nn := List.getElem_idxOf hi
        have hwlen : w.length = nn := by simpa [IsPerm] using hw.1.length_eq
        have halen : a.length + 1 = w.length := List.length_eraseIdx_add_one hi
        have hna : (nn :: a).Perm w := by
          simpa [a, hget] using (List.getElem_cons_eraseIdx_perm hi)
        have hrange : List.range' 1 m ++ [nn] = List.range' 1 nn := by
          simp only [nn]
          rw [List.range'_concat]
          congr 2
          omega
        have hmove : (List.range' 1 nn).Perm (nn :: List.range' 1 m) := by
          rw [← hrange]
          simpa only [List.append_nil] using
            (List.perm_middle (l₁ := List.range' 1 m) (a := nn) (l₂ := []))
        have ha : IsPerm m a := by
          exact (hna.trans (hw.1.trans hmove)).cons_inv
        have hwInsert : insertMax nn r a = w := by
          rw [insertMax]
          simp only [r, Nat.add_sub_cancel]
          rw [← hinsert a i nn (by omega)]
          simpa [a, hget] using (List.insertIdx_eraseIdx_getElem hi)
        have hrLower : nn / 2 + 1 ≤ r := by
          by_contra hbad
          have hnTake : nn ∈ w.take (nn / 2) :=
            (List.mem_take_iff_idxOf_lt hnmem).mpr (by simpa [i, r] using hbad)
          have hnLow : nn ∈ List.range' 1 (nn / 2) := hw.2.subset hnTake
          simp only [List.mem_range'] at hnLow
          rcases hnLow with ⟨j, hj, heq⟩
          omega
        have hpreErase : a.take (nn / 2) = w.take (nn / 2) := by
          exact List.take_eraseIdx_eq_take_of_le w (nn / 2) i (by omega)
        have hpreA : (a.take (nn / 2)).Perm (List.range' 1 (nn / 2)) := by
          rw [hpreErase]
          exact hw.2
        have hrn : r ≤ nn := by simp only [r]; omega
        rcases Nat.mod_two_eq_zero_or_one m with hmEven | hmOdd
        · have hmEq : m = 2 * (m / 2) := by omega
          have hhalf : nn / 2 = m / 2 := by simp only [nn]; omega
          have hAm : A m a := by
            refine ⟨ha, ?_⟩
            simpa only [hhalf] using hpreA
          rcases hrec hm4 a hAm with ⟨hb, hF⟩
          let s := 2 * r - nn
          have hs1 : 1 ≤ s := by simp only [s]; omega
          have hsn : s ≤ nn := by simp only [s]; omega
          have hstep := selectionInvariant_insert (n := nn) (m := m) (r := r) (s := s)
            (a := a) (b := f m a) (by simp [nn]) ha hb hF (by simp [r]) (by omega)
            rfl hs1
          have hbLen : (f m a).length = m := by simpa [IsPerm] using hb.length_eq
          have houtPerm : IsPerm nn (inss s (f m a)) := by
            unfold IsPerm
            have hp := hinss s (f m a)
            rw [hbLen] at hp
            exact hp.trans ((hb.cons nn).trans hmove.symm)
          have hsAlg : 2 * (r - m / 2) - 1 = s := by
            simp only [s]
            omega
          have hf : f nn w = inss s (f m a) := by
            simp only [nn, f]
            rw [if_neg (by omega), if_pos hmEven]
            simp only [i, a, Nat.add_sub_cancel]
            rw [hsAlg]
          rw [hf]
          exact ⟨houtPerm, hwInsert ▸ hstep⟩
        · have hmEq : m = 2 * (m / 2) + 1 := by omega
          have hhalf : nn / 2 = m / 2 + 1 := by simp only [nn]; omega
          have hlong : (a.take (m / 2 + 1)).Perm (List.range' 1 (m / 2 + 1)) := by
            simpa only [hhalf] using hpreA
          have hruA := ru_mem_A_of_longPrefix ha hmOdd hlong
          rcases hrec hm4 (RU m a) hruA with ⟨hcPerm, hFc⟩
          let c := RU m a
          let b := RU m (f m c)
          have hb : IsPerm m b := ru_isPerm hcPerm
          have hF : SelectionInvariant m a b := by
            have hruF := selectionInvariant_ru (ru_isPerm ha) hcPerm hFc
            have hruInv : RU m (RU m a) = a := by
              unfold RU
              rw [← List.map_reverse, List.reverse_reverse, List.map_map]
              calc
                List.map ((fun v => m + 1 - v) ∘ fun v => m + 1 - v) a =
                    List.map id a := by
                  apply List.map_congr_left
                  intro v hv
                  have hv' : v ∈ List.range' 1 m := ha.subset hv
                  simp only [List.mem_range'] at hv'
                  rcases hv' with ⟨j, hj, rfl⟩
                  simp only [Function.comp_apply, id_eq]
                  omega
                _ = a := by simp
            simpa only [c, b, hruInv] using hruF
          let s := 2 * r - nn
          have hs1 : 1 ≤ s := by simp only [s]; omega
          have hsn : s ≤ nn := by simp only [s]; omega
          have hstep := selectionInvariant_insert (n := nn) (m := m) (r := r) (s := s)
            (a := a) (b := b) (by simp [nn]) ha hb hF (by simp [r]) (by omega) rfl hs1
          have hbLen : b.length = m := by simpa [IsPerm] using hb.length_eq
          have houtPerm : IsPerm nn (inss s b) := by
            unfold IsPerm
            have hp := hinss s b
            rw [hbLen] at hp
            exact hp.trans ((hb.cons nn).trans hmove.symm)
          have hsAlg : 2 * (r - m / 2 - 1) = s := by
            simp only [s]
            omega
          have hf : f nn w = inss s b := by
            have hmNotEven : ¬m % 2 = 0 := by omega
            simp only [nn, f]
            rw [if_neg (by omega), if_neg hmNotEven]
            simp only [i, a, Nat.add_sub_cancel, c, b]
            rw [hsAlg]
          rw [hf]
          exact ⟨houtPerm, hwInsert ▸ hstep⟩
  intro n hn w hw
  rcases hmain n hn w hw with ⟨hfperm, hF⟩
  refine ⟨hw.1, hfperm, ?_⟩
  intro p q
  by_cases hp : p ≤ n
  · by_cases hq0 : q = 0
    · subst q
      have hwlen : w.length = n := by simpa [IsPerm] using hw.1.length_eq
      have hflen : (f n w).length = n := by simpa [IsPerm] using hfperm.length_eq
      simp [rank, hwlen, hflen]
    · by_cases hqn : q ≤ n + 1
      · have h := hF p 0 q hp (Nat.zero_le _) (Nat.zero_le _) (by omega) hqn
        have hsel : selection (f n w) p 0 = (f n w).take p := by
          have hfLen : (f n w).length = n := by simpa [IsPerm] using hfperm.length_eq
          unfold selection selectionPositions
          simp only [Nat.sub_zero, List.range_zero, List.map_nil, List.append_nil]
          apply List.ext_getElem
          · simp [hp, show (f n w).length = n by simpa [IsPerm] using hfperm.length_eq]
          · intro j hj h'j
            simp only [List.length_map, List.length_range] at hj
            simp only [List.getElem_map, List.getElem_range]
            have hjlen : j < (f n w).length := by omega
            rw [List.getD_eq_getElem _ 0 hjlen]
            exact (f n w).getElem_take' hjlen hj
        rw [hsel] at h
        simpa [rank, countGE, List.countP_eq_length_filter] using h
      · have hzero : rank w p q = 0 := by
          have hempty : (w.take p).filter (fun v => decide (q ≤ v)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            simp only [decide_eq_true_eq, not_le]
            have hvw : v ∈ w := List.mem_of_mem_take hv
            have hvrange : v ∈ List.range' 1 n := hw.1.subset hvw
            simp only [List.mem_range'] at hvrange
            rcases hvrange with ⟨j, hj, rfl⟩
            omega
          simp [rank, hempty]
        rw [hzero]
        exact Nat.zero_le _
  · have hwlen : w.length = n := by simpa [IsPerm] using hw.1.length_eq
    have hflen : (f n w).length = n := by simpa [IsPerm] using hfperm.length_eq
    have htakeW : w.take p = w := (List.take_eq_self_iff w).mpr (by omega)
    have htakeF : (f n w).take p = f n w :=
      (List.take_eq_self_iff (f n w)).mpr (by omega)
    unfold rank
    rw [htakeW, htakeF]
    exact (hw.1.trans hfperm.symm).filter (fun v => decide (q ≤ v)) |>.length_eq.le

end Bruhat

end

section

open Finset Matrix Equiv

namespace PSW

/-- Every square minor with increasing rows and columns is nonnegative. -/
def TNN {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ k : ℕ, ∀ r c : Fin k ↪o Fin n, 0 ≤ (A.submatrix r c).det

/-- Permanent of the principal submatrix on the specified literal index set. -/
noncomputable def principalPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) : ℝ :=
  (A.submatrix (fun i : s => (i : Fin n)) (fun i : s => (i : Fin n))).permanent

/-- Fin indices are zero-based, so `i+1` is the index printed in the paper. -/
def evenIndices (n : ℕ) : Finset (Fin n) := univ.filter (fun i => (i.val + 1) % 2 = 0)

def prefixIndices (n h : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < h)

noncomputable def monomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Perm (Fin n)) : ℝ :=
  ∏ k, A k (w k)

end PSW

end

section

open Finset Equiv

namespace PSW

/-- Integer-valued form of the Ehresmann prefix rank; values here are zero-based. -/
def rankF {n : ℕ} (w : Perm (Fin n)) (p q : ℕ) : ℤ :=
  ∑ k : Fin n, if k.val < p ∧ q ≤ (w k).val then 1 else 0

def RankLE {n : ℕ} (w u : Perm (Fin n)) : Prop :=
  ∀ p q : ℕ, rankF w p q ≤ rankF u p q

/-- Each generating edge has increasing row positions and increasing values. -/
def UpStep {n : ℕ} (w v : Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, i < j ∧ w i < w j ∧ v = w * swap i j

/-- The common prefix cancels, and no intermediate source value lies in `(w i,u i]`. -/
private theorem rank_gap {n : ℕ} (w u : Perm (Fin n)) (i j : Fin n)
    (_hij : i < j) (hwi : w i < u i)
    (hpre : ∀ k : Fin n, k < i → w k = u k)
    (hmid : ∀ k : Fin n, i < k → k < j → ¬ (w i < w k ∧ w k ≤ u i))
    (hord : RankLE w u) {p q : ℕ}
    (hip : i.val < p) (hpj : p ≤ j.val)
    (haq : (w i).val < q) (hqb : q ≤ (u i).val) :
    rankF w p q + 1 ≤ rankF u p q := by
  classical
  let b := (u i).val
  let delta : Fin n → ℤ := fun k =>
    (if k.val < p ∧ q ≤ (u k).val then 1 else 0) -
    (if k.val < p ∧ q ≤ (w k).val then 1 else 0) -
    ((if k.val < p ∧ b + 1 ≤ (u k).val then 1 else 0) -
     (if k.val < p ∧ b + 1 ≤ (w k).val then 1 else 0))
  have hdelta : ∀ k : Fin n, 0 ≤ delta k := by
    intro k
    by_cases hki : k < i
    · have he := hpre k hki
      simp [delta, he]
    · by_cases hkp : k.val < p
      · have hkge : i ≤ k := le_of_not_gt hki
        have hknmid : ¬ (w i < w k ∧ w k ≤ u i) := by
          by_cases hki' : k = i
          · subst k; simp
          · exact hmid k (lt_of_le_of_ne hkge (Ne.symm hki')) (by omega)
        have houtside : (w k).val < q ∨ b + 1 ≤ (w k).val := by
          dsimp [b]
          have hcase : w k ≤ w i ∨ u i < w k := by omega
          rcases hcase with hcase | hcase
          · left; omega
          · right; omega
        dsimp [delta]
        rcases houtside with houtside | houtside <;> split_ifs <;> omega
      · simp [delta, hkp]
  have hdi : delta i = 1 := by
    dsimp [delta, b]
    split_ifs <;> omega
  have hsum : 1 ≤ ∑ k : Fin n, delta k := by
    have h := single_le_sum (fun k _ => hdelta k) (mem_univ i)
    simpa [hdi] using h
  have hhigh := hord p (b + 1)
  dsimp [delta] at hsum
  simp only [sum_sub_distrib] at hsum
  change 1 ≤ (rankF u p q - rankF w p q) -
    (rankF u p (b + 1) - rankF w p (b + 1)) at hsum
  omega

/-- Swapping the first suitable later value is a legal upward step below the upper permutation. -/
theorem rank_lifting_step {n : ℕ} (w u : Perm (Fin n)) (i j : Fin n)
    (hij : i < j) (hwi : w i < w j) (hwj : w j ≤ u i)
    (hpre : ∀ k : Fin n, k < i → w k = u k)
    (hmid : ∀ k : Fin n, i < k → k < j → ¬ (w i < w k ∧ w k ≤ u i))
    (hord : RankLE w u) : RankLE (w * swap i j) u := by
  have rank_swap {n : ℕ} (w : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j)
      (p q : ℕ) :
      rankF (w * swap i j) p q = rankF w p q +
        (if i.val < p then (1 : ℤ) else 0) *
          ((if q ≤ (w j).val then (1 : ℤ) else 0) - (if q ≤ (w i).val then 1 else 0)) +
        (if j.val < p then (1 : ℤ) else 0) *
          ((if q ≤ (w i).val then (1 : ℤ) else 0) - (if q ≤ (w j).val then 1 else 0)) := by
    classical
    unfold rankF
    have hterm : ∀ k : Fin n,
        (if k.val < p ∧ q ≤ ((w * swap i j) k).val then (1 : ℤ) else 0) =
        (if k.val < p ∧ q ≤ (w k).val then (1 : ℤ) else 0) +
        (if k = i then (if i.val < p then (1 : ℤ) else 0) *
          ((if q ≤ (w j).val then 1 else 0) - (if q ≤ (w i).val then 1 else 0)) else 0) +
        (if k = j then (if j.val < p then (1 : ℤ) else 0) *
          ((if q ≤ (w i).val then 1 else 0) - (if q ≤ (w j).val then 1 else 0)) else 0) := by
      intro k
      by_cases hki : k = i
      · subst k; simp only [Perm.mul_apply, swap_apply_left, if_neg hij]
        split_ifs <;> omega
      · by_cases hkj : k = j
        · subst k; simp only [Perm.mul_apply, swap_apply_right, if_neg hki]
          split_ifs <;> omega
        · simp [Perm.mul_apply, swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    simp_rw [hterm, sum_add_distrib]
    simp
  intro p q
  rw [rank_swap w (ne_of_lt hij)]
  have hwiu : w i < u i := lt_of_lt_of_le hwi hwj
  have hbase := hord p q
  by_cases hip : i.val < p
  · by_cases hjp : j.val < p
    · simp only [if_pos hip, if_pos hjp, one_mul]; omega
    · simp only [if_pos hip, if_neg hjp, one_mul, zero_mul, add_zero]
      by_cases hqi : q ≤ (w i).val
      · have hqj : q ≤ (w j).val := by omega
        simp [hqi, hqj]; exact hbase
      · by_cases hqj : q ≤ (w j).val
        · simp only [if_pos hqj, if_neg hqi, sub_zero]
          exact rank_gap w u i j hij hwiu hpre hmid hord hip (by omega) (by omega) (by omega)
        · simpa [hqi, hqj] using hbase
  · have hjp : ¬ j.val < p := by omega
    simpa [hip, hjp] using hbase

private theorem first_difference_lt {n : ℕ} (w u : Perm (Fin n)) (i : Fin n)
    (hpre : ∀ k : Fin n, k < i → w k = u k) (hne : w i ≠ u i)
    (hord : RankLE w u) : w i < u i := by
  classical
  by_contra hbad
  have hlt : u i < w i := lt_of_le_of_ne (le_of_not_gt hbad) (Ne.symm hne)
  let q := (w i).val
  have hterm : ∀ k : Fin n,
      (if k.val < i.val + 1 ∧ q ≤ (w k).val then (1 : ℤ) else 0) =
      (if k.val < i.val + 1 ∧ q ≤ (u k).val then (1 : ℤ) else 0) +
        (if k = i then 1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k; dsimp [q]; split_ifs <;> omega
    · by_cases hkl : k < i
      · simp [hpre k hkl, hki]
      · have hkg : ¬ k.val < i.val + 1 := by
          have hkne : k.val ≠ i.val := by intro h; exact hki (Fin.ext h)
          omega
        simp [hkg, hki]
  have heq : rankF w (i.val + 1) q = rankF u (i.val + 1) q + 1 := by
    unfold rankF
    simp_rw [hterm, sum_add_distrib]
    simp
  have hh := hord (i.val + 1) q
  omega

/-- A strict rank comparison admits an upward transposition still below the upper endpoint. -/
theorem exists_lifting_step {n : ℕ} (w u : Perm (Fin n)) (hord : RankLE w u)
    (hne : w ≠ u) : ∃ v : Perm (Fin n), UpStep w v ∧ RankLE v u := by
  classical
  let bad : Finset (Fin n) := univ.filter (fun k => w k ≠ u k)
  have hbad : bad.Nonempty := by
    obtain ⟨k, hk⟩ := not_forall.mp (fun h => hne (Equiv.ext h))
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let i := bad.min' hbad
  have hi : i ∈ bad := min'_mem bad hbad
  have hnei : w i ≠ u i := (mem_filter.mp hi).2
  have hpre : ∀ k : Fin n, k < i → w k = u k := by
    intro k hki
    by_contra h
    have hkb : k ∈ bad := mem_filter.mpr ⟨mem_univ _, h⟩
    have him : i ≤ k := min'_le bad k hkb
    exact (not_le_of_gt hki) him
  have hwui : w i < u i := first_difference_lt w u i hpre hnei hord
  let candidates : Finset (Fin n) := univ.filter (fun k => i < k ∧ w i < w k ∧ w k ≤ u i)
  have hcandidates : candidates.Nonempty := by
    let k := w.symm (u i)
    have hwk : w k = u i := w.apply_symm_apply _
    have hik : i < k := by
      by_contra h
      have hki : k ≤ i := le_of_not_gt h
      rcases lt_or_eq_of_le hki with hki | hki
      · have heq := hpre k hki
        have hkui : u k = u i := by rw [← heq, hwk]
        have : k = i := u.injective hkui
        omega
      · exact hnei (by simpa only [hki] using hwk)
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hik, hwk ▸ hwui, hwk ▸ le_rfl⟩⟩
  let j := candidates.min' hcandidates
  have hj : j ∈ candidates := min'_mem candidates hcandidates
  rcases (mem_filter.mp hj).2 with ⟨hij, hwi, hwj⟩
  have hmid : ∀ k : Fin n, i < k → k < j → ¬ (w i < w k ∧ w k ≤ u i) := by
    intro k hik hkj hc
    have hkc : k ∈ candidates := mem_filter.mpr ⟨mem_univ _, hik, hc⟩
    have hjm : j ≤ k := min'_le candidates k hkc
    exact (not_le_of_gt hkj) hjm
  refine ⟨w * swap i j, ⟨i, j, hij, hwi, rfl⟩, ?_⟩
  exact rank_lifting_step w u i j hij hwi hwj hpre hmid hord

/-- The position-value dot product strictly decreases at each upward transposition. -/
private def score {n : ℕ} (w : Perm (Fin n)) : ℕ := ∑ k : Fin n, k.val * (w k).val

/-- The needed direction of the rank criterion: a finite chain of upward swaps. -/
theorem rank_to_chain {n : ℕ} (w u : Perm (Fin n)) (hord : RankLE w u) :
    Relation.ReflTransGen UpStep w u := by
  have score_step {n : ℕ} (w : Perm (Fin n)) {i j : Fin n}
      (hij : i < j) (hwi : w i < w j) : score (w * swap i j) < score w := by
    classical
    have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
    have hj : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨(ne_of_lt hij).symm, mem_univ _⟩
    unfold score
    rw [← add_sum_erase univ (fun k => k.val * ((w * swap i j) k).val) hi,
      ← add_sum_erase (univ.erase i) (fun k => k.val * ((w * swap i j) k).val) hj,
      ← add_sum_erase univ (fun k => k.val * (w k).val) hi,
      ← add_sum_erase (univ.erase i) (fun k => k.val * (w k).val) hj]
    have hrest : (∑ k ∈ (univ.erase i).erase j, k.val * ((w * swap i j) k).val) =
        ∑ k ∈ (univ.erase i).erase j, k.val * (w k).val := by
      apply sum_congr rfl
      intro k hk
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      have hkj : k ≠ j := (mem_erase.mp hk).1
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne hki hkj]
    rw [hrest]
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]
    have hijv : i.val < j.val := hij
    have hwiv : (w i).val < (w j).val := hwi
    nlinarith
  classical
  induction hs : score w using Nat.strong_induction_on generalizing w with
  | h s ih =>
    by_cases hwu : w = u
    · subst w; exact Relation.ReflTransGen.refl
    · obtain ⟨v, hv, hvu⟩ := exists_lifting_step w u hord hwu
      have hsv : score v < s := by
        rcases hv with ⟨i, j, hij, hwi, rfl⟩
        rw [← hs]
        exact score_step w hij hwi
      have hchain := ih (score v) hsv v hvu rfl
      exact (Relation.ReflTransGen.single hv).trans hchain

end PSW

end

section

open Finset Equiv
namespace PSW

def word {n : ℕ} (w : Perm (Fin n)) : List ℕ := List.ofFn (fun i => (w i).val + 1)

private theorem ofWord_value_bounds {n : ℕ} {x : List ℕ} (hx : Bruhat.IsPerm n x) (i : Fin n) :
    1 ≤ x[i.val]'(by have hh := hx.length_eq; simp at hh; omega) ∧
    x[i.val]'(by have hh := hx.length_eq; simp at hh; omega) ≤ n := by
  have hl : x.length = n := by simpa [Bruhat.IsPerm] using hx.length_eq
  have hm := hx.subset (List.getElem_mem (l := x) (n := i.val) (by omega))
  simp only [List.mem_range'] at hm
  obtain ⟨j, hj, he⟩ := hm
  omega

noncomputable def ofWord {n : ℕ} (x : List ℕ) (hx : Bruhat.IsPerm n x) : Perm (Fin n) := by
  let value : Fin n → Fin n := fun i =>
    ⟨x[i.val]'(by have hh := hx.length_eq; simp at hh; omega) - 1,
      by have hv := ofWord_value_bounds hx i; omega⟩
  refine Equiv.ofBijective value ⟨?_, ?_⟩
  · intro i j hij
    have hvalues : x[i.val]'(by have hh := hx.length_eq; simp at hh; omega) =
        x[j.val]'(by have hh := hx.length_eq; simp at hh; omega) := by
      have he := congrArg Fin.val hij
      have hi := ofWord_value_bounds hx i
      have hj := ofWord_value_bounds hx j
      dsimp [value] at he
      omega
    have hnodup : x.Nodup := hx.nodup_iff.mpr (List.nodup_range' (s := 1) (n := n))
    have hh := hnodup.get_inj_iff.mp hvalues
    exact Fin.ext (congrArg (@Fin.val x.length) hh)
  · intro j
    have hm : j.val + 1 ∈ x := hx.symm.subset (List.mem_range'.mpr ⟨j.val, j.isLt, by omega⟩)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hin : i < n := by have hl := hx.length_eq; simp at hl; omega
    refine ⟨⟨i, hin⟩, ?_⟩
    apply Fin.ext
    dsimp [value]
    rw [he]
    omega

end PSW

end

section

open Finset Equiv
open Bruhat
namespace PSW

/-- One-based parity preservation, as in the paper's literal target family. -/
def B (n : ℕ) (x : List ℕ) : Prop :=
  IsPerm n x ∧ ∀ k : ℕ, (hk : k < x.length) → x[k]'hk % 2 = (k + 1) % 2

private theorem swapPairs_involution : ∀ x : List ℕ, swapPairs (swapPairs x) = x
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by simpa only [swapPairs] using congrArg (fun l => a :: b :: l) (swapPairs_involution t)

private theorem inss_injective (q : ℕ) {x y : List ℕ}
    (hqx : q - 1 ≤ x.length) (hqy : q - 1 ≤ y.length)
    (h : inss q x = inss q y) : x = y := by
  have ht := congrArg (List.take (q - 1)) h
  have hd := congrArg (List.drop (q - 1 + 1)) h
  simp only [inss] at ht hd
  have htx : (x.take (q - 1)).length = q - 1 := by simp; omega
  have hty : (y.take (q - 1)).length = q - 1 := by simp; omega
  have hpref : x.take (q - 1) = y.take (q - 1) := by
    simpa [List.take_append, htx, hty] using ht
  have hdx : (x.take (q - 1)).drop (q - 1 + 1) = [] := by
    apply List.drop_eq_nil_iff.mpr; omega
  have hdy : (y.take (q - 1)).drop (q - 1 + 1) = [] := by
    apply List.drop_eq_nil_iff.mpr; omega
  have hsuff : swapPairs (x.drop (q - 1)) = swapPairs (y.drop (q - 1)) := by
    simpa [List.drop_append, htx, hty, hdx, hdy] using hd
  have he := congrArg swapPairs hsuff
  rw [swapPairs_involution, swapPairs_involution] at he
  calc
    x = x.take (q - 1) ++ x.drop (q - 1) := (List.take_append_drop _ _).symm
    _ = y.take (q - 1) ++ y.drop (q - 1) := by rw [hpref, he]
    _ = y := List.take_append_drop _ _

set_option maxHeartbeats 4000000 in
/-- The algorithm's two reverse-complement branches are injective on the literal source family. -/
theorem f_injective : ∀ n : ℕ, 4 ≤ n → ∀ w z : List ℕ, A n w → A n z →
    f n w = f n z → w = z := by
  have inss_idxOf_max {m : ℕ} (x : List ℕ) (hx : IsPerm m x) (q : ℕ)
      (hq : 1 ≤ q) (hqm : q ≤ m + 1) : (inss q x).idxOf (m + 1) = q - 1 := by
    have hxlen : x.length = m := by simpa [IsPerm] using hx.length_eq
    have hn : m + 1 ∉ x := by
      intro hm
      have hr := hx.subset hm
      simp only [List.mem_range'] at hr
      obtain ⟨i, hi, he⟩ := hr
      omega
    have hnt : m + 1 ∉ x.take (q - 1) := fun h => hn (List.mem_of_mem_take h)
    rw [inss, hxlen]
    rw [List.idxOf_append_of_notMem hnt]
    simp [hxlen]
    omega
  have delete_source {m : ℕ} (w : List ℕ) (hw : A (m + 1) w) :
      let p := w.idxOf (m + 1)
      let a := w.eraseIdx p
      IsPerm m a ∧ (m + 1) / 2 ≤ p ∧ p ≤ m ∧
        (a.take ((m + 1) / 2)).Perm (List.range' 1 ((m + 1) / 2)) := by
    dsimp
    let p := w.idxOf (m + 1)
    have hnmem : m + 1 ∈ w := hw.1.symm.subset (List.mem_range'.mpr ⟨m, by omega, by omega⟩)
    have hp : p < w.length := List.idxOf_lt_length_iff.mpr hnmem
    have hwlen : w.length = m + 1 := by simpa [IsPerm] using hw.1.length_eq
    have hget : w[p] = m + 1 := List.getElem_idxOf hp
    have hrange : (List.range' 1 (m + 1)).Perm ((m + 1) :: List.range' 1 m) := by
      have hh : List.range' 1 m ++ [m + 1] = List.range' 1 (m + 1) := by
        rw [List.range'_concat]
        congr 2
        omega
      rw [← hh]
      simpa only [List.append_nil] using
        (List.perm_middle (l₁ := List.range' 1 m) (a := m + 1) (l₂ := []))
    have ha : IsPerm m (w.eraseIdx p) := by
      have hna := List.getElem_cons_eraseIdx_perm hp
      rw [hget] at hna
      exact (hna.trans (hw.1.trans hrange)).cons_inv
    have hlow : (m + 1) / 2 ≤ p := by
      by_contra hb
      have hin := (List.mem_take_iff_idxOf_lt hnmem).mpr (by simpa [p] using hb)
      have hr := hw.2.subset hin
      simp only [List.mem_range'] at hr
      obtain ⟨j, hj, he⟩ := hr
      omega
    refine ⟨ha, hlow, by omega, ?_⟩
    rw [List.take_eraseIdx_eq_take_of_le w ((m + 1) / 2) p hlow]
    exact hw.2
  have ru_involution {m : ℕ} {a : List ℕ} (ha : IsPerm m a) : RU m (RU m a) = a := by
    unfold RU
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    calc
      List.map ((fun v => m + 1 - v) ∘ fun v => m + 1 - v) a = List.map id a := by
        apply List.map_congr_left
        intro v hv
        have hv' := ha.subset hv
        simp only [List.mem_range'] at hv'
        rcases hv' with ⟨j, hj, rfl⟩
        simp only [Function.comp_apply, id_eq]
        omega
      _ = a := by simp
  have ru_injective {m : ℕ} {a b : List ℕ} (ha : IsPerm m a) (hb : IsPerm m b)
      (h : RU m a = RU m b) : a = b := by
    have he := congrArg (RU m) h
    simpa [ru_involution ha, ru_involution hb] using he
  have a4_cases (w : List ℕ) (hw : A 4 w) :
      w = [1, 2, 3, 4] ∨ w = [1, 2, 4, 3] ∨ w = [2, 1, 3, 4] ∨ w = [2, 1, 4, 3] := by
    rcases hw with ⟨hperm, htake⟩
    have hprefix : (w.take 2).Perm ((List.range' 1 4).take 2) := by simpa [List.range'_succ] using htake
    have hdrop := hperm.drop hprefix
    have htakeCases : w.take 2 = [1, 2] ∨ w.take 2 = [2, 1] := by
      apply List.perm_pair.mp
      simpa [List.range'_succ] using htake
    have hdropCases : w.drop 2 = [3, 4] ∨ w.drop 2 = [4, 3] := by
      apply List.perm_pair.mp
      simpa [List.range'_succ] using hdrop
    have hsplit := (List.take_append_drop 2 w).symm
    rcases htakeCases with htakeCases | htakeCases <;>
      rcases hdropCases with hdropCases | hdropCases <;>
      simp only [htakeCases, hdropCases] at hsplit <;> simp [hsplit]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn w z hw hz heq
    by_cases hn4 : n = 4
    · subst n
      rcases a4_cases w hw with rfl | rfl | rfl | rfl <;>
        rcases a4_cases z hz with rfl | rfl | rfl | rfl <;>
        simp only [f, f4, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, List.cons.injEq,
          Nat.reduceEqDiff, and_false, false_and] at heq ⊢
    · have hn5 : 5 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm4 : 4 ≤ m := by omega
      let p := w.idxOf (m + 1)
      let q := z.idxOf (m + 1)
      let a := w.eraseIdx p
      let b := z.eraseIdx q
      have hda := delete_source w hw
      have hdb := delete_source z hz
      change IsPerm m a ∧ (m + 1) / 2 ≤ p ∧ p ≤ m ∧
        (a.take ((m + 1) / 2)).Perm (List.range' 1 ((m + 1) / 2)) at hda
      change IsPerm m b ∧ (m + 1) / 2 ≤ q ∧ q ≤ m ∧
        (b.take ((m + 1) / 2)).Perm (List.range' 1 ((m + 1) / 2)) at hdb
      let c := if m % 2 = 0 then a else RU m a
      let d := if m % 2 = 0 then b else RU m b
      have hc : A m c := by
        dsimp [c]
        split_ifs with hm
        · refine ⟨hda.1, ?_⟩
          have hh : (m + 1) / 2 = m / 2 := by omega
          simpa only [hh] using hda.2.2.2
        · apply ru_mem_A_of_longPrefix hda.1 (by omega)
          have hh : (m + 1) / 2 = m / 2 + 1 := by omega
          simpa only [hh] using hda.2.2.2
      have hd : A m d := by
        dsimp [d]
        split_ifs with hm
        · refine ⟨hdb.1, ?_⟩
          have hh : (m + 1) / 2 = m / 2 := by omega
          simpa only [hh] using hdb.2.2.2
        · apply ru_mem_A_of_longPrefix hdb.1 (by omega)
          have hh : (m + 1) / 2 = m / 2 + 1 := by omega
          simpa only [hh] using hdb.2.2.2
      let outc := if m % 2 = 0 then f m c else RU m (f m c)
      let outd := if m % 2 = 0 then f m d else RU m (f m d)
      have hoc : IsPerm m outc := by
        dsimp [outc]; split_ifs
        · exact (Bruhat.result m hm4 c hc).2.1
        · exact ru_isPerm (Bruhat.result m hm4 c hc).2.1
      have hod : IsPerm m outd := by
        dsimp [outd]; split_ifs
        · exact (Bruhat.result m hm4 d hd).2.1
        · exact ru_isPerm (Bruhat.result m hm4 d hd).2.1
      let s := 2 * (p + 1) - (m + 1)
      let t := 2 * (q + 1) - (m + 1)
      have hs : 1 ≤ s ∧ s ≤ m + 1 := by dsimp [s]; omega
      have ht : 1 ≤ t ∧ t ≤ m + 1 := by dsimp [t]; omega
      have hfw : f (m + 1) w = inss s outc := by
        simp only [f, if_neg (by omega : ¬ m + 1 ≤ 4)]
        dsimp [p, a, c, outc, s]
        split_ifs with hm <;> congr 1 <;> omega
      have hfz : f (m + 1) z = inss t outd := by
        simp only [f, if_neg (by omega : ¬ m + 1 ≤ 4)]
        dsimp [q, b, d, outd, t]
        split_ifs with hm <;> congr 1 <;> omega
      rw [hfw, hfz] at heq
      have hpositions := congrArg (List.idxOf (m + 1)) heq
      rw [inss_idxOf_max outc hoc s hs.1 hs.2, inss_idxOf_max outd hod t ht.1 ht.2] at hpositions
      have hst : s = t := by omega
      have hpq : p = q := by dsimp [s, t] at hst; omega
      rw [← hst] at heq
      have hout : outc = outd := inss_injective s
        (by have hh := hoc.length_eq; simp at hh; omega)
        (by have hh := hod.length_eq; simp at hh; omega) heq
      have hfd : f m c = f m d := by
        dsimp [outc, outd] at hout
        split_ifs at hout
        · exact hout
        · exact ru_injective (Bruhat.result m hm4 c hc).2.1
            (Bruhat.result m hm4 d hd).2.1 hout
      have hcd := ih m (by omega) hm4 c d hc hd hfd
      have hab : a = b := by
        dsimp [c, d] at hcd
        split_ifs at hcd
        · exact hcd
        · exact ru_injective hda.1 hdb.1 hcd
      have hpw : p < w.length := by have hh := hw.1.length_eq; simp at hh; omega
      have hqz : q < z.length := by have hh := hz.1.length_eq; simp at hh; omega
      have hwp : w[p] = m + 1 := List.getElem_idxOf hpw
      have hzq : z[q] = m + 1 := List.getElem_idxOf hqz
      have hwrec := List.insertIdx_eraseIdx_getElem hpw
      have hzrec := List.insertIdx_eraseIdx_getElem hqz
      rw [hwp] at hwrec
      rw [hzq] at hzrec
      change a.insertIdx p (m + 1) = w at hwrec
      change b.insertIdx q (m + 1) = z at hzrec
      rw [hab, hpq] at hwrec
      exact hwrec.symm.trans hzrec

private def ParityFrom (s : ℕ) (x : List ℕ) : Prop :=
  ∀ k : ℕ, ∀ hk : k < x.length, x[k]'hk % 2 = (s + k) % 2

private theorem swapPairs_parity : ∀ x : List ℕ, ∀ s : ℕ,
    x.length % 2 = 0 → ParityFrom s x → ParityFrom (s + 1) (swapPairs x)
  | [] => by simp [ParityFrom, swapPairs]
  | [a] => by simp
  | a :: b :: t => by
      intro s heven hx
      have htEven : t.length % 2 = 0 := by simp only [List.length_cons] at heven; omega
      have ht : ParityFrom (s + 2) t := by
        intro k hk
        have hh := hx (k + 2) (by simp; omega)
        simp only [List.getElem_cons_succ] at hh
        change t[k] % 2 = (s + 2 + k) % 2
        omega
      have ih := swapPairs_parity t (s + 2) htEven ht
      intro k hk
      cases k with
      | zero =>
        have hh := hx 1 (by simp)
        simpa only [swapPairs, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] using hh
      | succ k =>
        cases k with
        | zero =>
          have hh := hx 0 (by simp)
          simp only [swapPairs, List.getElem_cons_succ, List.getElem_cons_zero]
          simp only [List.getElem_cons_zero, Nat.add_zero] at hh
          omega
        | succ k =>
          have hlen : (swapPairs t).length = t.length := Bruhat.swapPairs_length t
          have hkn : k < (swapPairs t).length := by simp only [swapPairs, List.length_cons] at hk; omega
          have hh := ih k hkn
          simp only [swapPairs, List.getElem_cons_succ]
          omega

private theorem inss_parity {m : ℕ} (x : List ℕ) (hx : B m x) (q : ℕ)
    (hq : 1 ≤ q) (hqm : q ≤ m + 1) (hqpar : q % 2 = (m + 1) % 2) :
    ParityFrom 1 (inss q x) := by
  have hxlen : x.length = m := by simpa [IsPerm] using hx.1.length_eq
  have htake : (x.take (q - 1)).length = q - 1 := by simp [hxlen]; omega
  have hdrop : (x.drop (q - 1)).length = m - (q - 1) := by simp [hxlen]
  have heven : (x.drop (q - 1)).length % 2 = 0 := by rw [hdrop]; omega
  have htail : ParityFrom q (x.drop (q - 1)) := by
    intro k hk
    have hidx : q - 1 + k < x.length := by simp [List.length_drop] at hk; omega
    have hh := hx.2 (q - 1 + k) hidx
    rw [List.getElem_drop]
    omega
  have hswap := swapPairs_parity (x.drop (q - 1)) q heven htail
  intro k hk
  dsimp [inss] at hk ⊢
  by_cases hkt : k < q - 1
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    have hh := hx.2 k (by omega)
    omega
  · rw [List.getElem_append_right (by omega : (x.take (q - 1)).length ≤ k)]
    simp only [htake]
    by_cases hkq : k = q - 1
    · subst k
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hxlen]
      omega
    · have hks : k - (q - 1) = (k - q) + 1 := by omega
      simp only [hks, List.getElem_cons_succ]
      have hh := hswap (k - q) (by
        have hlen := Bruhat.swapPairs_length (x.drop (q - 1))
        simp only [List.length_append, List.length_cons] at hk
        omega)
      omega

set_option maxHeartbeats 4000000 in
/-- Every algorithm output has the paper's literal odd-even parity membership. -/
theorem f_image_B : ∀ n : ℕ, 4 ≤ n → ∀ w : List ℕ, A n w → B n (f n w) := by
  have delete_source {m : ℕ} (w : List ℕ) (hw : A (m + 1) w) :
      let p := w.idxOf (m + 1)
      let a := w.eraseIdx p
      IsPerm m a ∧ (m + 1) / 2 ≤ p ∧ p ≤ m ∧
        (a.take ((m + 1) / 2)).Perm (List.range' 1 ((m + 1) / 2)) := by
    dsimp
    let p := w.idxOf (m + 1)
    have hnmem : m + 1 ∈ w := hw.1.symm.subset (List.mem_range'.mpr ⟨m, by omega, by omega⟩)
    have hp : p < w.length := List.idxOf_lt_length_iff.mpr hnmem
    have hwlen : w.length = m + 1 := by simpa [IsPerm] using hw.1.length_eq
    have hget : w[p] = m + 1 := List.getElem_idxOf hp
    have hrange : (List.range' 1 (m + 1)).Perm ((m + 1) :: List.range' 1 m) := by
      have hh : List.range' 1 m ++ [m + 1] = List.range' 1 (m + 1) := by
        rw [List.range'_concat]
        congr 2
        omega
      rw [← hh]
      simpa only [List.append_nil] using
        (List.perm_middle (l₁ := List.range' 1 m) (a := m + 1) (l₂ := []))
    have ha : IsPerm m (w.eraseIdx p) := by
      have hna := List.getElem_cons_eraseIdx_perm hp
      rw [hget] at hna
      exact (hna.trans (hw.1.trans hrange)).cons_inv
    have hlow : (m + 1) / 2 ≤ p := by
      by_contra hb
      have hin := (List.mem_take_iff_idxOf_lt hnmem).mpr (by simpa [p] using hb)
      have hr := hw.2.subset hin
      simp only [List.mem_range'] at hr
      obtain ⟨j, hj, he⟩ := hr
      omega
    refine ⟨ha, hlow, by omega, ?_⟩
    rw [List.take_eraseIdx_eq_take_of_le w ((m + 1) / 2) p hlow]
    exact hw.2
  have a4_cases (w : List ℕ) (hw : A 4 w) :
      w = [1, 2, 3, 4] ∨ w = [1, 2, 4, 3] ∨ w = [2, 1, 3, 4] ∨ w = [2, 1, 4, 3] := by
    rcases hw with ⟨hperm, htake⟩
    have hprefix : (w.take 2).Perm ((List.range' 1 4).take 2) := by simpa [List.range'_succ] using htake
    have hdrop := hperm.drop hprefix
    have htakeCases : w.take 2 = [1, 2] ∨ w.take 2 = [2, 1] := by
      apply List.perm_pair.mp
      simpa [List.range'_succ] using htake
    have hdropCases : w.drop 2 = [3, 4] ∨ w.drop 2 = [4, 3] := by
      apply List.perm_pair.mp
      simpa [List.range'_succ] using hdrop
    have hsplit := (List.take_append_drop 2 w).symm
    rcases htakeCases with htakeCases | htakeCases <;>
      rcases hdropCases with hdropCases | hdropCases <;>
      simp only [htakeCases, hdropCases] at hsplit <;> simp [hsplit]
  have ru_B {m : ℕ} {x : List ℕ} (hx : B m x) : B m (RU m x) := by
    refine ⟨ru_isPerm hx.1, ?_⟩
    have hxlen : x.length = m := by simpa [IsPerm] using hx.1.length_eq
    intro k hk
    have hkn : k < m := by simpa [RU, hxlen] using hk
    have hj : m - 1 - k < x.length := by omega
    have hpar := hx.2 (m - 1 - k) hj
    have hm := hx.1.subset (List.getElem_mem hj)
    simp only [List.mem_range'] at hm
    obtain ⟨j, hjn, he⟩ := hm
    simp only [RU, List.getElem_map, List.getElem_reverse, hxlen]
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn w hw
    have hfperm := (Bruhat.result n hn w hw).2.1
    by_cases hn4 : n = 4
    · subst n
      refine ⟨hfperm, ?_⟩
      rcases a4_cases w hw with rfl | rfl | rfl | rfl
      all_goals
        norm_num [f, f4]
        intro k hk
        interval_cases k <;> norm_num
    · have hn5 : 5 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm4 : 4 ≤ m := by omega
      let p := w.idxOf (m + 1)
      let a := w.eraseIdx p
      have hda := delete_source w hw
      change IsPerm m a ∧ (m + 1) / 2 ≤ p ∧ p ≤ m ∧
        (a.take ((m + 1) / 2)).Perm (List.range' 1 ((m + 1) / 2)) at hda
      let c := if m % 2 = 0 then a else RU m a
      have hc : A m c := by
        dsimp [c]
        split_ifs with hm
        · refine ⟨hda.1, ?_⟩
          have hh : (m + 1) / 2 = m / 2 := by omega
          simpa only [hh] using hda.2.2.2
        · apply ru_mem_A_of_longPrefix hda.1 (by omega)
          have hh : (m + 1) / 2 = m / 2 + 1 := by omega
          simpa only [hh] using hda.2.2.2
      let outc := if m % 2 = 0 then f m c else RU m (f m c)
      have hoc : B m outc := by
        dsimp [outc]; split_ifs
        · exact ih m (by omega) hm4 c hc
        · exact ru_B (ih m (by omega) hm4 c hc)
      let s := 2 * (p + 1) - (m + 1)
      have hs : 1 ≤ s ∧ s ≤ m + 1 := by dsimp [s]; omega
      have hfw : f (m + 1) w = inss s outc := by
        simp only [f, if_neg (by omega : ¬ m + 1 ≤ 4)]
        dsimp [p, a, c, outc, s]
        split_ifs with hm <;> congr 1 <;> omega
      refine ⟨hfperm, ?_⟩
      have hh := inss_parity outc hoc s hs.1 hs.2 (by dsimp [s]; omega)
      rw [hfw]
      intro k hk
      have hp := hh k hk
      omega

end PSW

end

section

open Finset Equiv
open Bruhat
namespace PSW
open scoped Classical

/-- Permutations preserving one specified block, and hence its complement. -/
def Preserves {α : Type*} [DecidableEq α] (s : Finset α) (w : Perm α) : Prop :=
  ∀ i : α, w i ∈ s ↔ i ∈ s

private noncomputable def joinPerm {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : Perm s) (τ : Perm {i : α // i ∉ s}) : Perm α :=
  Perm.ofSubtype σ * Perm.ofSubtype τ

noncomputable def blockEquiv {α : Type*} [DecidableEq α] (s : Finset α) :
    (Perm s × Perm {i : α // i ∉ s}) ≃ {w : Perm α // Preserves s w} := by
  have join_left (s : Finset α)
      (σ : Perm s) (τ : Perm {i : α // i ∉ s}) (i : s) : joinPerm s σ τ i = σ i := by
    rw [joinPerm, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem τ (fun h => h i.property),
      Perm.ofSubtype_apply_coe]
  have join_right (s : Finset α)
      (σ : Perm s) (τ : Perm {i : α // i ∉ s}) (i : {i : α // i ∉ s}) : joinPerm s σ τ i = τ i := by
    simp [joinPerm, Perm.mul_apply, Perm.ofSubtype_apply_coe,
      Perm.ofSubtype_apply_of_not_mem _ (τ i).property]
  exact {
    toFun v := ⟨joinPerm s v.1 v.2, by
      intro i
      by_cases hi : i ∈ s
      · have h := join_left s v.1 v.2 ⟨i, hi⟩
        simpa only [h, hi, iff_true] using (v.1 ⟨i, hi⟩).property
      · have h := join_right s v.1 v.2 ⟨i, hi⟩
        simpa only [h, hi, iff_false] using (v.2 ⟨i, hi⟩).property⟩
    invFun w := (w.1.subtypePerm w.2, w.1.subtypePerm (fun i => not_congr (w.2 i)))
    left_inv v := by
      apply Prod.ext
      · apply Equiv.ext
        intro i
        apply Subtype.ext
        exact join_left s v.1 v.2 i
      · apply Equiv.ext
        intro i
        apply Subtype.ext
        simp only [Perm.subtypePerm_apply]
        exact join_right s v.1 v.2 i
    right_inv w := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ s
      · have he := join_left s (w.1.subtypePerm w.2)
          (w.1.subtypePerm (fun i => not_congr (w.2 i))) ⟨i, hi⟩
        change joinPerm s (w.1.subtypePerm w.2)
          (w.1.subtypePerm (fun i => not_congr (w.2 i))) i = w.1 i at he
        exact he
      · have he := join_right s (w.1.subtypePerm w.2)
          (w.1.subtypePerm (fun i => not_congr (w.2 i))) ⟨i, hi⟩
        change joinPerm s (w.1.subtypePerm w.2)
          (w.1.subtypePerm (fun i => not_congr (w.2 i))) i = w.1 i at he
        exact he

  }

/-- Expand a product of two complementary principal permanents into block-preserving monomials. -/
theorem permanent_block_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    principalPermanent A s * principalPermanent A (univ \ s) =
    ∑ w : {w : Perm (Fin n) // Preserves s w}, monomial A w.1 := by
  classical
  have join_left {α : Type} [DecidableEq α] (s : Finset α)
      (σ : Perm s) (τ : Perm {i : α // i ∉ s}) (i : s) : joinPerm s σ τ i = σ i := by
    rw [joinPerm, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem τ (fun h => h i.property),
      Perm.ofSubtype_apply_coe]
  have join_right {α : Type} [DecidableEq α] (s : Finset α)
      (σ : Perm s) (τ : Perm {i : α // i ∉ s}) (i : {i : α // i ∉ s}) : joinPerm s σ τ i = τ i := by
    simp [joinPerm, Perm.mul_apply, Perm.ofSubtype_apply_coe,
      Perm.ofSubtype_apply_of_not_mem _ (τ i).property]
  have permanent_row_sum {α : Type} [DecidableEq α] [Fintype α]
      (M : Matrix α α ℝ) : M.permanent = ∑ σ : Perm α, ∏ i : α, M i (σ i) := by
    simpa only [Matrix.permanent, Matrix.transpose_apply] using (Matrix.permanent_transpose M).symm
  let hcompl : ({i : Fin n // i ∈ univ \ s}) ≃ {i : Fin n // i ∉ s} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  have hper : principalPermanent A (univ \ s) =
      (A.submatrix (fun i : {i : Fin n // i ∉ s} => i.val) (fun i : {i : Fin n // i ∉ s} => i.val)).permanent := by
    unfold principalPermanent Matrix.permanent
    apply Fintype.sum_equiv (Equiv.permCongr hcompl)
    intro σ
    apply Fintype.prod_equiv hcompl
    intro i
    simp [hcompl]
  rw [hper]
  unfold principalPermanent
  rw [permanent_row_sum, permanent_row_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [Matrix.submatrix_apply]
  change (∑ σ : Perm s, ∑ τ : Perm {i : Fin n // i ∉ s},
    (∏ i : s, A i (σ i)) * (∏ i : {i : Fin n // i ∉ s}, A i (τ i))) = _
  rw [← Fintype.sum_prod_type (fun v : Perm s × Perm {i : Fin n // i ∉ s} =>
    (∏ i : s, A i (v.1 i)) * (∏ i : {i : Fin n // i ∉ s}, A i (v.2 i)))]
  rw [← (blockEquiv s).sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨σ, τ⟩ _
  change (∏ i : s, A i (σ i)) * (∏ i : {i : Fin n // i ∉ s}, A i (τ i)) =
    ∏ i : Fin n, A i (joinPerm s σ τ i)
  rw [← (Equiv.sumCompl (fun i : Fin n => i ∈ s)).prod_comp]
  simp only [Fintype.prod_sum_type, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [join_left]
  · apply Finset.prod_congr rfl
    intro i _
    rw [join_right]

end PSW

end

section

open Finset Equiv
open Bruhat
namespace PSW
open scoped Classical

private noncomputable def prefixEquiv (n h : ℕ) (hh : h ≤ n) : Fin h ≃ prefixIndices n h :=
  Equiv.ofBijective (fun i : Fin h => ⟨⟨i.val, by omega⟩, by simp [prefixIndices, i.isLt]⟩) (by
    constructor
    · intro i j hij; apply Fin.ext; exact congrArg (fun k => k.val.val) hij
    · intro i
      have hi : i.val.val < h := by simpa [prefixIndices] using i.property
      refine ⟨⟨i.val.val, hi⟩, ?_⟩
      apply Subtype.ext; rfl)

private noncomputable def prefixComplEquiv (n h : ℕ) (hh : h ≤ n) : Fin (n - h) ≃
    {i : Fin n // i ∉ prefixIndices n h} :=
  Equiv.ofBijective (fun i : Fin (n - h) => ⟨⟨h + i.val, by omega⟩, by simp [prefixIndices]⟩) (by
    constructor
    · intro i j hij; apply Fin.ext; have he := congrArg (fun k => k.val.val) hij; dsimp at he; omega
    · intro i
      have hi : h ≤ i.val.val := by simpa [prefixIndices] using i.property
      refine ⟨⟨i.val.val - h, by have hn := i.val.isLt; omega⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext; simp; omega)

private noncomputable def evenEquiv (n : ℕ) : Fin (n / 2) ≃ evenIndices n :=
  Equiv.ofBijective (fun i : Fin (n / 2) => ⟨⟨2 * i.val + 1, by omega⟩, by simp [evenIndices]; omega⟩) (by
    constructor
    · intro i j hij; apply Fin.ext; have he := congrArg (fun k => k.val.val) hij; dsimp at he; omega
    · intro i
      have hi : (i.val.val + 1) % 2 = 0 := by simpa [evenIndices] using i.property
      refine ⟨⟨i.val.val / 2, by have hn := i.val.isLt; omega⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext; simp; omega)

private noncomputable def oddEquiv (n : ℕ) : Fin (n - n / 2) ≃ {i : Fin n // i ∉ evenIndices n} :=
  Equiv.ofBijective (fun i : Fin (n - n / 2) => ⟨⟨2 * i.val, by omega⟩, by simp [evenIndices]⟩) (by
    constructor
    · intro i j hij; apply Fin.ext; have he := congrArg (fun k => k.val.val) hij; dsimp at he; omega
    · intro i
      have hi : (i.val.val + 1) % 2 ≠ 0 := by simpa [evenIndices] using i.property
      refine ⟨⟨i.val.val / 2, by have hn := i.val.isLt; omega⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext; simp; omega)

private theorem word_permutation {n : ℕ} (w : Perm (Fin n)) : Bruhat.IsPerm n (word w) := by
  unfold Bruhat.IsPerm word
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_range' (s := 1) (n := n))).mpr
  · intro x
    simp only [List.mem_ofFn, List.mem_range']
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(w i).val, (w i).isLt, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨w.symm ⟨j, hj⟩, by simp [Nat.add_comm]⟩
  · rw [List.nodup_ofFn]
    intro i j hij
    apply w.injective
    apply Fin.ext
    change (w i).val + 1 = (w j).val + 1 at hij
    omega

private theorem prefix_word {n h : ℕ} (hh : h ≤ n) (w : Perm (Fin n)) :
    ((word w).take h).Perm (List.range' 1 h) ↔ Preserves (prefixIndices n h) w := by
  classical
  have hl : (word w).length = n := by simp [word]
  have hclosed : ((word w).take h).Perm (List.range' 1 h) ↔
      ∀ i : Fin n, i.val < h → (w i).val < h := by
    constructor
    · intro hp i hi
      have him : (w i).val + 1 ∈ (word w).take h := by
        have hig : i.val < ((word w).take h).length := by simp [word]; omega
        have hget := List.getElem_mem (l := (word w).take h) hig
        simpa [word] using hget
      have hr := hp.subset him
      simp only [List.mem_range'] at hr
      obtain ⟨j, hj, he⟩ := hr
      omega
    · intro hc
      have hnd : ((word w).take h).Nodup := (word_permutation w).nodup_iff.mpr
        (List.nodup_range' (s := 1) (n := n)) |>.take
      apply (List.perm_ext_iff_of_nodup hnd (List.nodup_range' (s := 1) (n := h))).mpr
      intro v
      constructor
      · intro hv
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
        have hin : i < n := by simp [word] at hi; omega
        have hih : i < h := by simp [word] at hi; omega
        have hbound := hc ⟨i, hin⟩ hih
        simp only [List.getElem_take, word, List.getElem_ofFn] at he
        apply List.mem_range'.mpr
        exact ⟨(w ⟨i, hin⟩).val, hbound, by omega⟩
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hv
        let t : Fin n := ⟨j, by omega⟩
        have ht : t ∈ prefixIndices n h := by simp [prefixIndices, t, hj]
        have hc' : ∀ i ∈ prefixIndices n h, w i ∈ prefixIndices n h := by
          intro i hi
          simp only [prefixIndices, mem_filter, mem_univ, true_and] at hi ⊢
          exact hc i hi
        have hwt := Equiv.Perm.perm_symm_on_of_perm_on_finset hc' ht
        have hih : (w.symm t).val < h := by simpa [prefixIndices] using hwt
        have him : (w.symm t).val < ((word w).take h).length := by simp [word]; omega
        have hhmem := List.getElem_mem (l := (word w).take h) him
        simpa [word, t, Nat.add_comm] using hhmem
  rw [hclosed]
  constructor
  · intro hc i
    have hc' : ∀ i ∈ prefixIndices n h, w i ∈ prefixIndices n h := by
      intro i hi
      simp only [prefixIndices, mem_filter, mem_univ, true_and] at hi ⊢
      exact hc i hi
    constructor
    · intro hwi
      simpa using Equiv.Perm.perm_symm_on_of_perm_on_finset hc' hwi
    · exact hc' i
  · intro hp i hi
    have h := (hp i).2 (by simp [prefixIndices, hi])
    simpa [prefixIndices] using h

private theorem word_A {n : ℕ} (w : Perm (Fin n)) :
    Bruhat.A n (word w) ↔ Preserves (prefixIndices n (n / 2)) w := by
  unfold Bruhat.A
  rw [and_iff_right (word_permutation w)]
  exact prefix_word (by omega) w

private theorem word_B {n : ℕ} (w : Perm (Fin n)) :
    B n (word w) ↔ Preserves (evenIndices n) w := by
  constructor
  · intro hb i
    have hp := hb.2 i.val (by simp [word])
    simp only [word, List.getElem_ofFn, Fin.eta] at hp
    change ((w i).val + 1) % 2 = (i.val + 1) % 2 at hp
    simp only [evenIndices, mem_filter, mem_univ, true_and]
    omega
  · intro hb
    refine ⟨word_permutation w, ?_⟩
    intro k hk
    have hkn : k < n := by simpa [word] using hk
    have hp := hb ⟨k, hkn⟩
    simp only [evenIndices, mem_filter, mem_univ, true_and] at hp
    simp only [word, List.getElem_ofFn]
    omega

private theorem ofWord_apply {n : ℕ} (x : List ℕ) (hx : Bruhat.IsPerm n x) (i : Fin n) :
    (ofWord x hx i).val + 1 = x[i.val]'(by have hh := hx.length_eq; simp at hh; omega) := by
  change (x[i.val]'_ - 1) + 1 = _
  have h := ofWord_value_bounds hx i
  omega

private theorem word_ofWord {n : ℕ} (x : List ℕ) (hx : Bruhat.IsPerm n x) :
    word (ofWord x hx) = x := by
  have hl : x.length = n := by simpa [Bruhat.IsPerm] using hx.length_eq
  apply List.ext_getElem
  · simp [word, hl]
  · intro i hi h'i
    simp only [word, List.getElem_ofFn]
    have hin : i < n := by simpa [word] using hi
    exact ofWord_apply x hx ⟨i, hin⟩

private theorem word_injective {n : ℕ} : Function.Injective (word : Perm (Fin n) → List ℕ) := by
  intro w u h
  have he := List.ofFn_injective h
  apply Equiv.ext
  intro i
  have hh := congrFun he i
  apply Fin.ext
  omega

private theorem ofWord_word {n : ℕ} (w : Perm (Fin n)) : ofWord (word w) (word_permutation w) = w := by
  apply Equiv.ext
  intro i
  have hh := ofWord_apply (word w) (word_permutation w) i
  simp only [word, List.getElem_ofFn, Fin.eta] at hh
  change (ofWord (word w) (word_permutation w) i).val + 1 = (w i).val + 1 at hh
  apply Fin.ext
  omega

private theorem rank_word {n : ℕ} (w : Perm (Fin n)) (p q : ℕ) :
    (Bruhat.rank (word w) p (q + 1) : ℤ) = rankF w p q := by
  classical
  have hcount : ∀ l : List ℕ,
      (((l.filter (fun v => decide (q + 1 ≤ v))).length : ℕ) : ℤ) =
      (l.map (fun v => if q + 1 ≤ v then (1 : ℤ) else 0)).sum := by
    intro l
    simpa using (List.sum_map_ite (fun v : ℕ => q + 1 ≤ v)
      (fun _ => (1 : ℤ)) (fun _ => (0 : ℤ)) l).symm
  unfold Bruhat.rank
  rw [hcount, List.map_take]
  unfold word
  rw [← List.ofFn_comp', List.sum_take_ofFn]
  unfold rankF
  rw [sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases hkp : k.val < p <;> simp [hkp]

private theorem frozen_bruhat_chain {n : ℕ} (x y : List ℕ) (hxy : Bruhat.BruhatLE n x y) :
    Relation.ReflTransGen UpStep (ofWord x hxy.1) (ofWord y hxy.2.1) := by
  apply rank_to_chain
  intro p q
  have h := hxy.2.2 p (q + 1)
  have hz : (Bruhat.rank x p (q + 1) : ℤ) ≤ Bruhat.rank y p (q + 1) := by exact_mod_cast h
  have hxrank := rank_word (ofWord x hxy.1) p q
  have hyrank := rank_word (ofWord y hxy.2.1) p q
  rw [word_ofWord] at hxrank hyrank
  rw [← hxrank, ← hyrank]
  exact hz

private noncomputable def pairedPerm {n : ℕ} (hn : 4 ≤ n)
    (w : {w : Perm (Fin n) // Preserves (prefixIndices n (n / 2)) w}) :
    {u : Perm (Fin n) // Preserves (evenIndices n) u} := by
  have hw : A n (word w.1) := (word_A w.1).mpr w.2
  have hu := f_image_B n hn (word w.1) hw
  refine ⟨ofWord (f n (word w.1)) hu.1, ?_⟩
  apply (word_B _).mp
  rw [word_ofWord]
  exact hu

private theorem pairedPerm_injective {n : ℕ} (hn : 4 ≤ n) : Function.Injective (pairedPerm hn) := by
  intro w z h
  have hw : A n (word w.1) := (word_A w.1).mpr w.2
  have hz : A n (word z.1) := (word_A z.1).mpr z.2
  have he := congrArg (fun v => word v.val) h
  change word (ofWord (f n (word w.val)) (f_image_B n hn (word w.val) hw).1) =
    word (ofWord (f n (word z.val)) (f_image_B n hn (word z.val) hz).1) at he
  rw [word_ofWord, word_ofWord] at he
  have hwords := f_injective n hn (word w.val) (word z.val) hw hz he
  exact Subtype.ext (word_injective hwords)

private theorem pairedPerm_bijective {n : ℕ} (hn : 4 ≤ n) : Function.Bijective (pairedPerm hn) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨pairedPerm_injective hn, ?_⟩
  rw [← Fintype.card_congr (blockEquiv (prefixIndices n (n / 2))),
    ← Fintype.card_congr (blockEquiv (evenIndices n)), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_perm]
  have hp := Fintype.card_congr (prefixEquiv n (n / 2) (by omega))
  have hc := Fintype.card_congr (prefixComplEquiv n (n / 2) (by omega))
  have he := Fintype.card_congr (evenEquiv n)
  have ho := Fintype.card_congr (oddEquiv n)
  simp only [Fintype.card_fin] at hp hc he ho
  rw [← hp, ← hc, ← he, ← ho]

private theorem chain_monomial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A)
    {w u : Perm (Fin n)} (hc : Relation.ReflTransGen UpStep w u) : monomial A u ≤ monomial A w := by
  let singletonEmbedding {n : ℕ} (i : Fin n) : Fin 1 ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun _ => i) (by intro a b hab; have : a.val < b.val := hab; omega)
  have entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A)
      (i j : Fin n) : 0 ≤ A i j := by
    have h := hA 1 (singletonEmbedding i) (singletonEmbedding j)
    simpa [singletonEmbedding, Matrix.det_unique, OrderEmbedding.ofStrictMono] using h
  let pairEmbedding {n : ℕ} (i j : Fin n) (hij : i < j) : Fin 2 ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun x => if x = 0 then i else j) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
  have minor_two_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A)
      {i j c d : Fin n} (hij : i < j) (hcd : c < d) :
      0 ≤ A i c * A j d - A i d * A j c := by
    have h := hA 2 (pairEmbedding i j hij) (pairEmbedding c d hcd)
    simpa [Matrix.det_fin_two, Matrix.submatrix_apply, pairEmbedding, OrderEmbedding.ofStrictMono] using h
  have monomial_swap_difference {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
      (w : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
      monomial A w - monomial A (w * swap i j) =
      (∏ k ∈ (univ.erase i).erase j, A k (w k)) *
        (A i (w i) * A j (w j) - A i (w j) * A j (w i)) := by
    classical
    unfold monomial
    have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
    have hj : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj]
    rw [← mul_prod_erase _ (fun k => A k ((w * swap i j) k)) hi,
      ← mul_prod_erase _ (fun k => A k ((w * swap i j) k)) hj]
    have hrest : (∏ k ∈ (univ.erase i).erase j, A k ((w * swap i j) k)) =
        ∏ k ∈ (univ.erase i).erase j, A k (w k) := by
      apply prod_congr rfl
      intro k hk
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      have hkj : k ≠ j := (mem_erase.mp hk).1
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne hki hkj]
    rw [hrest]
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]
    ring
  have chain_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A)
      (w : Perm (Fin n)) {i j : Fin n} (hij : i < j) (hw : w i < w j) :
      monomial A (w * swap i j) ≤ monomial A w := by
    rw [← sub_nonneg]
    rw [monomial_swap_difference A w (ne_of_lt hij)]
    apply mul_nonneg
    · exact prod_nonneg (fun k _ => entry_nonneg hA k (w k))
    · exact minor_two_nonneg hA hij hw
  apply hc.trans_induction_on (motive := fun {w u} _ => monomial A u ≤ monomial A w)
  · intro w; exact le_rfl
  · intro w u hstep
    rcases hstep with ⟨i, j, hij, hwi, rfl⟩
    exact chain_step hA w hij hwi
  · intro w v u _ _ h1 h2
    exact le_trans h2 h1

/-- The balanced permanental inequality for the complete range of the frozen theorem. -/
theorem balanced {n : ℕ} (hn : 4 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A) :
    principalPermanent A (evenIndices n) * principalPermanent A (univ \ evenIndices n) ≤
    principalPermanent A (prefixIndices n (n / 2)) *
      principalPermanent A (univ \ prefixIndices n (n / 2)) := by
  rw [permanent_block_expansion, permanent_block_expansion]
  rw [← Equiv.sum_comp (Equiv.ofBijective (pairedPerm hn) (pairedPerm_bijective hn))]
  apply Finset.sum_le_sum
  intro w _
  have hw : Bruhat.A n (word w.1) := (word_A w.1).mpr w.2
  have hbr := Bruhat.result n hn (word w.1) hw
  have hc := frozen_bruhat_chain (word w.1) (f n (word w.1)) hbr
  have hm : monomial A (ofWord (f n (word w.1)) hbr.2.1) ≤ monomial A (ofWord (word w.1) hbr.1) := by
    exact chain_monomial hA hc
  have he : ofWord (word w.1) hbr.1 = w.1 := ofWord_word _
  rw [he] at hm
  exact hm

end PSW

end

section

open Finset Matrix Equiv
namespace PSW
open scoped Classical

/-- A single identity entry adjoined before the original matrix. -/
def padOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i => Fin.cases 0 (fun j => A i j) j) i

private def predEmbedding {k n : ℕ} (r : Fin k ↪o Fin (n + 1))
    (hr : ∀ i, 0 < (r i).val) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(r i).val - 1, by have hi := (r i).isLt; have hp := hr i; omega⟩)
    (by intro i j hij; have hh := r.strictMono hij; have hp := hr i; have hq := hr j; change (r i).val - 1 < (r j).val - 1; omega)

private def tailEmbedding {k n : ℕ} (r : Fin (k + 1) ↪o Fin (n + 1)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(r i.succ).val - 1, by
    have hi := (r i.succ).isLt
    have hh := r.strictMono (Fin.succ_pos i)
    omega⟩) (by
    intro i j hij
    have hh := r.strictMono (Fin.succ_lt_succ_iff.mpr hij)
    have hp := r.strictMono (Fin.succ_pos i)
    change (r i.succ).val - 1 < (r j.succ).val - 1
    omega)

/-- Identity padding preserves every literal ordered square minor. -/
theorem tnn_padOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A) : TNN (padOne A) := by
  have padOne_pred {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
      (r c : Fin k ↪o Fin (n + 1)) (hr : ∀ i, 0 < (r i).val) (hc : ∀ j, 0 < (c j).val) :
      (padOne A).submatrix r c = A.submatrix (predEmbedding r hr) (predEmbedding c hc) := by
    ext i j
    have hri : (predEmbedding r hr i).succ = r i := by
      apply Fin.ext; simp [predEmbedding, OrderEmbedding.ofStrictMono]; have hh := hr i; omega
    have hcj : (predEmbedding c hc j).succ = c j := by
      apply Fin.ext; simp [predEmbedding, OrderEmbedding.ofStrictMono]; have hh := hc j; omega
    simp only [Matrix.submatrix_apply]
    rw [← hri, ← hcj]
    rfl
  intro k r c
  cases k with
  | zero => simp [Matrix.det_isEmpty]
  | succ k =>
    by_cases hr0 : r 0 = 0
    · by_cases hc0 : c 0 = 0
      · have hminor : ((padOne A).submatrix r c).det = (A.submatrix (tailEmbedding r) (tailEmbedding c)).det := by
          rw [Matrix.det_succ_row_zero]
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · have h00 : padOne A (0 : Fin (n + 1)) 0 = 1 := rfl
            simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, hr0, hc0, h00]
            simp only [Fin.succAbove_zero]
            congr 1
            ext i j
            have hri : (tailEmbedding r i).succ = r i.succ := by
              apply Fin.ext
              simp [tailEmbedding, OrderEmbedding.ofStrictMono]
              have hh := r.strictMono (Fin.succ_pos i); omega
            have hcj : (tailEmbedding c j).succ = c j.succ := by
              apply Fin.ext
              simp [tailEmbedding, OrderEmbedding.ofStrictMono]
              have hh := c.strictMono (Fin.succ_pos j); omega
            simp only [Matrix.submatrix_apply]
            rw [← hri, ← hcj]
            rfl
          · intro j _ hj
            have hcj : c j ≠ 0 := by intro he; exact hj (c.injective (he.trans hc0.symm))
            obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hcj
            have h0s : padOne A (0 : Fin (n + 1)) j'.succ = 0 := rfl
            simp only [Matrix.submatrix_apply, hr0, hj', h0s, mul_zero, zero_mul]
          · simp
        rw [hminor]
        exact hA k (tailEmbedding r) (tailEmbedding c)
      · have hzero : ((padOne A).submatrix r c).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro j
          have hcj : c j ≠ 0 := by
            intro he
            have hmon : c 0 ≤ c j := c.monotone (Fin.zero_le _)
            rw [he] at hmon
            have : c 0 = 0 := le_antisymm hmon (Fin.zero_le _)
            exact hc0 this
          obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hcj
          rw [Matrix.submatrix_apply, hr0, hj']
          rfl
        rw [hzero]
    · by_cases hc0 : c 0 = 0
      · have hzero : ((padOne A).submatrix r c).det = 0 := by
          apply Matrix.det_eq_zero_of_column_eq_zero 0
          intro i
          have hri : r i ≠ 0 := by
            intro he
            have hmon : r 0 ≤ r i := r.monotone (Fin.zero_le _)
            rw [he] at hmon
            exact hr0 (le_antisymm hmon (Fin.zero_le _))
          obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero hri
          rw [Matrix.submatrix_apply, hc0, hi']
          rfl
        rw [hzero]
      · have hr : ∀ i, 0 < (r i).val := by
          intro i
          have hmon : r 0 ≤ r i := r.monotone (Fin.zero_le _)
          have hrpos : 0 < (r 0).val := by
            have hrval : (r 0).val ≠ 0 := fun h => hr0 (Fin.ext h)
            omega
          omega
        have hc : ∀ j, 0 < (c j).val := by
          intro j
          have hmon : c 0 ≤ c j := c.monotone (Fin.zero_le _)
          have hcpos : 0 < (c 0).val := by
            have hcval : (c 0).val ≠ 0 := fun h => hc0 (Fin.ext h)
            omega
          omega
        rw [padOne_pred A r c hr hc]
        exact hA (k + 1) (predEmbedding r hr) (predEmbedding c hc)

/-- Repeated first-position identity padding; its order is `n+d`. -/
def padLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ∀ d : ℕ, Matrix (Fin (n + d)) (Fin (n + d)) ℝ
  | 0 => A
  | d + 1 => padOne (padLeft A d)

theorem tnn_padLeft {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A) (d : ℕ) : TNN (padLeft A d) := by
  induction d with
  | zero => exact hA
  | succ d ih => exact tnn_padOne ih

end PSW

end

section

open Finset Matrix Equiv
namespace PSW
open scoped Classical

private def padOption {α : Type*} (M : Matrix α α ℝ) : Matrix (Option α) (Option α) ℝ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => M i j

private theorem permanent_padOption {α : Type*} [DecidableEq α] [Fintype α] (M : Matrix α α ℝ) :
    (padOption M).permanent = M.permanent := by
  rw [Matrix.permanent, ← Perm.decomposeOption.symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_option]
  have hzero : ∀ i : α, (∑ σ : Perm α,
      ∏ k : Option α, padOption M (Perm.decomposeOption.symm (some i, σ) k) k) = 0 := by
    intro i
    apply Finset.sum_eq_zero
    intro σ _
    apply Finset.prod_eq_zero (mem_univ none)
    simp [padOption, Perm.decomposeOption_symm_apply, Perm.mul_apply]
  simp_rw [hzero]
  simp only [Finset.sum_const_zero, add_zero]
  unfold Matrix.permanent
  apply Finset.sum_congr rfl
  intro σ _
  simp [Fintype.prod_option, padOption]

/-- The original part of any principal index set after one left identity padding. -/
def oldIndices {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter (fun i => i.succ ∈ s)

private def succSubsetEquiv {n : ℕ} (s : Finset (Fin (n + 1))) (hs : (0 : Fin (n + 1)) ∉ s) :
    oldIndices s ≃ s where
  toFun i := ⟨i.val.succ, by simpa [oldIndices] using i.property⟩
  invFun i := ⟨i.val.pred (by intro h; exact hs (h ▸ i.property)), by
    simp only [oldIndices, mem_filter, mem_univ, true_and]
    simp [i.property]⟩
  left_inv i := by apply Subtype.ext; simp
  right_inv i := by apply Subtype.ext; simp

private def optionSubsetEquiv {n : ℕ} (s : Finset (Fin (n + 1))) (hs : (0 : Fin (n + 1)) ∈ s) :
    Option (oldIndices s) ≃ s where
  toFun
    | none => ⟨0, hs⟩
    | some i => ⟨i.val.succ, by simpa [oldIndices] using i.property⟩
  invFun i := if h : i.val = 0 then none else
    some ⟨i.val.pred h, by simp only [oldIndices, mem_filter, mem_univ, true_and]; simp [i.property]⟩
  left_inv i := by cases i with
    | none => simp
    | some i => simp [Fin.succ_ne_zero]
  right_inv i := by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]; exact Subtype.ext hi.symm
    · simp [hi]

/-- An adjoined identity leaves the permanent of every selected principal block unchanged. -/
theorem principal_padOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin (n + 1))) :
    principalPermanent (padOne A) s = principalPermanent A (oldIndices s) := by
  have permanent_reindex {α β : Type} [DecidableEq α] [Fintype α]
      [DecidableEq β] [Fintype β] (e : α ≃ β) (M : Matrix β β ℝ) : (M.submatrix e e).permanent = M.permanent := by
    unfold Matrix.permanent
    apply Fintype.sum_equiv (Equiv.permCongr e)
    intro σ
    apply Fintype.prod_equiv e
    intro i
    simp
  classical
  by_cases hs : (0 : Fin (n + 1)) ∈ s
  · let e := optionSubsetEquiv s hs
    have hm : ((padOne A).submatrix (fun i : s => i.val) (fun i : s => i.val)).submatrix e e =
        padOption (A.submatrix (fun i : oldIndices s => i.val) (fun i : oldIndices s => i.val)) := by
      ext i j
      cases i <;> cases j <;> rfl
    unfold principalPermanent
    rw [← permanent_reindex e, hm, permanent_padOption]
  · let e := succSubsetEquiv s hs
    have hm : ((padOne A).submatrix (fun i : s => i.val) (fun i : s => i.val)).submatrix e e =
        A.submatrix (fun i : oldIndices s => i.val) (fun i : oldIndices s => i.val) := by
      ext i j
      rfl
    unfold principalPermanent
    rw [← permanent_reindex e, hm]

/-- The split product and alternating parity product appearing in the exact target. -/
noncomputable def splitProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℕ) : ℝ :=
  principalPermanent A (prefixIndices n h) * principalPermanent A (univ \ prefixIndices n h)

noncomputable def parityProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  principalPermanent A (evenIndices n) * principalPermanent A (univ \ evenIndices n)

theorem split_padLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d h : ℕ) :
    splitProduct (padLeft A d) (h + d) = splitProduct A h := by
  have split_padOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℕ) :
      splitProduct (padOne A) (h + 1) = splitProduct A h := by
    have hprefix : oldIndices (prefixIndices (n + 1) (h + 1)) = prefixIndices n h := by
      ext i
      simp [oldIndices, prefixIndices]
    have hcompl : ∀ s : Finset (Fin (n + 1)),
        oldIndices (univ \ s) = univ \ oldIndices s := by
      intro s
      ext i
      simp [oldIndices]
    unfold splitProduct
    rw [principal_padOne, principal_padOne, hprefix,
      hcompl (prefixIndices (n + 1) (h + 1)), hprefix]
  induction d with
  | zero => rfl
  | succ d ih =>
    change splitProduct (padOne (padLeft A d)) ((h + d) + 1) = _
    rw [split_padOne, ih]

theorem parity_padLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    parityProduct (padLeft A d) = parityProduct A := by
  have parity_padOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
      parityProduct (padOne A) = parityProduct A := by
    have heven : oldIndices (evenIndices (n + 1)) = univ \ evenIndices n := by
      ext i
      simp only [oldIndices, evenIndices, mem_filter, mem_univ, true_and, mem_sdiff, Fin.val_succ]
      omega
    have hcompl : ∀ s : Finset (Fin (n + 1)),
        oldIndices (univ \ s) = univ \ oldIndices s := by
      intro s
      ext i
      simp [oldIndices]
    have hcompleven : oldIndices (univ \ evenIndices (n + 1)) = evenIndices n := by
      rw [hcompl, heven]
      simp
    unfold parityProduct
    rw [principal_padOne, principal_padOne, heven, hcompleven]
    exact mul_comm _ _
  induction d with
  | zero => rfl
  | succ d ih => change parityProduct (padOne (padLeft A d)) = _; rw [parity_padOne, ih]

end PSW

end

section

open Finset Matrix Equiv
namespace PSW
open scoped Classical

/-- Reverse rows and columns simultaneously, preserving the ordered-minor signs. -/
def reverseMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix Fin.rev Fin.rev

end PSW

end

section

open Finset Matrix Equiv
namespace PSW

def claim : Prop := ∀ n : ℕ, 2 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
  TNN A → ∀ h : ℕ, 1 ≤ h → h ≤ n - 1 →
  principalPermanent A (evenIndices n) * principalPermanent A (univ \ evenIndices n) ≤
  principalPermanent A (prefixIndices n h) * principalPermanent A (univ \ prefixIndices n h)

/-- Every TNN real matrix satisfies Pan–Skandera–Wang's conjectured inequality at every split. -/
theorem result : claim := by
  let reverseEmbedding {k n : ℕ} (r : Fin k ↪o Fin n) : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (r i.rev).rev) (by
      intro i j hij
      apply Fin.rev_lt_rev.mpr
      exact r.strictMono (Fin.rev_lt_rev.mpr hij))
  have tnn_reverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : TNN A) : TNN (reverseMatrix A) := by
    intro k r c
    have hm : (reverseMatrix A).submatrix r c =
        (A.submatrix (reverseEmbedding r) (reverseEmbedding c)).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp [reverseMatrix, Matrix.submatrix_apply, reverseEmbedding, OrderEmbedding.ofStrictMono, Fin.revPerm]
    rw [hm, Matrix.det_submatrix_equiv_self]
    exact hA k (reverseEmbedding r) (reverseEmbedding c)
  let reverseIndices {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n) := univ.filter (fun i => i.rev ∈ s)
  have permanent_reindex {α β : Type} [DecidableEq α] [Fintype α]
      [DecidableEq β] [Fintype β] (e : α ≃ β) (M : Matrix β β ℝ) : (M.submatrix e e).permanent = M.permanent := by
    unfold Matrix.permanent
    apply Fintype.sum_equiv (Equiv.permCongr e)
    intro σ
    apply Fintype.prod_equiv e
    intro i
    simp


  let reverseSubsetEquiv {n : ℕ} (s : Finset (Fin n)) : reverseIndices s ≃ s := {
    toFun i := ⟨i.val.rev, (Finset.mem_filter.mp i.property).2⟩
    invFun i := ⟨i.val.rev, by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simp [i.property]⟩⟩
    left_inv i := by apply Subtype.ext; simp
    right_inv i := by apply Subtype.ext; simp
  }
  have principal_reverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
      principalPermanent (reverseMatrix A) s = principalPermanent A (reverseIndices s) := by
    let e := reverseSubsetEquiv s
    have hm : ((reverseMatrix A).submatrix (fun i : s => i.val) (fun i : s => i.val)).submatrix e e =
        A.submatrix (fun i : reverseIndices s => i.val) (fun i : reverseIndices s => i.val) := by
      ext i j
      simp [reverseMatrix, e, reverseSubsetEquiv]
    unfold principalPermanent
    rw [← permanent_reindex e, hm]
  have split_reverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {h : ℕ} (hh : h ≤ n) :
      splitProduct (reverseMatrix A) h = splitProduct A (n - h) := by
    have hcompl : ∀ s : Finset (Fin n),
        reverseIndices (univ \ s) = univ \ reverseIndices s := by
      intro s
      ext i
      simp [reverseIndices]
    have hprefix : reverseIndices (prefixIndices n h) = univ \ prefixIndices n (n - h) := by
      ext i
      simp only [reverseIndices, prefixIndices, mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
      have hn := i.isLt
      simp only [Fin.val_rev]
      omega
    unfold splitProduct
    rw [principal_reverse, principal_reverse, hcompl, hprefix]
    simp [mul_comm]


  have parity_reverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
      parityProduct (reverseMatrix A) = parityProduct A := by
    have hcompl : ∀ s : Finset (Fin n),
        reverseIndices (univ \ s) = univ \ reverseIndices s := by
      intro s
      ext i
      simp [reverseIndices]
    have heven : reverseIndices (evenIndices n) =
        if n % 2 = 0 then univ \ evenIndices n else evenIndices n := by
      ext i
      simp only [reverseIndices, evenIndices, mem_filter, mem_univ, true_and]
      have hn := i.isLt
      rw [Fin.val_rev]
      split_ifs <;> simp only [mem_sdiff, mem_filter, mem_univ, true_and] <;> omega
    unfold parityProduct
    rw [principal_reverse, principal_reverse, hcompl, heven]
    split_ifs
    · simp [mul_comm]
    · rfl
  have lower_half : ∀ {n h : ℕ}, 3 ≤ n → 1 ≤ h → 2 * h ≤ n →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, TNN A → parityProduct A ≤ splitProduct A h := by
    intro n h hn hh1 hhalf A hA
    let d := n - 2 * h
    have hN : 4 ≤ n + d := by dsimp [d]; omega
    have hmid : (n + d) / 2 = h + d := by dsimp [d]; omega
    have hb := balanced hN (tnn_padLeft hA d)
    change parityProduct (padLeft A d) ≤ splitProduct (padLeft A d) ((n + d) / 2) at hb
    rw [hmid, parity_padLeft, split_padLeft] at hb
    exact hb
  intro n hn A hA h hh1 hhn
  change parityProduct A ≤ splitProduct A h
  have hhn' : h ≤ n := by omega
  by_cases hn2 : n = 2
  · subst n
    have hh : h = 1 := by omega
    subst h
    have he : evenIndices 2 = univ \ prefixIndices 2 1 := by
      ext i
      fin_cases i <;> simp [evenIndices, prefixIndices]
    unfold parityProduct splitProduct
    rw [he]
    have hc : (univ : Finset (Fin 2)) \ (univ \ prefixIndices 2 1) = prefixIndices 2 1 := by
      ext i
      simp
    rw [hc, mul_comm]
  · have hn3 : 3 ≤ n := by omega
    by_cases hhalf : 2 * h ≤ n
    · exact lower_half hn3 hh1 hhalf hA
    · have hk1 : 1 ≤ n - h := by omega
      have hkhalf : 2 * (n - h) ≤ n := by omega
      have hr := lower_half hn3 hk1 hkhalf (tnn_reverse hA)
      rw [parity_reverse, split_reverse A (by omega : n - h ≤ n), Nat.sub_sub_self hhn'] at hr
      exact hr

end PSW

end

end Proof_S_arxiv_2606_13162

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_13162.main := by
  intro n h hh hn A hA
  have ht : Proof_S_arxiv_2606_13162.PSW.TNN A := fun r u v => hA r u v u.strictMono v.strictMono
  have result := Proof_S_arxiv_2606_13162.PSW.result n (by omega) A ht h (by omega) (by omega)
  let E := Proof_S_arxiv_2606_13162.PSW.evenIndices n
  let L := Proof_S_arxiv_2606_13162.PSW.prefixIndices n h
  have hO : Finset.univ \ E = Finset.univ.filter (fun i : Fin n => (i.val + 1) % 2 = 1) := by
    ext i
    simp [E, Proof_S_arxiv_2606_13162.PSW.evenIndices]
  have hR : Finset.univ \ L = Finset.univ.filter (fun i : Fin n => h ≤ i.val) := by
    ext i
    simp [L, Proof_S_arxiv_2606_13162.PSW.prefixIndices]
  change (Proof_S_arxiv_2606_13162.PSW.principalPermanent A E) *
      (Proof_S_arxiv_2606_13162.PSW.principalPermanent A (Finset.univ \ E)) ≤
    (Proof_S_arxiv_2606_13162.PSW.principalPermanent A L) *
      (Proof_S_arxiv_2606_13162.PSW.principalPermanent A (Finset.univ \ L)) at result
  rw [hO, hR] at result
  exact result

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
