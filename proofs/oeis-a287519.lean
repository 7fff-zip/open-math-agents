import OMAStatements.S_oeis_a287519
import Mathlib

/-!
# A287519: the positions of 0 in the 1-limiting word of 00 -> 1000, 10 -> 000

This proof is @alireza-karimi's proof of the companion entry A287186 (PR #62374, the positions of 1
in the same word, against statements/oeis-a287186.lean, whose definitions this statement copies
verbatim). The lemmas are used unchanged. Only the final assembly is new; it keeps the 0s of the
1-limiting word (`odd = true`, `bit = false`).

* Dekking's substitution a ↦ b, b ↦ c, c ↦ baab, with blocks 00, 1000, 0001000, codes the iterates:
  `replace (block n x ++ w) = block (n+1) x ++ replace w`.
* `odd_zero_bounds`: 8/7 ≤ a(n)/n ≤ 2 for n ≥ 1, from a finite automaton check over the tiles.
* `ratio_limit`: a(n)/n → m/(m-1), where m = (3+4λ+2λ²)/(1+λ) and λ³ = 2λ + 2. The proof bounds
  the error growth of the blocks against their mass.
* m/(m-1) = 1.2041… lies in [1.20, 1.21), and m/(m-1) - a(n)/n ∈ [1.2041 - 2, 1.2041 - 8/7] ⊂ (-1, 1).
-/

namespace Proof_S_oeis_a287519

open OMA.S_oeis_a287519

-- Dekking's three-letter substitution and its binary decoration (OEIS A287372).
inductive Tile
  | a | b | c

open Tile

def code : Tile → List Bool
  | a => [false, false]
  | b => [true, false, false, false]
  | c => [false, false, false, true, false, false, false]

def rule : Tile → List Tile
  | a => [b]
  | b => [c]
  | c => [b, a, a, b]

def block : ℕ → Tile → List Bool
  | 0, x => code x
  | n + 1, x => (rule x).flatMap (block n)

def letters : ℕ → Tile → List Tile
  | 0, x => [x]
  | n + 1, x => (rule x).flatMap (letters n)

def seed : Bool → Tile
  | true => b
  | false => c

lemma replace_block (n : ℕ) (x : Tile) (w : List Bool) :
    replace (block n x ++ w) = block (n + 1) x ++ replace w := by
  induction n generalizing x w with
  | zero => cases x <;> rfl
  | succ n ih =>
    cases x <;> simp [block, rule, List.append_assoc, ih]

lemma iterate_block (n : ℕ) : replace^[n] [false,false] = block n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa [replace] using replace_block n a []

lemma block_b (n : ℕ) : block n b = block (n + 1) a := by
  simp [block, rule]

lemma block_c (n : ℕ) : block n c = block (n + 2) a := by
  simp [block, rule]

lemma stage_block (odd : Bool) (k : ℕ) : stage odd k = block (2*k) (seed odd) := by
  cases odd <;> simp [stage, iterate_block, seed, block_b, block_c]

lemma decompose (k j : ℕ) (x : Tile) :
    block (k + j) x = (letters j x).flatMap (block k) := by
  induction j generalizing x with
  | zero => simp [letters]
  | succ j ih =>
    rw [Nat.add_succ, block, letters, List.flatMap_assoc]
    congr 1
    funext y
    exact ih y

lemma double_block (n : ℕ) (odd : Bool) :
    ∃ w, block (n + 2) (seed odd) = block n (seed odd) ++ w ++ block n (seed odd) := by
  cases odd
  · refine ⟨block n b ++ block n b, ?_⟩
    simp [seed, block, rule, List.append_assoc]
  · refine ⟨block n a ++ block n a, ?_⟩
    simp [seed, block, rule, List.append_assoc]

lemma stage_mono (odd : Bool) {k j : ℕ} (h : k ≤ j) : stage odd k <+: stage odd j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    rw [stage_block, stage_block, show 2*(j+1) = 2*j+2 by omega]
    obtain ⟨w, hw⟩ := double_block (2*j) odd
    exact ⟨w ++ block (2*j) (seed odd), by rw [hw, List.append_assoc]⟩

lemma letters_begin (j : ℕ) (odd : Bool) :
    ∃ xs, letters (2*j) (seed odd) = seed odd :: xs := by
  induction j with
  | zero => exact ⟨[], rfl⟩
  | succ j ih =>
    obtain ⟨xs, hx⟩ := ih
    rw [show 2*(j+1) = 2*j+2 by omega]
    cases odd
    · simp only [seed] at hx ⊢
      simp [letters, rule, hx]
    · simp only [seed] at hx ⊢
      simp [letters, rule, hx]

lemma stage_decompose (odd : Bool) (k j : ℕ) :
    ∃ xs : List Tile, stage odd (k+j) =
      block (2*k) (seed odd) ++ xs.flatMap (block (2*k)) := by
  obtain ⟨xs, hx⟩ := letters_begin j odd
  refine ⟨xs, ?_⟩
  rw [stage_block, Nat.mul_add, decompose, hx, List.flatMap_cons]

lemma stage_count (odd bit : Bool) (k : ℕ) : k+1 ≤ (stage odd k).count bit := by
  induction k with
  | zero => cases odd <;> cases bit <;> decide
  | succ k ih =>
    rw [stage_block] at ih ⊢
    rw [show 2*(k+1) = 2*k+2 by omega]
    obtain ⟨w, hw⟩ := double_block (2*k) odd
    rw [hw]
    simp only [List.count_append]
    omega

lemma split_count (w : List Bool) (bit : Bool) (n : ℕ)
    (hn : 0 < n) (hc : n ≤ w.count bit) :
    ∃ u v, w = u ++ bit :: v ∧ n = u.count bit + 1 := by
  induction w generalizing n with
  | nil => simp at hc; omega
  | cons x xs ih =>
    by_cases hx : x = bit
    · subst x
      have hcount : (bit :: xs).count bit = xs.count bit + 1 := by simp
      by_cases h : n = 1
      · exact ⟨[], xs, rfl, by simpa using h⟩
      · obtain ⟨u,v, hu, hv⟩ := ih (n-1) (by omega) (by omega)
        exact ⟨bit::u, v, by simp [hu], by simp; omega⟩
    · have hcount : (x :: xs).count bit = xs.count bit := by simp [hx]
      obtain ⟨u,v, hu, hv⟩ := ih n hn (by omega)
      exact ⟨x::u, v, by simp [hu], by simpa [hx] using hv⟩

lemma split_unique (bit : Bool) (u v u' v' : List Bool)
    (he : u ++ bit :: v = u' ++ bit :: v')
    (hc : u.count bit = u'.count bit) : u.length = u'.length := by
  rcases List.append_eq_append_iff.mp he with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
  · cases w with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, _⟩
      simp at hc
  · cases w with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, _⟩
      simp at hc

lemma occurs_le_unique {odd bit : Bool} {n p q k j : ℕ}
    (hkj : k ≤ j) {u v u' v' : List Bool}
    (hk : stage odd k = u ++ bit :: v) (hj : stage odd j = u' ++ bit :: v')
    (hn : n = u.count bit + 1) (hn' : n = u'.count bit + 1)
    (hp : p = u.length + 1) (hq : q = u'.length + 1) : p = q := by
  obtain ⟨w, hw⟩ := stage_mono odd hkj
  rw [hk, hj, List.append_assoc] at hw
  change u ++ bit :: (v ++ w) = u' ++ bit :: v' at hw
  have hl := split_unique bit u (v ++ w) u' v' hw (by omega)
  omega

lemma occurs_unique {odd bit : Bool} {n p q : ℕ}
    (hp : Occurs odd bit n p) (hq : Occurs odd bit n q) : p = q := by
  obtain ⟨k,u,v,hk,hn,hp⟩ := hp
  obtain ⟨j,u',v',hj,hn',hq⟩ := hq
  rcases le_total k j with h | h
  · exact occurs_le_unique h hk hj hn hn' hp hq
  · exact (occurs_le_unique h hj hk hn' hn hq hp).symm

lemma occurs_exists (odd bit : Bool) {n : ℕ} (hn : 0 < n) :
    ∃ p, Occurs odd bit n p := by
  obtain ⟨u,v,he,hc⟩ := split_count (stage odd n) bit n hn
    (by have := stage_count odd bit n; omega)
  exact ⟨u.length + 1, n, u, v, he, hc, rfl⟩

lemma position_occurs (odd bit : Bool) {n : ℕ} (hn : 0 < n) :
    Occurs odd bit n (position odd bit n) :=
  Nat.sInf_mem (occurs_exists odd bit hn)

lemma ratio_of_occurs {odd bit : Bool} {n p : ℕ} (hn : 0 < n)
    (h : Occurs odd bit n p) : ratio odd bit n = (p : ℝ)/n := by
  have hp := occurs_unique (position_occurs odd bit hn) h
  simp [ratio, hp]

def hit (bit x : Bool) : ℕ := if x = bit then 1 else 0

def charge (bit : Bool) (a b : ℤ) (w : List Bool) : ℤ :=
  a * (w.length : ℤ) + b * (w.count bit : ℤ)

lemma count_step (bit x : Bool) (w : List Bool) :
    (x :: w).count bit = hit bit x + w.count bit := by
  simp [List.count_cons, hit, Nat.add_comm]

lemma charge_step (bit x : Bool) (a b : ℤ) (w : List Bool) :
    charge bit a b (x :: w) = a + b * (hit bit x : ℤ) + charge bit a b w := by
  simp only [charge, List.length_cons, count_step, Nat.cast_add, Nat.cast_one]
  ring

lemma charge_append (bit : Bool) (a b : ℤ) (u v : List Bool) :
    charge bit a b (u ++ v) = charge bit a b u + charge bit a b v := by
  simp only [charge, List.length_append, List.count_append, Nat.cast_add]
  ring

-- The scan checks the cumulative charge at every bit occurrence after the skipped ones.
def scan (bit : Bool) (a b : ℤ) : List Bool → ℕ → ℤ → Bool
  | [], _, _ => true
  | x :: xs, s, z =>
    let z' := z + (a + b * (hit bit x : ℤ))
    decide (x = bit → s = 0 → 0 ≤ z') && scan bit a b xs (s - hit bit x) z'

lemma scan_append (bit : Bool) (a b : ℤ) (u v : List Bool) (s : ℕ) (z : ℤ) :
    scan bit a b (u ++ v) s z =
      (scan bit a b u s z &&
        scan bit a b v (s - u.count bit) (z + charge bit a b u)) := by
  induction u generalizing s z with
  | nil => simp [scan, charge]
  | cons x xs ih =>
    simp only [List.cons_append, scan, ih, count_step, charge_step, Bool.and_assoc]
    rw [Nat.sub_sub, Int.add_assoc]

lemma scan_mono (bit : Bool) (a b : ℤ) (w : List Bool) {s t : ℕ} {z y : ℤ}
    (hst : s ≤ t) (hzy : z ≤ y) (h : scan bit a b w s z = true) :
    scan bit a b w t y = true := by
  induction w generalizing s t z y with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ih (by omega) (by omega) h.2⟩
    intro hx ht
    have hz := h.1 hx (by omega)
    omega

lemma scan_sound (bit : Bool) (a b : ℤ) (u v : List Bool) (s : ℕ) (z : ℤ)
    (h : scan bit a b (u ++ bit :: v) s z = true) (hs : s ≤ u.count bit) :
    0 ≤ z + charge bit a b (u ++ [bit]) := by
  rw [scan_append] at h
  have hs' : s - u.count bit = 0 := Nat.sub_eq_zero_of_le hs
  simp only [hs', Bool.and_eq_true, scan, decide_eq_true_eq, hit, if_pos, Nat.cast_one,
    mul_one, forall_const] at h
  have hh := h.2.1
  rw [charge_append]
  simp [charge] at hh ⊢
  omega

lemma scan_tiles (bit : Bool) (a b d : ℤ) (k : ℕ) (xs : List Tile)
    (hblocks : ∀ x, 0 ≤ charge bit a b (block k x) ∧
      scan bit a b (block k x) 0 d = true)
    (s : ℕ) (z : ℤ) (hz : d ≤ z) :
    scan bit a b (xs.flatMap (block k)) s z = true := by
  induction xs generalizing s z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, scan_append, Bool.and_eq_true]
    refine ⟨scan_mono bit a b _ (Nat.zero_le s) hz (hblocks x).2, ih _ _ ?_⟩
    have := (hblocks x).1
    omega

lemma checked_bound (odd bit : Bool) (a b d : ℤ) (s : ℕ)
    (hfirst : scan bit a b (block 8 (seed odd)) s 0 = true)
    (hbank : d ≤ charge bit a b (block 8 (seed odd)))
    (hblocks : ∀ x, 0 ≤ charge bit a b (block 8 x) ∧
      scan bit a b (block 8 x) 0 d = true)
    {n : ℕ} (hn : s + 1 ≤ n) :
    0 ≤ a * (position odd bit n : ℤ) + b * (n : ℤ) := by
  obtain ⟨k,u,v,hk,hc,hp⟩ := position_occurs odd bit (by omega : 0 < n)
  obtain ⟨tail, ht⟩ := stage_mono odd (show k ≤ 4+k by omega)
  obtain ⟨xs, hx⟩ := stage_decompose odd 4 k
  have hscan : scan bit a b (stage odd (4+k)) s 0 = true := by
    rw [hx, scan_append, Bool.and_eq_true]
    exact ⟨hfirst, scan_tiles bit a b d 8 xs hblocks _ _ (by simpa using hbank)⟩
  rw [← ht, hk, List.append_assoc] at hscan
  have h := scan_sound bit a b u (v ++ tail) s 0 hscan (by omega)
  rw [hp, hc]
  simpa [charge, List.count_append, List.length_append] using h

lemma lower_ratio {odd bit : Bool} {n A B : ℕ} (hn : 0 < n) (hA : 0 < A)
    (h : 0 ≤ (A : ℤ) * (position odd bit n : ℤ) - (B : ℤ) * (n : ℤ)) :
    (B : ℝ) / A ≤ ratio odd bit n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h' : (0 : ℝ) ≤ (A : ℝ) * (position odd bit n : ℝ) - (B : ℝ) * (n : ℝ) := by
    exact_mod_cast h
  rw [ratio, div_le_div_iff₀ hA' hn']
  linarith

lemma upper_ratio {odd bit : Bool} {n A B : ℕ} (hn : 0 < n) (hA : 0 < A)
    (h : 0 ≤ -(A : ℤ) * (position odd bit n : ℤ) + (B : ℤ) * (n : ℤ)) :
    ratio odd bit n ≤ (B : ℝ) / A := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h' : (0 : ℝ) ≤ -(A : ℝ) * (position odd bit n : ℝ) + (B : ℝ) * (n : ℝ) := by
    exact_mod_cast h
  rw [ratio, div_le_div_iff₀ hn' hA']
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma odd_one_bounds (n : ℕ) (hn : 3 ≤ n) :
    16/3 ≤ ratio true true n ∧ ratio true true n ≤ 6 := by
  constructor
  · apply lower_ratio (A := 3) (B := 16) (by omega) (by decide)
    simpa [sub_eq_add_neg, neg_mul] using
      checked_bound true true 3 (-16) 13 2 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn
  · simpa using upper_ratio (A := 1) (B := 6) (by omega) (by decide)
      (checked_bound true true (-1) 6 0 2 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma odd_zero_bounds (n : ℕ) (hn : 1 ≤ n) :
    8/7 ≤ ratio true false n ∧ ratio true false n ≤ 2 := by
  constructor
  · apply lower_ratio (A := 7) (B := 8) hn (by decide)
    simpa [sub_eq_add_neg, neg_mul] using
      checked_bound true false 7 (-8) 3 0 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn
  · simpa using upper_ratio (A := 1) (B := 2) hn (by decide)
      (checked_bound true false (-1) 2 0 0 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma even_one_bounds (n : ℕ) (hn : 1 ≤ n) :
    4 ≤ ratio false true n ∧ ratio false true n ≤ 600/101 := by
  constructor
  · simpa using lower_ratio (A := 1) (B := 4) hn (by decide)
      (by simpa [sub_eq_add_neg, neg_mul] using
          checked_bound false true 1 (-4) 3 0 (by decide) (by decide)
            (by intro x; cases x <;> decide) hn)
  · exact upper_ratio (A := 101) (B := 600) hn (by decide)
      (checked_bound false true (-101) 600 42 0 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma even_zero_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ratio false false n ∧ ratio false false n ≤ 13/10 := by
  constructor
  · simpa using lower_ratio (A := 1) (B := 1) hn (by decide)
      (by simpa [sub_eq_add_neg, neg_mul] using
          checked_bound false false 1 (-1) 0 0 (by decide) (by decide)
            (by intro x; cases x <;> decide) hn)
  · exact upper_ratio (A := 10) (B := 13) hn (by decide)
      (checked_bound false false (-10) 13 7 0 (by decide) (by decide)
        (by intro x; cases x <;> decide) hn)

def witnessCheck (odd bit : Bool) (k n p : ℕ) : Prop :=
  let w := block (2*k) (seed odd)
  let u := w.take (p-1)
  w = u ++ bit :: w.drop p ∧ n = u.count bit + 1 ∧ p = u.length + 1

lemma witness (odd bit : Bool) (k n p : ℕ) (h : witnessCheck odd bit k n p) :
    Occurs odd bit n p := by
  unfold witnessCheck at h
  exact ⟨k, _, _, stage_block odd k |>.trans h.1, h.2⟩

lemma root_exists :
    ∃ l : ℝ, 176929/100000 ≤ l ∧ l ≤ 176930/100000 ∧ l^3 = 2*l+2 := by
  let f : ℝ → ℝ := fun x => x^3 - (2*x+2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f (176929/100000)) (f (176930/100000)) := by
    constructor <;> norm_num [f]
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc
    (by norm_num : (176929/100000 : ℝ) ≤ 176930/100000) hf.continuousOn hz
  exact ⟨l, hl.1, hl.2, by dsimp [f] at he; linarith⟩

noncomputable def slope (l : ℝ) : ℝ := (3+4*l+2*l^2)/(1+l)

lemma slope_formula {l : ℝ} (hl : 1 < l) (he : l^3 = 2*l+2) :
    slope l = (4+4*l^2+7*l)/(l^2+l) := by
  have h₀ : l ≠ 0 := by linarith
  have h₁ : 1+l ≠ 0 := by linarith
  have ha : l * (3+4*l+2*l^2) = 4+4*l^2+7*l := by linear_combination 2*he
  have hb : l^2+l = l*(1+l) := by ring
  rw [slope, hb, ← ha]
  field_simp

lemma slope_range {l : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000) :
    5899/1000 < slope l ∧ slope l < 5900/1000 := by
  have he : 0 < 1+l := by linarith
  have hL := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ l+176929/100000 by linarith)
  have hU := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 176930/100000+l by linarith)
  rw [slope, lt_div_iff₀ he, div_lt_iff₀ he]
  constructor <;> nlinarith only [hlo, hhi, hL, hU]

lemma block_recur (n : ℕ) :
    block (n+3) a = block (n+1) a ++ block n a ++ block n a ++ block (n+1) a := by
  simp [block, rule, List.append_assoc]

noncomputable def defect (m : ℝ) (w : List Bool) : ℝ :=
  (w.length : ℝ) - m * (w.count true : ℝ)

lemma defect_append (m : ℝ) (u v : List Bool) :
    defect m (u ++ v) = defect m u + defect m v := by
  simp only [defect, List.length_append, List.count_append, Nat.cast_add]
  ring

noncomputable def mass (n : ℕ) : ℝ := (block n a).length

noncomputable def err (l : ℝ) (n : ℕ) : ℝ := defect (slope l) (block n a)

lemma mass_recur (n : ℕ) : mass (n+3) = 2*mass (n+1) + 2*mass n := by
  simp only [mass, block_recur, List.length_append, Nat.cast_add]
  ring

lemma err_recur (l : ℝ) (n : ℕ) : err l (n+3) = 2*err l (n+1) + 2*err l n := by
  simp only [err, block_recur, defect_append]
  ring

lemma err_quad {l : ℝ} (hl : 1 < l) (he : l^3 = 2*l+2) (n : ℕ) :
    err l (n+2) + l*err l (n+1) + (l^2-2)*err l n = 0 := by
  induction n with
  | zero =>
    norm_num [err, defect, block, rule, code]
    have h : (1+l)*slope l = 3+4*l+2*l^2 := by
      rw [slope]
      field_simp
    linarith
  | succ n ih =>
    have hf : l*(l^2-2) = 2 := by linear_combination he
    change err l (n+3) + l*err l (n+2) + (l^2-2)*err l (n+1) = 0
    linear_combination err_recur l n + l*ih - err l n*hf

lemma err_four {l : ℝ} (hl : 1 < l) (he : l^3 = 2*l+2) (n : ℕ) :
    err l (n+4) = (2-2*l)*err l (n+1) - 2*(l^2-2)*err l n := by
  have hr := err_recur l (n+1)
  change err l (n+4) = 2*err l (n+2) + 2*err l (n+1) at hr
  linear_combination hr + 2*err_quad hl he n

lemma err_growth {l : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (n : ℕ) :
    |err l n| ≤ 100*(3/2 : ℝ)^n := by
  have hl : 1 < l := by linarith
  have hm := slope_range hlo hhi
  have hL := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ l+176929/100000 by linarith)
  have hU := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 176930/100000+l by linarith)
  have h₁ : |2-2*l| ≤ 8/5 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h₂ : |2*(l^2-2)| ≤ 12/5 := by
    rw [abs_le]
    constructor <;> nlinarith only [hL, hU]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [err, defect, block, rule, code, abs_le] <;>
        constructor <;> linarith [hm.1, hm.2]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
      calc
        |err l (k+4)| ≤ |2-2*l| * |err l (k+1)| + |2*(l^2-2)| * |err l k| := by
          rw [err_four hl he, ← abs_mul, ← abs_mul]
          exact abs_sub _ _
        _ ≤ (8/5)*(100*(3/2 : ℝ)^(k+1)) + (12/5)*(100*(3/2 : ℝ)^k) := by
          exact add_le_add
            (mul_le_mul h₁ (ih (k+1) (by omega)) (abs_nonneg _) (by norm_num))
            (mul_le_mul h₂ (ih k (by omega)) (abs_nonneg _) (by norm_num))
        _ ≤ 100*(3/2 : ℝ)^(k+4) := by
          rw [pow_add _ k 1, pow_add _ k 4]
          norm_num
          nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) k]

lemma mass_growth (n : ℕ) : (8/5 : ℝ)^n ≤ mass n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> norm_num [mass, block, rule, code]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
      rw [mass_recur]
      calc
        (8/5 : ℝ)^(k+3) ≤ 2*(8/5 : ℝ)^(k+1) + 2*(8/5 : ℝ)^k := by
          rw [pow_add _ k 3, pow_add _ k 1]
          norm_num
          nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8/5) k]
        _ ≤ 2*mass (k+1) + 2*mass k := by
          gcongr
          · exact ih (k+1) (by omega)
          · exact ih k (by omega)

lemma small_blocks {l δ : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x, |defect (slope l) (block (2*K) x)| ≤ δ * (block (2*K) x).length := by
  have ht : Filter.Tendsto (fun n : ℕ => (15/16 : ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (δ/100) (by positivity)
  have hs (n : ℕ) (hn : N ≤ n) : |err l n| ≤ δ * mass n := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    calc
      |err l n| ≤ 100*(3/2 : ℝ)^n := err_growth hlo hhi he n
      _ = (100*(15/16 : ℝ)^n)*(8/5 : ℝ)^n := by
        rw [mul_assoc, ← mul_pow]
        norm_num
      _ ≤ δ * mass n :=
        mul_le_mul (by linarith) (mass_growth n) (by positivity) hδ.le
  refine ⟨N, ?_⟩
  intro x
  cases x
  · exact hs _ (by omega)
  · rw [block_b]
    exact hs _ (by omega)
  · rw [block_c]
    exact hs _ (by omega)

lemma abs_defect (m : ℝ) (w : List Bool) :
    |defect m w| ≤ (1 + |m|) * (w.length : ℝ) := by
  have hc : (w.count true : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  unfold defect
  calc
    |(w.length : ℝ) - m * (w.count true : ℝ)| ≤
        |(w.length : ℝ)| + |m * (w.count true : ℝ)| := abs_sub _ _
    _ = (w.length : ℝ) + |m| * (w.count true : ℝ) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (w.length : ℝ) by positivity),
        abs_of_nonneg (show 0 ≤ (w.count true : ℝ) by positivity)]
    _ ≤ (1 + |m|) * (w.length : ℝ) := by
      rw [add_mul, one_mul]
      linarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg m)]

lemma defect_initial (m δ C : ℝ) (k : ℕ) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hsmall : ∀ x, |defect m (block k x)| ≤ δ * (block k x).length)
    (hcap : ∀ x, (1 + |m|) * ((block k x).length : ℝ) ≤ C)
    (xs : List Tile) (u : List Bool) (h : u <+: xs.flatMap (block k)) :
    |defect m u| ≤ δ * (u.length : ℝ) + C := by
  induction xs generalizing u with
  | nil =>
    obtain ⟨v, hv⟩ := h
    simp at hv
    simpa [hv.1, defect] using hC
  | cons x xs ih =>
    obtain ⟨v, hv⟩ := h
    rw [List.flatMap_cons] at hv
    rcases List.append_eq_append_iff.mp hv with ⟨t, he, _⟩ | ⟨t, rfl, ht⟩
    · have hp : u <+: block k x := ⟨t, he.symm⟩
      have hlen : (u.length : ℝ) ≤ (block k x).length := by exact_mod_cast hp.length_le
      calc
        |defect m u| ≤ (1 + |m|) * (u.length : ℝ) := abs_defect m u
        _ ≤ (1 + |m|) * ((block k x).length : ℝ) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        _ ≤ C := hcap x
        _ ≤ δ * (u.length : ℝ) + C := by
          exact le_add_of_nonneg_left (by positivity)
    · have hpre : t <+: xs.flatMap (block k) := ⟨v, ht.symm⟩
      calc
        |defect m (block k x ++ t)| ≤ |defect m (block k x)| + |defect m t| := by
          rw [defect_append]
          exact abs_add_le _ _
        _ ≤ δ * (block k x).length + (δ * t.length + C) :=
          add_le_add (hsmall x) (ih t hpre)
        _ = δ * ((block k x ++ t).length : ℝ) + C := by
          simp only [List.length_append, Nat.cast_add]
          ring

lemma bit_counts (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

lemma either_defect (m : ℝ) (hm : 2 ≤ m) (bit : Bool) (w : List Bool) :
    |(w.length : ℝ) - (if bit then m else m/(m-1))*(w.count bit : ℝ)| ≤ |defect m w| := by
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    have hc : (w.count false : ℝ) + (w.count true : ℝ) = w.length := by
      exact_mod_cast bit_counts w
    have hm₁ : 0 < m-1 := by linarith
    have hdiv : (m-1)*(m/(m-1)) = m := by field_simp
    let z : ℝ := (w.length : ℝ) - m/(m-1)*(w.count false : ℝ)
    have he : (m-1)*z = -defect m w := by
      dsimp only [z]
      rw [mul_sub, ← mul_assoc, hdiv, defect]
      linear_combination -m*hc
    change |z| ≤ _
    calc
      |z| ≤ (m-1)*|z| := by nlinarith [mul_nonneg (show 0 ≤ m-2 by linarith) (abs_nonneg z)]
      _ = |(m-1)*z| := by rw [abs_mul, abs_of_pos hm₁]
      _ = |defect m w| := by rw [he, abs_neg]
  · rfl

lemma uniform_error {l δ : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (odd bit : Bool) (n : ℕ), 0 < n →
      |(position odd bit n : ℝ) - (if bit then slope l else slope l/(slope l-1))*(n : ℝ)| ≤
        δ * (position odd bit n : ℝ) + C := by
  obtain ⟨K,hK⟩ := small_blocks hlo hhi he hδ
  let S : ℝ := (block (2*K) a).length + (block (2*K) b).length + (block (2*K) c).length
  let C : ℝ := (1 + |slope l|)*S
  have hC : 0 ≤ C := by dsimp [C, S]; positivity
  have hs (x : Tile) : (1 + |slope l|)*((block (2*K) x).length : ℝ) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases x <;> dsimp [S] <;> linarith [
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) a).length),
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) b).length),
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) c).length)]
  refine ⟨C, hC, ?_⟩
  intro odd bit n hn
  obtain ⟨k,u,v,hk,hcount,hpos⟩ := position_occurs odd bit hn
  obtain ⟨tail,ht⟩ := stage_mono odd (show k ≤ K+k by omega)
  obtain ⟨xs,hx⟩ := stage_decompose odd K k
  have hpre : u ++ [bit] <+: (seed odd :: xs).flatMap (block (2*K)) := by
    refine ⟨v ++ tail, ?_⟩
    rw [List.flatMap_cons, ← hx, ← ht, hk]
    simp [List.append_assoc]
  have hbound := defect_initial (slope l) δ C (2*K) hδ.le hC hK hs _ _ hpre
  have hm : 2 ≤ slope l := by have := (slope_range hlo hhi).1; linarith
  have hbit := (either_defect (slope l) hm bit (u ++ [bit])).trans hbound
  rw [hpos, hcount]
  simpa [List.length_append, List.count_append] using hbit

lemma ratio_at_most_six (odd bit : Bool) (n : ℕ) (hn : 3 ≤ n) :
    ratio odd bit n ≤ 6 := by
  cases odd <;> cases bit
  · exact (even_zero_bounds n (by omega)).2.trans (by norm_num)
  · exact (even_one_bounds n (by omega)).2.trans (by norm_num)
  · exact (odd_zero_bounds n (by omega)).2.trans (by norm_num)
  · exact (odd_one_bounds n hn).2

lemma ratio_limit {l : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (odd bit : Bool) :
    Filter.Tendsto (ratio odd bit) Filter.atTop
      (nhds (if bit then slope l else slope l/(slope l-1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C,hC,h⟩ := uniform_error hlo hhi he (show 0 < ε/12 by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hn₃ : 3 ≤ n := (le_max_right N 3).trans hn
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 3).trans hn
  have hc : C < (ε/2)*(n : ℝ) := by
    have hd := (div_lt_iff₀ hε).mp (hN.trans_le hnN)
    nlinarith only [hd]
  have hp : (position odd bit n : ℝ) ≤ 6*(n : ℝ) := by
    have hr := ratio_at_most_six odd bit n hn₃
    exact (div_le_iff₀ hnR).mp hr
  let r : ℝ := if bit then slope l else slope l/(slope l-1)
  have ha : (position odd bit n : ℝ)/(n : ℝ) - r =
      ((position odd bit n : ℝ) - r*(n : ℝ))/(n : ℝ) := by field_simp
  change dist (ratio odd bit n) r < ε
  rw [Real.dist_eq, ratio, ha, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
  have hprod := mul_le_mul_of_nonneg_left hp (show 0 ≤ ε/12 by positivity)
  have hb := h odd bit n hn₀
  change |(position odd bit n : ℝ) - r*(n : ℝ)| ≤ ε/12*(position odd bit n : ℝ) + C at hb
  nlinarith only [hc, hprod, hb]

end Proof_S_oeis_a287519

open Proof_S_oeis_a287519 OMA.S_oeis_a287519 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287519.main := by
  obtain ⟨l, hlo, hhi, he⟩ := root_exists
  obtain ⟨hm₁, hm₂⟩ := slope_range hlo hhi
  have hd : 0 < slope l - 1 := by linarith
  refine ⟨slope l / (slope l - 1), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith
  · simpa using ratio_limit hlo hhi he true false
  · intro n hn
    obtain ⟨ha, hb⟩ := odd_zero_bounds n hn
    have hz1 : slope l / (slope l - 1) ≤ 1.21 := by rw [div_le_iff₀ hd]; linarith
    have hz0 : 1.20 ≤ slope l / (slope l - 1) := by rw [le_div_iff₀ hd]; linarith
    constructor <;> linarith
