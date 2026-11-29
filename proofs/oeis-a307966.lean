import OMAStatements.S_oeis_a307966
import Mathlib

namespace OMA.S_oeis_a307966

open PowerSeries in
section
end

def nest : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, N, _, w => if N = 0 then w [] else 0
  | m+1, N, c, w => ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l))

lemma nest_zero (N c : ℕ) (w : List ℕ → ℤ) : nest 0 N c w = if N = 0 then w [] else 0 := rfl
lemma nest_succ (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_cong : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    (∀ l : List ℕ, l.length = m → l.sum = N → (∀ x ∈ l, c ≤ x) → w l = w' l) →
    nest m N c w = nest m N c w'
  | 0, N, c, w, w', h => by
    unfold nest
    by_cases hN : N = 0
    · simp only [hN, if_true]; exact h [] rfl (by simp [hN]) (by simp)
    · simp [hN]
  | m+1, N, c, w, w', h => by
    unfold nest
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Icc] at hx
    apply nest_cong
    intro l hl hs hge
    apply h
    · simp [hl]
    · have : x ≤ N := le_trans hx.2 (Nat.div_le_self _ _)
      simp [hs]; omega
    · intro y hy
      simp at hy
      rcases hy with rfl | hy
      · exact hx.1
      · exact le_trans hx.1 (hge y hy)

lemma nest_add : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    nest m N c (fun l => w l + w' l) = nest m N c w + nest m N c w'
  | 0, N, c, w, w' => by unfold nest; split_ifs <;> simp
  | m+1, N, c, w, w' => by
    unfold nest
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_add m _ _ _ _

lemma nest_smul : ∀ (m N c : ℕ) (r : ℤ) (w : List ℕ → ℤ),
    nest m N c (fun l => r * w l) = r * nest m N c w
  | 0, N, c, r, w => by unfold nest; split_ifs <;> simp
  | m+1, N, c, r, w => by
    unfold nest
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_smul m _ _ _ _

lemma nest_sub (m N c : ℕ) (w w' : List ℕ → ℤ) :
    nest m N c (fun l => w l - w' l) = nest m N c w - nest m N c w' := by
  have e : (fun l => w l - w' l) = fun l => w l + (-1) * w' l := by funext l; ring
  rw [e, nest_add, nest_smul]; ring

lemma nest_vanish : ∀ (m N c : ℕ) (w : List ℕ → ℤ), 1 ≤ c → N < m → nest m N c w = 0
  | 0, N, c, w, _, h => by omega
  | m+1, N, c, w, hc, h => by
    unfold nest
    have : N / (m+1) = 0 := Nat.div_eq_of_lt h
    rw [this]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega

lemma nest_split (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = nest (m+1) N (c+1) w +
      (if c ≤ N / (m+1) then nest m (N - c) c (fun l => w (c :: l)) else 0) := by
  by_cases h : c ≤ N / (m+1)
  · have e : Finset.Icc c (N / (m+1)) = insert c (Finset.Icc (c+1) (N / (m+1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [nest_succ, nest_succ m N (c+1), e, Finset.sum_insert (by simp)]
    simp only [h, if_true]; ring
  · have e1 : Finset.Icc c (N / (m+1)) = ∅ := by ext x; simp; omega
    have e2 : Finset.Icc (c+1) (N / (m+1)) = ∅ := by ext x; simp; omega
    rw [nest_succ, nest_succ m N (c+1), e1, e2]; simp [h]

lemma sum_Icc_shift (c b : ℕ) (hb : 1 ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc (c+1) b, f x = ∑ y ∈ Finset.Icc c (b-1), f (y+1) := by
  apply Finset.sum_nbij' (fun x => x - 1) (fun y => y + 1)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro y hy; simp
  · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega

lemma nest_shift : ∀ (m N c : ℕ) (w : List ℕ → ℤ),
    nest (m+1) N (c+1) w =
      (if m+1 ≤ N then nest (m+1) (N - (m+1)) c (fun l => w (l.map Nat.succ)) else 0)
  | m, N, c, w => by
    by_cases hN : m + 1 ≤ N
    · simp only [hN, if_true]
      have hb : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hb2 : (N - (m+1)) / (m+1) = N / (m+1) - 1 := by
        have : N = (N - (m+1)) + (m+1) := by omega
        conv_rhs => rw [this]
        rw [Nat.add_div_right _ (by omega)]; simp
      rw [nest_succ, nest_succ, sum_Icc_shift _ _ hb, hb2]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hy2 : (y+1) * (m+1) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
      cases m with
      | zero =>
        simp only [nest_zero]
        have : N - (y+1) = 0 ↔ N - 1 - y = 0 := by omega
        simp only [this]
        simp
      | succ m' =>
        rw [nest_shift m' (N - (y+1)) y]
        have h0 : y + 1 + (m'+1) ≤ N := by nlinarith
        have h1 : m' + 1 ≤ N - (y+1) := by omega
        simp only [h1, if_true]
        have e : N - (y+1) - (m'+1) = N - (m'+1+1) - y := by omega
        rw [e]
        apply nest_cong
        intro l _ _ _
        simp
    · have : N / (m+1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hN, if_false]
      rw [nest_succ, this]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Icc] at hx
      omega

lemma nest_step (m N : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N 1 w = if m+1 ≤ N then
      nest (m+1) (N - (m+1)) 1 (fun l => w (l.map Nat.succ)) + nest m (N - 1) 1 (fun l => w (1 :: l))
      else 0 := by
  rw [nest_split, nest_shift]
  by_cases h : m + 1 ≤ N
  · have h2 : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    simp [h, h2]
  · have h2 : ¬ 1 ≤ N / (m+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    simp [h, h2]

lemma nest_one (N c : ℕ) (w : List ℕ → ℤ) : nest 1 N c w = if c ≤ N then w [N] else 0 := by
  rw [nest_succ]
  simp only [Nat.div_one, nest_zero]
  by_cases h : c ≤ N
  · rw [Finset.sum_eq_single N]
    · simp [h]
    · intro b hb hne
      have : N - b ≠ 0 := by simp at hb; omega
      simp [this]
    · intro hN; simp at hN; omega
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      simp at hx; omega

lemma nest_succ2 (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+2) N c w = ∑ x ∈ Finset.Icc c (N / (m+2)), nest (m+1) (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_const (m N c : ℕ) (r : ℤ) : nest m N c (fun _ => r) = r * nest m N c (fun _ => 1) := by
  have := nest_smul m N c r (fun _ => 1)
  simpa using this

def wO (l : List ℕ) : ℤ := (l.map (fun x => ((x % 2 : ℕ) : ℤ))).sum
def wMin (l : List ℕ) : ℤ := ((l.headD 0 : ℕ) : ℤ)
def wK (l : List ℕ) : ℤ := ((l.getD 1 0 : ℕ) : ℤ)
def wKO (l : List ℕ) : ℤ := (((l.getD 1 0) % 2 : ℕ) : ℤ)
def wSO (l : List ℕ) : ℤ := (((l.headD 0) % 2 : ℕ) : ℤ)
def wT (l : List ℕ) : ℤ := ((l.sum : ℕ) : ℤ)

def sP (m N : ℕ) : ℤ := nest m N 1 (fun _ => 1)
def sO (m N : ℕ) : ℤ := nest m N 1 wO
def sS (m N : ℕ) : ℤ := nest m N 1 wMin
def sK (m N : ℕ) : ℤ := nest m N 1 wK
def sKO (m N : ℕ) : ℤ := nest m N 1 wKO
def sSO (m N : ℕ) : ℤ := nest m N 1 wSO
def sT (m N : ℕ) : ℤ := nest m N 1 wT

lemma sP_vanish (m N : ℕ) (h : N < m) : sP m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sO_vanish (m N : ℕ) (h : N < m) : sO m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sS_vanish (m N : ℕ) (h : N < m) : sS m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sK_vanish (m N : ℕ) (h : N < m) : sK m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sKO_vanish (m N : ℕ) (h : N < m) : sKO m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sSO_vanish (m N : ℕ) (h : N < m) : sSO m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sT_vanish (m N : ℕ) (h : N < m) : sT m N = 0 := nest_vanish m N 1 _ le_rfl h

lemma wO_map_succ (l : List ℕ) : wO (l.map Nat.succ) = (l.length : ℤ) - wO l := by
  induction l with
  | nil => simp [wO]
  | cons x l ih =>
    simp only [wO, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    have : ((Nat.succ x % 2 : ℕ) : ℤ) = 1 - ((x % 2 : ℕ) : ℤ) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
    rw [this]; push_cast; ring

lemma wT_map_succ (l : List ℕ) : wT (l.map Nat.succ) = wT l + (l.length : ℤ) := by
  induction l with
  | nil => simp [wT]
  | cons x l ih =>
    simp only [wT, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

lemma wO_cons (x : ℕ) (l : List ℕ) : wO (x :: l) = ((x % 2 : ℕ) : ℤ) + wO l := by
  simp [wO]

lemma sP_succ (m N : ℕ) : sP (m+1) N =
    if m+1 ≤ N then sP (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sP; rw [nest_step]

lemma sO_succ (m N : ℕ) : sO (m+1) N =
    if m+1 ≤ N then ((m:ℤ)+1) * sP (m+1) (N-(m+1)) - sO (m+1) (N-(m+1)) + sP m (N-1) + sO m (N-1)
    else 0 := by
  unfold sO; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wO (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => ((m:ℤ)+1) * 1 - wO l) := by
      apply nest_cong; intro l hl _ _
      rw [wO_map_succ, hl]; push_cast; ring
    have e2 : nest m (N-1) 1 (fun l => wO (1 :: l)) = nest m (N-1) 1 (fun l => 1 + wO l) := by
      apply nest_cong; intro l _ _ _
      rw [wO_cons]; simp
    rw [e1, e2, nest_sub, nest_add, nest_const]
    unfold sP; simp only [mul_one]; ring
  · rfl

lemma sS_succ (m N : ℕ) : sS (m+1) N =
    if m+1 ≤ N then sS (m+1) (N-(m+1)) + sP (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sS; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wMin (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => wMin l + 1) := by
      apply nest_cong; intro l hl _ _
      cases l with
      | nil => simp at hl
      | cons x l => simp [wMin]
    have e2 : nest m (N-1) 1 (fun l => wMin (1 :: l)) = nest m (N-1) 1 (fun _ => 1) := by
      apply nest_cong; intro l _ _ _
      simp [wMin]
    rw [e1, e2, nest_add]
    unfold sP; ring
  · rfl

lemma sSO_succ (m N : ℕ) : sSO (m+1) N =
    if m+1 ≤ N then sP (m+1) (N-(m+1)) - sSO (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sSO; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wSO (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => 1 - wSO l) := by
      apply nest_cong; intro l hl _ _
      cases l with
      | nil => simp at hl
      | cons x l =>
        simp only [wSO, List.map_cons, List.headD_cons]
        rcases Nat.mod_two_eq_zero_or_one x with h | h
        · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
        · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
    have e2 : nest m (N-1) 1 (fun l => wSO (1 :: l)) = nest m (N-1) 1 (fun _ => 1) := by
      apply nest_cong; intro l _ _ _
      simp [wSO]
    rw [e1, e2, nest_sub]
    unfold sP; ring
  · rfl

lemma sK_succ (m N : ℕ) : sK (m+2) N =
    if m+2 ≤ N then sK (m+2) (N-(m+2)) + sP (m+2) (N-(m+2)) + sS (m+1) (N-1) else 0 := by
  unfold sK; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+2) (N-(m+2)) 1 (fun l => wK (l.map Nat.succ)) =
        nest (m+2) (N-(m+2)) 1 (fun l => wK l + 1) := by
      apply nest_cong; intro l hl _ _
      match l, hl with
      | x :: y :: l, _ => simp [wK]
    have e2 : nest (m+1) (N-1) 1 (fun l => wK (1 :: l)) = nest (m+1) (N-1) 1 wMin := by
      apply nest_cong; intro l _ _ _
      cases l <;> simp [wK, wMin]
    rw [e1, e2, nest_add]
    unfold sP sS; ring
  · rfl

lemma sKO_succ (m N : ℕ) : sKO (m+2) N =
    if m+2 ≤ N then sP (m+2) (N-(m+2)) - sKO (m+2) (N-(m+2)) + sSO (m+1) (N-1) else 0 := by
  unfold sKO; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+2) (N-(m+2)) 1 (fun l => wKO (l.map Nat.succ)) =
        nest (m+2) (N-(m+2)) 1 (fun l => 1 - wKO l) := by
      apply nest_cong; intro l hl _ _
      match l, hl with
      | x :: y :: l, _ =>
        simp only [wKO, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
        rcases Nat.mod_two_eq_zero_or_one y with h | h
        · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
        · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
    have e2 : nest (m+1) (N-1) 1 (fun l => wKO (1 :: l)) = nest (m+1) (N-1) 1 wSO := by
      apply nest_cong; intro l _ _ _
      cases l <;> simp [wKO, wSO]
    rw [e1, e2, nest_sub]
    unfold sP sSO; ring
  · rfl

lemma sT_succ (m N : ℕ) : sT (m+1) N =
    if m+1 ≤ N then sT (m+1) (N-(m+1)) + ((m:ℤ)+1) * sP (m+1) (N-(m+1)) + sT m (N-1) + sP m (N-1)
    else 0 := by
  unfold sT; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wT (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => wT l + ((m:ℤ)+1) * 1) := by
      apply nest_cong; intro l hl _ _
      rw [wT_map_succ, hl]; push_cast; ring
    have e2 : nest m (N-1) 1 (fun l => wT (1 :: l)) = nest m (N-1) 1 (fun l => 1 + wT l) := by
      apply nest_cong; intro l _ _ _
      simp [wT]
    rw [e1, e2, nest_add, nest_add, nest_const]
    unfold sP; simp only [mul_one]; ring
  · rfl

open PowerSeries

lemma ps_step (F H G : ℕ → ℤ) (m : ℕ) (hG : ∀ N, N < m → G N = 0)
    (h : ∀ N, F N = if m+1 ≤ N then H (N-(m+1)) + G (N-1) else 0) :
    mk F = X^(m+1) * mk H + X * mk G := by
  ext N
  rw [coeff_mk, map_add, coeff_X_pow_mul', coeff_mk, h N]
  rcases N with _ | N
  · simp
  · rw [coeff_succ_X_mul, coeff_mk]
    by_cases hN : m + 1 ≤ N + 1
    · simp [hN]
    · simp only [hN, if_false, zero_add]
      rw [hG N (by omega)]

lemma mk_add (u v : ℕ → ℤ) : mk (fun n => u n + v n) = mk u + mk v := by
  ext n; simp [coeff_mk]

lemma mk_sub (u v : ℕ → ℤ) : mk (fun n => u n - v n) = mk u - mk v := by
  ext n; simp [coeff_mk]

lemma coeff_zmul (c : ℤ) (φ : ℤ⟦X⟧) (n : ℕ) : coeff n ((c : ℤ⟦X⟧) * φ) = c * coeff n φ := by
  rw [← map_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul]; simp

lemma mk_zmul (c : ℤ) (u : ℕ → ℤ) : mk (fun n => c * u n) = (c : ℤ⟦X⟧) * mk u := by
  ext n; rw [coeff_zmul]; simp [coeff_mk]

lemma ps_ne_zero (D : ℤ⟦X⟧) (h : constantCoeff D = 1) : D ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma mkP0 : mk (sP 0) = 1 := by
  ext n; simp only [coeff_mk, sP, nest_zero, coeff_one]

lemma mkZ0 (w : List ℕ → ℤ) (hw : w [] = 0) : mk (fun N => nest 0 N 1 w) = 0 := by
  ext n; simp only [coeff_mk, nest_zero, map_zero]
  by_cases h : n = 0 <;> simp [h, hw]

lemma mkO0 : mk (sO 0) = 0 := mkZ0 wO (by simp [wO])
lemma mkS0 : mk (sS 0) = 0 := mkZ0 wMin (by simp [wMin])
lemma mkSO0 : mk (sSO 0) = 0 := mkZ0 wSO (by simp [wSO])
lemma mkT0 : mk (sT 0) = 0 := mkZ0 wT (by simp [wT])


def lat : List ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | [], N, w => if N = 0 then w [] else 0
  | c :: cs, N, w => ∑ y ∈ Finset.range (N / c + 1), lat cs (N - c * y) (fun l => w (y :: l))

def inc : List ℕ → List ℕ
  | [] => []
  | y :: l => (y + 1) :: l

lemma lat_nil (N : ℕ) (w : List ℕ → ℤ) : lat [] N w = if N = 0 then w [] else 0 := rfl
lemma lat_cons (c : ℕ) (cs : List ℕ) (N : ℕ) (w : List ℕ → ℤ) :
    lat (c :: cs) N w = ∑ y ∈ Finset.range (N / c + 1), lat cs (N - c * y) (fun l => w (y :: l)) := rfl

lemma lat_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) (w : List ℕ → ℤ) :
    lat (c :: cs) N w = lat cs N (fun l => w (0 :: l)) +
      (if c ≤ N then lat (c :: cs) (N - c) (fun l => w (inc l)) else 0) := by
  rw [lat_cons, Finset.sum_range_succ' _ (N / c)]
  by_cases h : c ≤ N
  · have hb : 1 ≤ N / c := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hb2 : (N - c) / c = N / c - 1 := by
      have : N = (N - c) + c := by omega
      conv_rhs => rw [this]
      rw [Nat.add_div_right _ (by omega)]; simp
    simp only [h, if_true]
    rw [lat_cons, hb2]
    have e : N / c - 1 + 1 = N / c := by omega
    rw [e, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Finset.mem_range] at hy
    have : N - c * (y + 1) = N - c - c * y := by rw [Nat.mul_succ]; omega
    rw [this]
    rfl
  · have : N / c = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]

def wi (i : ℕ) (l : List ℕ) : ℤ := ((l.getD i 0 : ℕ) : ℤ)
def lc (cs : List ℕ) (N : ℕ) : ℤ := lat cs N (fun _ => 1)
def lw (i : ℕ) (cs : List ℕ) (N : ℕ) : ℤ := lat cs N (wi i)

lemma lc_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) :
    lc (c :: cs) N = lc cs N + (if c ≤ N then lc (c :: cs) (N - c) else 0) := by
  unfold lc; rw [lat_peel c hc]

lemma lat_cong : ∀ (cs : List ℕ) (N : ℕ) (w w' : List ℕ → ℤ),
    (∀ l : List ℕ, l.length = cs.length → w l = w' l) → lat cs N w = lat cs N w'
  | [], N, w, w', h => by
    rw [lat_nil, lat_nil]; split_ifs
    · exact h [] rfl
    · rfl
  | c :: cs, N, w, w', h => by
    rw [lat_cons, lat_cons]
    apply Finset.sum_congr rfl
    intro y _
    apply lat_cong
    intro l hl
    apply h
    simp [hl]

lemma lat_add : ∀ (cs : List ℕ) (N : ℕ) (w w' : List ℕ → ℤ),
    lat cs N (fun l => w l + w' l) = lat cs N w + lat cs N w'
  | [], N, w, w' => by rw [lat_nil, lat_nil, lat_nil]; split_ifs <;> simp
  | c :: cs, N, w, w' => by
    rw [lat_cons, lat_cons, lat_cons, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    exact lat_add cs _ _ _

lemma lat_zero : ∀ (cs : List ℕ) (N : ℕ), lat cs N (fun _ => 0) = 0
  | [], N => by rw [lat_nil]; split_ifs <;> rfl
  | c :: cs, N => by
    rw [lat_cons]
    apply Finset.sum_eq_zero
    intro y _
    exact lat_zero cs _

lemma lw0_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (N : ℕ) :
    lw 0 (c :: cs) N = (if c ≤ N then lw 0 (c :: cs) (N - c) + lc (c :: cs) (N - c) else 0) := by
  unfold lw lc
  rw [lat_peel c hc]
  have e0 : lat cs N (fun l => wi 0 (0 :: l)) = 0 := by
    rw [← lat_zero cs N]; apply lat_cong; intro l _; simp [wi]
  rw [e0, zero_add]
  split_ifs with h
  · have e1 : lat (c :: cs) (N - c) (fun l => wi 0 (inc l)) =
        lat (c :: cs) (N - c) (fun l => wi 0 l + 1) := by
      apply lat_cong; intro l hl
      match l, hl with
      | y :: t, _ => simp [wi, inc]
    rw [e1, lat_add]
  · rfl

lemma lwS_peel (c : ℕ) (hc : 1 ≤ c) (cs : List ℕ) (i N : ℕ) :
    lw (i+1) (c :: cs) N = lw i cs N + (if c ≤ N then lw (i+1) (c :: cs) (N - c) else 0) := by
  unfold lw
  rw [lat_peel c hc]
  have e0 : lat cs N (fun l => wi (i+1) (0 :: l)) = lat cs N (wi i) := by
    apply lat_cong; intro l _; simp [wi]
  rw [e0]
  congr 2

lemma ps_peel (F G H : ℕ → ℤ) (c : ℕ) (h : ∀ N, F N = G N + if c ≤ N then H (N - c) else 0) :
    PowerSeries.mk F = PowerSeries.mk G + PowerSeries.X ^ c * PowerSeries.mk H := by
  ext N
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_mk, h N]
  try (split_ifs <;> simp)

lemma lat_smul : ∀ (cs : List ℕ) (N : ℕ) (r : ℤ) (w : List ℕ → ℤ),
    lat cs N (fun l => r * w l) = r * lat cs N w
  | [], N, r, w => by rw [lat_nil, lat_nil]; split_ifs <;> simp
  | c :: cs, N, r, w => by
    rw [lat_cons, lat_cons, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact lat_smul cs _ r _

lemma lat_lin (cs : List ℕ) (N : ℕ) (α β γ δ : ℤ) :
    lat cs N (fun l => α * wi 0 l + β * wi 1 l + γ * wi 2 l + δ * 1) =
      α * lw 0 cs N + β * lw 1 cs N + γ * lw 2 cs N + δ * lc cs N := by
  rw [lat_add, lat_add, lat_add, lat_smul, lat_smul, lat_smul, lat_smul]
  rfl

lemma mkZ : mk (fun _ : ℕ => (0:ℤ)) = 0 := by ext n; simp [coeff_mk]

lemma mkLc0 : mk (lc []) = 1 := by
  ext n; simp only [coeff_mk, lc, lat_nil, coeff_one]

lemma mkLw0 (i : ℕ) : mk (lw i []) = 0 := by
  ext n; simp only [coeff_mk, lw, lat_nil, map_zero]
  by_cases h : n = 0 <;> simp [h, wi]

def tri (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (n / 3), ∑ i ∈ (Finset.Icc k ((n - k) / 2)).filter (fun i => n - i - k < i + k),
    g k i (n - i - k)

lemma tri_eq (N : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    tri (N + 3) g = lat [4, 3, 2] N (fun l => g (l.getD 0 0 + l.getD 1 0 + 1)
      (l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + 1) (2 * l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + 1)) := by
  unfold tri
  simp only [lat_cons, lat_nil]
  rw [Finset.sum_sigma']
  simp only [Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => (⟨N+3-2*x.2-x.1, ⟨x.1 - 1 - (N+3-2*x.2-x.1), x.2 - x.1⟩⟩ : (_ : ℕ) × (_ : ℕ) × ℕ))
    (fun y _ => (⟨y.1+y.2.1+1, y.1+y.2.1+y.2.2+1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨e, f, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨e, f, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨k, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have h1 : k = (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + 1 := by omega
    have h2 : i = (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + (i - k) + 1 := by omega
    have h3 : N + 3 - i - k = 2 * (N + 3 - 2 * i - k) + (k - 1 - (N + 3 - 2 * i - k)) + (i - k) + 1 := by omega
    rw [← h1, ← h2, ← h3]
lemma rel_c_2 : mk (lc [2]) = mk (lc []) + X^2 * mk (lc [2]) := ps_peel _ _ _ 2 (fun N => lc_peel 2 (by norm_num) [] N)

lemma rel_c_3_2 : mk (lc [3, 2]) = mk (lc [2]) + X^3 * mk (lc [3, 2]) := ps_peel _ _ _ 3 (fun N => lc_peel 3 (by norm_num) [2] N)

lemma rel_c_4_3_2 : mk (lc [4, 3, 2]) = mk (lc [3, 2]) + X^4 * mk (lc [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lc_peel 4 (by norm_num) [3, 2] N)

lemma rel_w0_4_3_2 : mk (lw 0 [4, 3, 2]) = X^4 * (mk (lw 0 [4, 3, 2]) + mk (lc [4, 3, 2])) := by
  have h := ps_peel (lw 0 [4, 3, 2]) (fun _ => 0) (fun N => lw 0 [4, 3, 2] N + lc [4, 3, 2] N) 4 (fun N => by rw [lw0_peel 4 (by norm_num) [3, 2] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w0_3_2 : mk (lw 0 [3, 2]) = X^3 * (mk (lw 0 [3, 2]) + mk (lc [3, 2])) := by
  have h := ps_peel (lw 0 [3, 2]) (fun _ => 0) (fun N => lw 0 [3, 2] N + lc [3, 2] N) 3 (fun N => by rw [lw0_peel 3 (by norm_num) [2] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w1_4_3_2 : mk (lw 1 [4, 3, 2]) = mk (lw 0 [3, 2]) + X^4 * mk (lw 1 [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lwS_peel 4 (by norm_num) [3, 2] 0 N)

lemma rel_w0_2 : mk (lw 0 [2]) = X^2 * (mk (lw 0 [2]) + mk (lc [2])) := by
  have h := ps_peel (lw 0 [2]) (fun _ => 0) (fun N => lw 0 [2] N + lc [2] N) 2 (fun N => by rw [lw0_peel 2 (by norm_num) [] N]; simp)
  rw [mk_add, mkZ] at h
  simpa using h

lemma rel_w1_3_2 : mk (lw 1 [3, 2]) = mk (lw 0 [2]) + X^3 * mk (lw 1 [3, 2]) := ps_peel _ _ _ 3 (fun N => lwS_peel 3 (by norm_num) [2] 0 N)

lemma rel_w2_4_3_2 : mk (lw 2 [4, 3, 2]) = mk (lw 1 [3, 2]) + X^4 * mk (lw 2 [4, 3, 2]) := ps_peel _ _ _ 4 (fun N => lwS_peel 4 (by norm_num) [3, 2] 1 N)

def bb : ℕ → ℤ := fun N => (2:ℤ) * lw 0 [4, 3, 2] N + (1:ℤ) * lw 1 [4, 3, 2] N + (1:ℤ) * lw 2 [4, 3, 2] N + (1:ℤ) * lc [4, 3, 2] N
lemma atri (n : ℕ) : (a n : ℤ) = if 3 ≤ n then bb (n - 3) else 0 := by
  by_cases h : 3 ≤ n
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    have e : (a (N + 3) : ℤ) = tri (N + 3) (fun k i h => (h:ℤ)) := by
      unfold a tri; push_cast; rfl
    rw [if_pos h, e, tri_eq N (fun k i h => (h:ℤ)), Nat.add_sub_cancel]
    refine (lat_cong _ N _ (fun l => (2:ℤ) * wi 0 l + (1:ℤ) * wi 1 l + (1:ℤ) * wi 2 l + (1:ℤ) * 1) (fun l _ => ?_)).trans ?_
    · simp only [wi]; push_cast; ring
    · rw [lat_lin]; rfl
  · rw [if_neg h]
    have : Finset.Icc 1 (n / 3) = ∅ := by ext k; simp; omega
    simp [a, this]

theorem mkA : mk (fun n => (a n : ℤ)) = X^3 * mk bb := by
  ext n
  rw [coeff_mk, atri n, coeff_X_pow_mul', coeff_mk]
theorem keyB : (1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * mk bb = (1 + X + (2:ℤ⟦X⟧) * X^2 + (2:ℤ⟦X⟧) * X^3 + (4:ℤ⟦X⟧) * X^4 + (3:ℤ⟦X⟧) * X^5 + (3:ℤ⟦X⟧) * X^6) := by
  have hD_c_nil : (1:ℤ⟦X⟧) * mk (lc []) = 1 := by rw [mkLc0]; ring
  have hD_c_2 : (1 + (-1:ℤ⟦X⟧) * X^2) * mk (lc [2]) = (1) := by
    linear_combination (1) * rel_c_2 + (1) * hD_c_nil
  have hD_c_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * mk (lc [3, 2]) = (1) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2) * rel_c_3_2 + (1) * hD_c_2
  have hD_c_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + X^5 + X^6 + X^7 + (-1:ℤ⟦X⟧) * X^9) * mk (lc [4, 3, 2]) = (1) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * rel_c_4_3_2 + (1) * hD_c_3_2
  have hD_w0_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-2:ℤ⟦X⟧) * X^4 + X^5 + (2:ℤ⟦X⟧) * X^6 + (2:ℤ⟦X⟧) * X^7 + X^8 + (-2:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + (-1:ℤ⟦X⟧) * X^11 + X^13) * mk (lw 0 [4, 3, 2]) = (X^4) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + X^5 + X^6 + X^7 + (-1:ℤ⟦X⟧) * X^9) * rel_w0_4_3_2 + (X^4) * hD_c_4_3_2
  have hD_w0_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^8) * mk (lw 0 [3, 2]) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^5) * rel_w0_3_2 + (X^3) * hD_c_3_2
  have hD_w1_4_3_2 : (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + (2:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (2:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^8 + (-2:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + X^12) * mk (lw 1 [4, 3, 2]) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2 + (-2:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^8) * rel_w1_4_3_2 + (1) * hD_w0_3_2
  have hD_w0_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + X^4) * mk (lw 0 [2]) = (X^2) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X^2) * rel_w0_2 + (X^2) * hD_c_2
  have hD_w1_3_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^4 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7) * mk (lw 1 [3, 2]) = (X^2) := by
    linear_combination (1 + (-2:ℤ⟦X⟧) * X^2 + X^4) * rel_w1_3_2 + (1) * hD_w0_2
  have hD_w2_4_3_2 : (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (2:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^8 + (-2:ℤ⟦X⟧) * X^9 + X^11) * mk (lw 2 [4, 3, 2]) = (X^2) := by
    linear_combination (1 + (-2:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + X^4 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^7) * rel_w2_4_3_2 + (1) * hD_w1_3_2
  have hb : mk bb = ((2:ℤ):ℤ⟦X⟧) * mk (lw 0 [4, 3, 2]) + ((1:ℤ):ℤ⟦X⟧) * mk (lw 1 [4, 3, 2]) + ((1:ℤ):ℤ⟦X⟧) * mk (lw 2 [4, 3, 2]) + ((1:ℤ):ℤ⟦X⟧) * mk (lc [4, 3, 2]) := by
    unfold bb
    simp only [mk_add, mk_zmul]
  rw [hb]
  linear_combination (2:ℤ) * ((1 + X + X^2)) * hD_w0_4_3_2 + (1:ℤ) * ((1 + X + X^2 + X^3)) * hD_w1_4_3_2 + (1:ℤ) * ((1 + X + (2:ℤ⟦X⟧) * X^2 + X^3 + X^4)) * hD_w2_4_3_2 + (1:ℤ) * ((1 + X + X^2 + (-1:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^6)) * hD_c_4_3_2
theorem keyZ : (1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * mk (fun n => (a n : ℤ)) = (X^3 + X^4 + (2:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (4:ℤ⟦X⟧) * X^7 + (3:ℤ⟦X⟧) * X^8 + (3:ℤ⟦X⟧) * X^9) := by
  apply mul_left_cancel₀ (ps_ne_zero ((1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15)) (by simp))
  rw [mkA]
  linear_combination ((1 + X + (-2:ℤ⟦X⟧) * X^3 + (-4:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^5 + X^6 + (5:ℤ⟦X⟧) * X^7 + (5:ℤ⟦X⟧) * X^8 + X^9 + (-2:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (-2:ℤ⟦X⟧) * X^12 + X^14 + X^15) * X^3) * keyB
theorem keyQ' : mk (fun n => (a n : ℤ)) - ((-1:ℤ):ℤ⟦X⟧) * (X^1 * mk (fun n => (a n : ℤ))) - ((2:ℤ):ℤ⟦X⟧) * (X^3 * mk (fun n => (a n : ℤ))) - ((4:ℤ):ℤ⟦X⟧) * (X^4 * mk (fun n => (a n : ℤ))) - ((2:ℤ):ℤ⟦X⟧) * (X^5 * mk (fun n => (a n : ℤ))) - ((-1:ℤ):ℤ⟦X⟧) * (X^6 * mk (fun n => (a n : ℤ))) - ((-5:ℤ):ℤ⟦X⟧) * (X^7 * mk (fun n => (a n : ℤ))) - ((-5:ℤ):ℤ⟦X⟧) * (X^8 * mk (fun n => (a n : ℤ))) - ((-1:ℤ):ℤ⟦X⟧) * (X^9 * mk (fun n => (a n : ℤ))) - ((2:ℤ):ℤ⟦X⟧) * (X^10 * mk (fun n => (a n : ℤ))) - ((4:ℤ):ℤ⟦X⟧) * (X^11 * mk (fun n => (a n : ℤ))) - ((2:ℤ):ℤ⟦X⟧) * (X^12 * mk (fun n => (a n : ℤ))) - ((-1:ℤ):ℤ⟦X⟧) * (X^14 * mk (fun n => (a n : ℤ))) - ((-1:ℤ):ℤ⟦X⟧) * (X^15 * mk (fun n => (a n : ℤ))) = (((1:ℤ):ℤ⟦X⟧) * X^3 + ((1:ℤ):ℤ⟦X⟧) * X^4 + ((2:ℤ):ℤ⟦X⟧) * X^5 + ((2:ℤ):ℤ⟦X⟧) * X^6 + ((4:ℤ):ℤ⟦X⟧) * X^7 + ((3:ℤ):ℤ⟦X⟧) * X^8 + ((3:ℤ):ℤ⟦X⟧) * X^9) := by
  linear_combination keyZ
theorem key (n : ℕ) (hn : 15 < n) : (a n : ℤ) = (-1:ℤ) * (a (n - 1) : ℤ) + (2:ℤ) * (a (n - 3) : ℤ) + (4:ℤ) * (a (n - 4) : ℤ) + (2:ℤ) * (a (n - 5) : ℤ) + (-1:ℤ) * (a (n - 6) : ℤ) + (-5:ℤ) * (a (n - 7) : ℤ) + (-5:ℤ) * (a (n - 8) : ℤ) + (-1:ℤ) * (a (n - 9) : ℤ) + (2:ℤ) * (a (n - 10) : ℤ) + (4:ℤ) * (a (n - 11) : ℤ) + (2:ℤ) * (a (n - 12) : ℤ) + (-1:ℤ) * (a (n - 14) : ℤ) + (-1:ℤ) * (a (n - 15) : ℤ) := by
  have h := congrArg (coeff n) keyQ'
  simp only [map_sub, map_add, coeff_zmul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 14 ≤ n by omega), if_pos (show 15 ≤ n by omega), if_neg (show n ≠ 3 from by omega), if_neg (show n ≠ 4 from by omega), if_neg (show n ≠ 5 from by omega), if_neg (show n ≠ 6 from by omega), if_neg (show n ≠ 7 from by omega), if_neg (show n ≠ 8 from by omega), if_neg (show n ≠ 9 from by omega), mul_zero, add_zero, sub_zero] at h
  linarith

end OMA.S_oeis_a307966

theorem OMA.solution : type_of% @OMA.S_oeis_a307966.main := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) OMA.S_oeis_a307966.keyZ
    have hm : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk (fun n => (OMA.S_oeis_a307966.a n : ℤ))) =
        PowerSeries.mk (fun n => (OMA.S_oeis_a307966.a n : ℚ)) := by
      ext n; simp
    rw [map_mul, hm] at h
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat, map_neg, eq_intCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at h
    linear_combination h
  · intro n hn
    have := OMA.S_oeis_a307966.key n hn
    linarith
