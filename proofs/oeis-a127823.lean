import OMAStatements.S_oeis_a127823
import Mathlib

namespace OMA.P_oeis_a127823

open Finset PowerSeries
open OMA.S_oeis_a127823

/-! Forward difference `dF`, shift `sF`, and the 2-adic filtration `Good v`:
`h` is good at level `v` when `2 ^ (v + k + 1)` divides every `k`-th difference of `h`. -/

def dF (h : ℕ → ℤ) : ℕ → ℤ := fun l => h (l + 1) - h l

def sF (h : ℕ → ℤ) : ℕ → ℤ := fun l => h (l + 1)

def Good (v : ℕ) (h : ℕ → ℤ) : Prop := ∀ k l, (2 : ℤ) ^ (v + k + 1) ∣ (dF^[k] h) l

lemma iter_add (k : ℕ) : ∀ g h : ℕ → ℤ,
    dF^[k] (fun l => g l + h l) = fun l => dF^[k] g l + dF^[k] h l := by
  induction k with
  | zero => intro g h; rfl
  | succ k ih =>
    intro g h
    have e : dF (fun l => g l + h l) = fun l => dF g l + dF h l := by
      funext l; simp only [dF]; ring
    show dF^[k] (dF fun l => g l + h l) = fun l => dF^[k] (dF g) l + dF^[k] (dF h) l
    rw [e, ih (dF g) (dF h)]

lemma iter_cmul (c : ℤ) (k : ℕ) : ∀ h : ℕ → ℤ,
    dF^[k] (fun l => c * h l) = fun l => c * dF^[k] h l := by
  induction k with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    have e : dF (fun l => c * h l) = fun l => c * dF h l := by
      funext l; simp only [dF]; ring
    show dF^[k] (dF fun l => c * h l) = fun l => c * dF^[k] (dF h) l
    rw [e, ih (dF h)]

lemma iter_sF (k : ℕ) : ∀ h : ℕ → ℤ, dF^[k] (sF h) = sF (dF^[k] h) := by
  induction k with
  | zero => intro h; rfl
  | succ k ih => intro h; exact ih (dF h)

lemma iter_zero (k : ℕ) : dF^[k] (fun _ => (0 : ℤ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : dF (fun _ => (0 : ℤ)) = fun _ => 0 := by funext l; simp [dF]
    show dF^[k] (dF fun _ => (0 : ℤ)) = fun _ => 0
    rw [e, ih]

lemma good_zero (v : ℕ) : Good v (fun _ => 0) := by
  intro k l; rw [iter_zero]; exact dvd_zero _

lemma good_add {v : ℕ} {g h : ℕ → ℤ} (hg : Good v g) (hh : Good v h) :
    Good v (fun l => g l + h l) := by
  intro k l; rw [iter_add]; exact dvd_add (hg k l) (hh k l)

lemma good_sF {v : ℕ} {h : ℕ → ℤ} (hh : Good v h) : Good v (sF h) := by
  intro k l; rw [iter_sF]; exact hh k (l + 1)

lemma good_dF {v : ℕ} {h : ℕ → ℤ} (hh : Good v h) : Good (v + 1) (dF h) := by
  intro k l
  have e : v + 1 + k + 1 = v + (k + 1) + 1 := by ring
  rw [e]; exact hh (k + 1) l

lemma good_mono {v v' : ℕ} {h : ℕ → ℤ} (hv : v' ≤ v) (hh : Good v h) : Good v' h := by
  intro k l; exact dvd_trans (pow_dvd_pow 2 (by omega)) (hh k l)

lemma good_cmul {v a : ℕ} {h : ℕ → ℤ} (c : ℤ) (hc : (2 : ℤ) ^ a ∣ c) (hh : Good v h) :
    Good (v + a) (fun l => c * h l) := by
  intro k l
  rw [iter_cmul]
  have e : v + a + k + 1 = a + (v + k + 1) := by ring
  rw [e, pow_add]; exact mul_dvd_mul hc (hh k l)

lemma good_mul_aux (k : ℕ) : ∀ (v1 v2 : ℕ) (g h : ℕ → ℤ), Good v1 g → Good v2 h →
    ∀ l, (2 : ℤ) ^ (v1 + v2 + 1 + k + 1) ∣ (dF^[k] (fun l => g l * h l)) l := by
  induction k with
  | zero =>
    intro v1 v2 g h hg hh l
    have e : v1 + v2 + 1 + 0 + 1 = (v1 + 0 + 1) + (v2 + 0 + 1) := by ring
    rw [e, pow_add]; exact mul_dvd_mul (hg 0 l) (hh 0 l)
  | succ k ih =>
    intro v1 v2 g h hg hh l
    have key : dF (fun l => g l * h l) = fun l => dF g l * h l + sF g l * dF h l := by
      funext l; simp only [dF, sF]; ring
    show (2 : ℤ) ^ (v1 + v2 + 1 + (k + 1) + 1) ∣ (dF^[k] (dF fun l => g l * h l)) l
    rw [key, iter_add k (fun l => dF g l * h l) (fun l => sF g l * dF h l)]
    have h1 := ih (v1 + 1) v2 (dF g) h (good_dF hg) hh l
    have h2 := ih v1 (v2 + 1) (sF g) (dF h) (good_sF hg) (good_dF hh) l
    have e1 : v1 + 1 + v2 + 1 + k + 1 = v1 + v2 + 1 + (k + 1) + 1 := by ring
    have e2 : v1 + (v2 + 1) + 1 + k + 1 = v1 + v2 + 1 + (k + 1) + 1 := by ring
    rw [e1] at h1; rw [e2] at h2
    exact dvd_add h1 h2

lemma good_mul {v1 v2 : ℕ} {g h : ℕ → ℤ} (hg : Good v1 g) (hh : Good v2 h) :
    Good (v1 + v2 + 1) (fun l => g l * h l) :=
  fun k l => good_mul_aux k v1 v2 g h hg hh l

lemma good_sum {v : ℕ} (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℕ → ℤ)
    (hF : ∀ x ∈ s, Good v (F x)) : Good v (fun l => ∑ x ∈ s, F x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero v
  | insert a s ha ih =>
    have e : (fun l => ∑ x ∈ insert a s, F x l) = fun l => F a l + ∑ x ∈ s, F x l := by
      funext l; rw [Finset.sum_insert ha]
    rw [e]
    exact good_add (hF a (mem_insert_self a s)) (ih fun x hx => hF x (mem_insert_of_mem hx))

/-! The weights `(2 l + 1) ^ 2 = 1 + bet l`. -/

def bet (l : ℕ) : ℤ := 4 * (l : ℤ) ^ 2 + 4 * l

def b (l : ℕ) : ℤ := (2 * (l : ℤ) + 1) ^ 2

lemma b_eq (l : ℕ) : b l = 1 + bet l := by simp only [b, bet]; ring

lemma good_bet : Good 0 bet := by
  have h1 : dF bet = fun l : ℕ => 8 * ((l : ℤ) + 1) := by
    funext l; simp only [dF, bet]; push_cast; ring
  have h2 : dF (fun l : ℕ => 8 * ((l : ℤ) + 1)) = fun _ => 8 := by
    funext l; simp only [dF]; push_cast; ring
  have h3 : dF (fun _ : ℕ => (8 : ℤ)) = fun _ => 0 := by funext l; simp [dF]
  intro k l
  match k with
  | 0 =>
    show (2 : ℤ) ^ (0 + 0 + 1) ∣ bet l
    exact ⟨2 * (l : ℤ) ^ 2 + 2 * l, by simp only [bet]; ring⟩
  | 1 =>
    show (2 : ℤ) ^ (0 + 1 + 1) ∣ dF bet l
    rw [h1]
    exact ⟨2 * ((l : ℤ) + 1), by ring⟩
  | 2 =>
    show (2 : ℤ) ^ (0 + 2 + 1) ∣ dF (dF bet) l
    rw [h1, h2]
    exact ⟨1, by ring⟩
  | k + 3 =>
    show (2 : ℤ) ^ (0 + (k + 3) + 1) ∣ (dF^[k] (dF (dF (dF bet)))) l
    rw [h1, h2, h3, iter_zero]
    exact dvd_zero _

/-! Weighted binary trees: `f n l` counts trees with `n` nodes whose root has left depth `l`. -/

def f : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, l => b l * ∑ i : Fin (n + 1), f i (l + 1) * f (n - i) l
termination_by n _ => n
decreasing_by all_goals simp_wf <;> omega

lemma f_zero (l : ℕ) : f 0 l = 1 := by rw [f]

lemma f_succ (n l : ℕ) :
    f (n + 1) l = b l * ∑ p ∈ antidiagonal n, f p.1 (l + 1) * f p.2 l := by
  rw [f, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i (l + 1) * f j l) n,
    Finset.sum_range]

/-! 2-adic valuation of Catalan numbers through Legendre's formula. -/

lemma leg (n : ℕ) : padicValNat 2 n.factorial + (Nat.digits 2 n).sum = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  omega

lemma dsum_sub (x y : ℕ) :
    (Nat.digits 2 (x + y)).sum ≤ (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  have h := Nat.add_choose_mul_factorial_mul_factorial x y
  have hc : (x + y).choose y ≠ 0 := (Nat.choose_pos (Nat.le_add_left y x)).ne'
  have h' := congrArg (padicValNat 2) h
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero x)) (Nat.factorial_ne_zero y),
    padicValNat.mul hc (Nat.factorial_ne_zero x)] at h'
  have := leg x
  have := leg y
  have := leg (x + y)
  omega

lemma cat_ne (n : ℕ) : catalan n ≠ 0 := by
  intro h0
  have h1 := succ_mul_catalan_eq_centralBinom n
  rw [h0, Nat.mul_zero] at h1
  exact (Nat.centralBinom_pos n).ne' h1.symm

lemma val_cat (n : ℕ) : padicValNat 2 (catalan n) + 1 = (Nat.digits 2 (n + 1)).sum := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [← two_mul] at h
    exact h
  have h3 : catalan n * (n + 1).factorial * n.factorial = (2 * n).factorial := by
    rw [← h2, ← h1, Nat.factorial_succ]; ring
  have h4 := congrArg (padicValNat 2) h3
  rw [padicValNat.mul (mul_ne_zero (cat_ne n) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), padicValNat.mul (cat_ne n) (Nat.factorial_ne_zero _),
    padicValNat_factorial_mul (p := 2) n] at h4
  have := leg (n + 1)
  omega

lemma val_sub (i j : ℕ) :
    padicValNat 2 (catalan (i + j + 1)) ≤
      padicValNat 2 (catalan i) + padicValNat 2 (catalan j) + 1 := by
  have h1 := val_cat i
  have h2 := val_cat j
  have h3 := val_cat (i + j + 1)
  have h4 := dsum_sub (i + 1) (j + 1)
  have e : i + j + 1 + 1 = i + 1 + (j + 1) := by ring
  rw [e] at h3
  omega

lemma cat_dvd (n : ℕ) : (2 : ℤ) ^ padicValNat 2 (catalan n) ∣ (catalan n : ℤ) := by
  have h : 2 ^ padicValNat 2 (catalan n) ∣ catalan n := pow_padicValNat_dvd
  exact_mod_cast h

/-! The main congruence: `f n - catalan n` is good at the level of the valuation of `catalan n`. -/

def hh (n : ℕ) : ℕ → ℤ := fun l => f n l - catalan n

def term (p : ℕ × ℕ) (l : ℕ) : ℤ :=
  (catalan p.1 : ℤ) * (2 * hh p.2 l + dF (hh p.2) l) + sF (hh p.1) l * hh p.2 l

def Tn (n : ℕ) (l : ℕ) : ℤ := ∑ p ∈ antidiagonal n, term p l

lemma S_eq (n l : ℕ) :
    ∑ p ∈ antidiagonal n, f p.1 (l + 1) * f p.2 l = (catalan (n + 1) : ℤ) + Tn n l := by
  rw [catalan_succ']
  push_cast
  unfold Tn
  have swap : ∑ p ∈ antidiagonal n, (catalan p.2 : ℤ) * hh p.1 (l + 1) =
      ∑ p ∈ antidiagonal n, (catalan p.1 : ℤ) * hh p.2 (l + 1) :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p => (catalan p.1 : ℤ) * hh p.2 (l + 1))
  have e1 : ∑ p ∈ antidiagonal n, f p.1 (l + 1) * f p.2 l =
      ∑ p ∈ antidiagonal n, ((catalan p.1 : ℤ) * catalan p.2 + (catalan p.1 : ℤ) * hh p.2 l +
        (catalan p.2 : ℤ) * hh p.1 (l + 1) + hh p.1 (l + 1) * hh p.2 l) :=
    sum_congr rfl (fun p _ => by simp only [hh]; ring)
  have e2 : ∑ p ∈ antidiagonal n, term p l =
      ∑ p ∈ antidiagonal n, ((catalan p.1 : ℤ) * hh p.2 l + (catalan p.1 : ℤ) * hh p.2 (l + 1) +
        hh p.1 (l + 1) * hh p.2 l) :=
    sum_congr rfl (fun p _ => by simp only [term, dF, sF]; ring)
  rw [e1, e2]
  simp only [sum_add_distrib]
  rw [swap]
  ring

theorem key (n : ℕ) : Good (padicValNat 2 (catalan n)) (hh n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have e : hh 0 = fun _ => 0 := by funext l; simp [hh, f_zero]
      rw [e]; exact good_zero _
    | succ n =>
      have hT : ∀ p ∈ antidiagonal n, Good (padicValNat 2 (catalan (n + 1))) (term p) := by
        intro p hp
        have hpn : p.1 + p.2 = n := mem_antidiagonal.mp hp
        have g1 := ih p.1 (by omega)
        have g2 := ih p.2 (by omega)
        have hv := val_sub p.1 p.2
        rw [hpn] at hv
        have a1 : Good (padicValNat 2 (catalan p.2) + 1) (fun l => 2 * hh p.2 l) :=
          good_cmul 2 (by norm_num) g2
        have a2 : Good (padicValNat 2 (catalan p.2) + 1) (dF (hh p.2)) := good_dF g2
        have a3 := good_cmul (catalan p.1 : ℤ) (cat_dvd p.1) (good_add a1 a2)
        have a4 := good_mul (good_sF g1) g2
        exact good_add (good_mono (by omega) a3) (good_mono (by omega) a4)
      have hTn : Good (padicValNat 2 (catalan (n + 1))) (Tn n) :=
        good_sum (antidiagonal n) term hT
      have hfun : hh (n + 1) =
          fun l => ((catalan (n + 1) : ℤ) * bet l + Tn n l) + bet l * Tn n l := by
        funext l
        simp only [hh]
        rw [f_succ, S_eq, b_eq]
        ring
      rw [hfun]
      have c1 := good_cmul (catalan (n + 1) : ℤ) (cat_dvd (n + 1)) good_bet
      have c2 := good_mul good_bet hTn
      exact good_add (good_add (good_mono (by omega) c1) hTn) (good_mono (by omega) c2)

/-! Lattice paths: the generating function of `w (h + 2 n) h` is a product of tree series. -/

lemma w_succ (m h : ℕ) :
    w (m + 1) h = (2 * h + 1) ^ 2 * w m (h + 1) + (if h = 0 then 0 else w m (h - 1)) := by
  rw [w]

lemma w_lt : ∀ m h : ℕ, m < h → w m h = 0 := by
  intro m
  induction m with
  | zero =>
    intro h hlt
    have h0 : h ≠ 0 := by omega
    rw [w]; simp [h0]
  | succ m ih =>
    intro h hlt
    have h0 : h ≠ 0 := by omega
    rw [w_succ, ih (h + 1) (by omega)]
    simp only [if_neg h0, Nat.mul_zero, Nat.zero_add]
    exact ih (h - 1) (by omega)

def Ph (l : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => f n l

lemma Ph_eq (l : ℕ) : Ph l = 1 + X * (C (b l) * (Ph (l + 1) * Ph l)) := by
  ext n
  cases n with
  | zero => simp [Ph, f_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_mul]
    simp [Ph, f_succ]

noncomputable def Pr : ℕ → PowerSeries ℤ
  | 0 => Ph 0
  | h + 1 => Pr h * Ph (h + 1)

lemma Pr_zero_eq : Pr 0 = 1 + X * (C (b 0) * Pr (0 + 1)) := by
  show Ph 0 = 1 + X * (C (b 0) * (Ph 0 * Ph (0 + 1)))
  calc Ph 0 = 1 + X * (C (b 0) * (Ph (0 + 1) * Ph 0)) := Ph_eq 0
    _ = _ := by ring

lemma Pr_succ_eq (h : ℕ) : Pr (h + 1) = Pr h + X * (C (b (h + 1)) * Pr (h + 1 + 1)) := by
  show Pr h * Ph (h + 1) = Pr h + X * (C (b (h + 1)) * (Pr h * Ph (h + 1) * Ph (h + 1 + 1)))
  calc Pr h * Ph (h + 1)
      = Pr h * (1 + X * (C (b (h + 1)) * (Ph (h + 1 + 1) * Ph (h + 1)))) :=
        congrArg (fun z => Pr h * z) (Ph_eq (h + 1))
    _ = _ := by ring

lemma path : ∀ n h : ℕ, (w (h + 2 * n) h : ℤ) = coeff n (Pr h) := by
  intro n
  induction n with
  | zero =>
    intro h
    induction h with
    | zero => simp [w, Pr, Ph, f_zero]
    | succ h ih =>
      have hw : w (h + 1) (h + 1) = w h h := by
        rw [w_succ, w_lt h (h + 1 + 1) (by omega)]; simp
      have hc : coeff 0 (Pr (h + 1)) = coeff 0 (Pr h) := by
        rw [Pr_succ_eq]; simp
      have ih' : (w h h : ℤ) = coeff 0 (Pr h) := by simpa using ih
      show ((w (h + 1 + 2 * 0) (h + 1) : ℕ) : ℤ) = coeff 0 (Pr (h + 1))
      rw [Nat.mul_zero, Nat.add_zero, hw, hc, ih']
  | succ n ihn =>
    intro h
    induction h with
    | zero =>
      have e : 0 + 2 * (n + 1) = (1 + 2 * n) + 1 := by ring
      have hw : w (0 + 2 * (n + 1)) 0 = w (1 + 2 * n) 1 := by
        rw [e, w_succ]; simp
      have hc : coeff (n + 1) (Pr 0) = coeff n (Pr (0 + 1)) := by
        rw [Pr_zero_eq]; simp [b]
      rw [hw, hc]
      exact ihn 1
    | succ h ihh =>
      have e : h + 1 + 2 * (n + 1) = (h + 1 + 1 + 2 * n) + 1 := by ring
      have e2 : h + 2 * (n + 1) = h + 1 + 1 + 2 * n := by ring
      have hw : w (h + 1 + 2 * (n + 1)) (h + 1) =
          (2 * (h + 1) + 1) ^ 2 * w (h + 1 + 1 + 2 * n) (h + 1 + 1) + w (h + 1 + 1 + 2 * n) h := by
        rw [e, w_succ]; simp
      have hc : coeff (n + 1) (Pr (h + 1)) =
          coeff (n + 1) (Pr h) + b (h + 1) * coeff n (Pr (h + 1 + 1)) := by
        conv_lhs => rw [Pr_succ_eq]
        rw [map_add, coeff_succ_X_mul, coeff_C_mul]
      rw [e2] at ihh
      rw [hw, hc]
      push_cast
      rw [ihn (h + 1 + 1), ihh]
      simp only [b]
      push_cast
      ring

lemma a_eq (n : ℕ) : (a n : ℤ) = f n 0 := by
  have h := path n 0
  rw [Nat.zero_add] at h
  show ((w (2 * n) 0 : ℕ) : ℤ) = f n 0
  rw [h]
  simp [Pr, Ph]

lemma val_eq (x y : ℕ) (hy : y ≠ 0)
    (h : (2 : ℤ) ^ (padicValNat 2 y + 1) ∣ (x : ℤ) - y) :
    padicValNat 2 x = padicValNat 2 y := by
  have hy1 : 2 ^ padicValNat 2 y ∣ y := pow_padicValNat_dvd
  have hy2 : ¬ 2 ^ (padicValNat 2 y + 1) ∣ y := pow_succ_padicValNat_not_dvd hy
  have h' : (2 : ℤ) ^ padicValNat 2 y ∣ (x : ℤ) - y :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ _)) h
  have hx1 : 2 ^ padicValNat 2 y ∣ x := by
    have hyz : (2 : ℤ) ^ padicValNat 2 y ∣ (y : ℤ) := by exact_mod_cast hy1
    have hxz : (2 : ℤ) ^ padicValNat 2 y ∣ (x : ℤ) := by
      have := dvd_add h' hyz
      simpa using this
    exact_mod_cast hxz
  have hx2 : ¬ 2 ^ (padicValNat 2 y + 1) ∣ x := by
    intro hx
    apply hy2
    have hxz : (2 : ℤ) ^ (padicValNat 2 y + 1) ∣ (x : ℤ) := by exact_mod_cast hx
    have hyz : (2 : ℤ) ^ (padicValNat 2 y + 1) ∣ (y : ℤ) := by
      have := dvd_sub hxz h
      simpa using this
    exact_mod_cast hyz
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (dvd_zero _)
  have a1 := (padicValNat_dvd_iff_le hx0).mp hx1
  have a2 := mt (padicValNat_dvd_iff_le hx0).mpr hx2
  omega

theorem final (n : ℕ) : padicValNat 2 (a n) = padicValNat 2 (catalan n) := by
  apply val_eq _ _ (cat_ne n)
  have h := key n 0 0
  rw [a_eq]
  exact h

end OMA.P_oeis_a127823

theorem OMA.solution : type_of% @OMA.S_oeis_a127823.main :=
  OMA.P_oeis_a127823.final
