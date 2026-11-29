import OMAStatements.S_oeis_a338186
import Mathlib

/-!
A338186 lists the positions at which A322469 takes the values `4^k`. The core fact,
`A322469(pos k) = 4^k` with `pos k = (3^(2k+1) + 4k + 1)/2`, is the first part of the merged
problem `oeis-a322469`. Sections `FischerCount` and `Fischer` below are a port of the proof of that
problem (`proofs/oeis-a322469.lean`, merged in PR #59729, credited to its original solver), restricted to
what this statement needs. The definitions of that statement are inlined as
`OMA.P338186.Def`, since only this problem's statement may be imported.

New here:
* the row lists of the two formalizations agree: `(4i-1) :: rowAux (4i) (4i-1) = run (4i-1)`
  (the fuel is never exhausted);
* the concatenations agree, so `A322469 = Def.a`;
* any sequence with generating function `2(1-3x-6x²)/((1-x)²(1-9x))` satisfies
  `a(n+3) = 11a(n+2) - 19a(n+1) + 9a(n)` with `a = 2, 16, 126, …`, hence equals `pos`.
-/

namespace OMA.P338186.Def

/-- Fischer's row routine (as in the `oeis-a322469` statement). -/
def run (x : ℕ) : List ℕ :=
  if 0 < x ∧ 3 ∣ x then x :: (x/3) :: run (2*(x/3)) else [x]
termination_by x
decreasing_by omega

def row (i : ℕ) : List ℕ := run (4*i+3)

def rows : ℕ → List ℕ
  | 0 => []
  | n+1 => rows n ++ row n

def a (j : ℕ) : ℕ := ((rows j)[j-1]?).getD 0

def pos (k : ℕ) : ℕ := (3^(2*k+1)+4*k+1)/2

end OMA.P338186.Def

namespace FischerCount

theorem prefixCount (L S : ℕ → ℕ) (h0 : S 0=0) (hs : ∀ i,S (i+1)=S i+L i)
    (l0 : ∀ i, L (9*i)=3) (l1 : ∀ i, L (9*i+1)=1) (l2 : ∀ i,L (9*i+2)=1)
    (l3 : ∀ i,L (9*i+3)=3) (l4 : ∀ i,L (9*i+4)=1) (l5 : ∀ i,L (9*i+5)=1)
    (l6 : ∀ i,L (9*i+6)=4+L i) (l7 : ∀ i,L (9*i+7)=1) (l8 : ∀ i,L (9*i+8)=1)
    (R : ℕ → ℕ) (hr0 : R 0=0) (hr : ∀ k,R (k+1)=9*R k+6) :
    ∀ k, S (R k)+2*k=2*R k := by
  have six (i : ℕ) : S (9*i+6)=S (9*i)+10 := by
    have a := hs (9*i)
    have b := hs (9*i+1)
    have c := hs (9*i+2)
    have d := hs (9*i+3)
    have e := hs (9*i+4)
    have f := hs (9*i+5)
    change S (9*i+2) = _ at b
    change S (9*i+3) = _ at c
    change S (9*i+4) = _ at d
    change S (9*i+5) = _ at e
    change S (9*i+6) = _ at f
    rw [l0] at a; rw [l1] at b; rw [l2] at c
    rw [l3] at d; rw [l4] at e; rw [l5] at f
    omega
  have nine (i : ℕ) : S (9*i)=S i+16*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := six i
      have b := hs (9*i+6)
      have c := hs (9*i+7)
      have d := hs (9*i+8)
      change S (9*i+7) = _ at b
      change S (9*i+8) = _ at c
      change S (9*i+9) = _ at d
      rw [l6] at b; rw [l7] at c; rw [l8] at d
      rw [hs i, Nat.mul_succ]; omega
  intro k
  induction k with
  | zero => simp [hr0,h0]
  | succ k ih => rw [hr, six, nine]; omega

end FischerCount

namespace Fischer
open OMA.P338186.Def

private def chain : ℕ → ℕ → List ℕ
  | 0,u => [u]
  | v+1,u => 3^(v+1)*u :: 3^v*u :: chain v (2*u)

private lemma run_chain (v u : ℕ) (hu : ¬3 ∣ u) : run (3^v*u)=chain v u := by
  induction v generalizing u with
  | zero => simp only [pow_zero,one_mul,chain]; rw [run]; simp [hu]
  | succ v ih =>
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero _))
    have h3 : 3^(v+1)*u = 3*(3^v*u) := by ring
    have hdiv : 3^(v+1)*u/3=3^v*u := by rw [h3]; omega
    rw [run, if_pos ⟨by positivity, h3 ▸ dvd_mul_right _ _⟩, hdiv, chain]
    congr 2
    rw [show 2*(3^v*u)=3^v*(2*u) by ring]
    exact ih _ (by omega)

@[simp] private lemma chain_len (v u : ℕ) : (chain v u).length=2*v+1 := by
  induction v generalizing u with
  | zero => simp [chain]
  | succ v ih => simp [chain,ih]; omega

private lemma chain_end (v u : ℕ) :
    (chain (v+1) u)[2*v+1]? = some (2^v*u) := by
  induction v generalizing u with
  | zero => simp [chain]
  | succ v ih =>
    rw [show 2*(v+1)+1=(2*v+1)+2 by omega]
    change (chain (v+1) (2*u))[2*v+1]? = _
    rw [ih,pow_succ]; ring_nf

private lemma chain_min (v u b : ℕ) (hb : b ∈ chain (v+1) u) : 2^v*u ≤ b := by
  induction v generalizing u b with
  | zero => simp [chain] at hb; rcases hb with rfl | rfl | rfl <;> simp <;> omega
  | succ v ih =>
    rw [chain] at hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
        (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
    · simpa only [pow_succ,Nat.mul_assoc] using ih _ _ hb

private lemma later_min (i k t : ℕ) (hi : 3^(2*k+1) ≤ 4*i+3) (ht : t ∈ row i) :
    4^k ≤ t := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  change t ∈ run (4*i+3) at ht
  rw [he,run_chain _ _ hu] at ht
  rw [he] at hi
  have h4 : 4^k=2^(2*k) := by rw [pow_mul]; norm_num
  rw [h4]
  cases v with
  | zero =>
    simp [chain] at ht
    subst t
    simpa only [pow_zero,one_mul] using
      (le_trans (le_trans (Nat.pow_le_pow_left (by decide : 2≤3) (2*k))
        (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*k≤2*k+1))) hi)
  | succ v =>
    refine le_trans ?_ (chain_min v u _ ht)
    have hu0 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero _))
    by_cases hv : 2*k ≤ v
    · exact le_trans (Nat.pow_le_pow_right (by decide : 0<2) hv) (by simpa using Nat.mul_le_mul_left (2^v) hu0)
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : v ≤ 2*k)
      have ha : 3^(v+1)*3^r ≤ 3^(v+1)*u := by
        simpa only [←pow_add,show v+1+r=2*k+1 by omega] using hi
      have hb := Nat.le_of_mul_le_mul_left ha (by positivity)
      rw [hr,pow_add]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 2≤3) r).trans hb)

private abbrev L (i : ℕ) := (row i).length
private abbrev S (i : ℕ) := (rows i).length

private lemma rowlen (i : ℕ) : 0 < L i := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  simp only [L,row,he,run_chain _ _ hu,chain_len]
  omega

private lemma single (i : ℕ) (h : ¬3 ∣ (4*i+3)) : L i=1 := by
  change (run (4*i+3)).length=1
  rw [run,if_neg (fun hd => h hd.2)]
  rfl

private lemma triple (i u : ℕ) (h : 4*i+3=3*u) (hu : ¬3 ∣ u) : L i=3 := by
  change (run (4*i+3)).length=3
  rw [h, ←show 3^1=3 by decide,run_chain _ _ hu,chain_len]
  decide

private lemma nine (i : ℕ) : L (9*i+6)=4+L i := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : 4*i+3≠0) 3 (by decide)
  have h : 4*(9*i+6)+3=3^(v+2)*u := by
    calc
      _ = 9*(4*i+3) := by ring
      _ = _ := by rw [he,pow_add]; ring
  simp only [L,row,h,he,run_chain _ _ hu,chain_len]
  omega

private def R : ℕ → ℕ
  | 0 => 0
  | k+1 => 9*R k+6

private lemma record_start (k : ℕ) : 4*R k+3=3^(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 4*(9*R k+6)+3=_
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, ←ih]
    ring

private lemma record_prefix (k : ℕ) : S (R k)+2*k=2*R k := by
  refine FischerCount.prefixCount L S rfl (fun i => List.length_append)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ R rfl (fun _ => rfl) k
  · intro i; exact triple _ (12*i+1) (by omega) (by omega)
  · intro i; exact single _ (by omega)
  · intro i; exact single _ (by omega)
  · intro i; exact triple _ (12*i+5) (by omega) (by omega)
  · intro i; exact single _ (by omega)
  · intro i; exact single _ (by omega)
  · exact nine
  · intro i; exact single _ (by omega)
  · intro i; exact single _ (by omega)

private lemma position (k : ℕ) : pos k = S (R k) + (4*k+2) := by
  unfold pos
  rw [←record_start]
  have := record_prefix k
  omega

private lemma record_end (k : ℕ) : (row (R k))[4*k+1]? = some (4^k) := by
  unfold row
  rw [record_start]
  have h := run_chain (2*k+1) 1 (by decide)
  simp only [Nat.mul_one] at h
  rw [h,show 4*k+1=2*(2*k)+1 by omega,chain_end]
  simp [pow_mul]

private lemma prefix_ge (n : ℕ) : n ≤ S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := rowlen n
    change n+1 ≤ (rows n ++ row n).length
    rw [List.length_append]
    change n+1 ≤ S n+L n
    omega

private lemma S_mono : Monotone S := by
  apply monotone_nat_of_le_succ
  intro n
  change (rows n).length ≤ (rows n ++ row n).length
  simp

private lemma get_persist (m n t : ℕ) (hmn : m ≤ n) (ht : t < S m) :
    (rows n)[t]?=(rows m)[t]? := by
  induction n with
  | zero =>
    have hm : m=0 := by omega
    rw [hm]
  | succ n ih =>
    by_cases hm : m=n+1
    · rw [hm]
    · have hle : m ≤ n := by omega
      have hmono := S_mono hle
      change (rows n ++ row n)[t]?=_
      rw [List.getElem?_append_left (by change t<S n; omega),ih hle]

private lemma special (k : ℕ) : a (pos k) = 4^k := by
  let r := R k
  have hpos : pos k=S r+(4*k+2) := position k
  have hidx : pos k-1=S r+(4*k+1) := by omega
  have hend := record_end k
  have hlt : 4*k+1 < L r := by
    by_contra! h
    rw [List.getElem?_eq_none (by exact h)] at hend
    contradiction
  have hle : r+1 ≤ pos k := by have := prefix_ge r; omega
  have ht : pos k-1 < S (r+1) := by
    change _ < (rows r ++ row r).length
    simp only [List.length_append]; dsimp only [S,L] at hidx hlt; omega
  unfold a
  rw [get_persist (r+1) (pos k) _ hle ht]
  change ((rows r ++ row r)[pos k-1]?).getD 0=_
  rw [List.getElem?_append_right (by change S r ≤ _; omega),
    show pos k-1-(rows r).length=4*k+1 by change pos k-1-S r=4*k+1; omega]
  exact congrArg (fun o : Option ℕ => o.getD 0) hend


end Fischer

namespace OMA.P338186

open OMA.S_oeis_a338186

lemma bridge_row : ∀ fuel c : ℕ, 0 < c → c ≤ fuel → c :: rowAux fuel c = Def.run c
  | 0, c, hc, hf => by omega
  | fuel + 1, c, hc, hf => by
    rw [rowAux, Def.run]
    by_cases h3 : 3 ∣ c
    · rw [if_pos h3, if_pos ⟨hc, h3⟩]
      have e : 2 * c / 3 = 2 * (c / 3) := by
        obtain ⟨q, rfl⟩ := h3
        omega
      rw [e, bridge_row fuel (2 * (c / 3)) (by obtain ⟨q, rfl⟩ := h3; omega)
        (by obtain ⟨q, rfl⟩ := h3; omega)]
    · rw [if_neg h3, if_neg (fun h => h3 h.2)]

lemma row_eq (i : ℕ) : row (i + 1) = Def.row i := by
  unfold row Def.row
  rw [show 4 * (i + 1) - 1 = 4 * i + 3 by omega]
  exact bridge_row _ _ (by omega) (by omega)

lemma flat_eq : ∀ n, (List.range n).flatMap (fun i => row (i + 1)) = Def.rows n
  | 0 => by simp [Def.rows]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flat_eq n, Def.rows]
    simp [row_eq]

lemma A_eq (n : ℕ) : A322469 n = Def.a n := by
  unfold A322469 Def.a
  rw [flat_eq, List.getD_eq_getElem?_getD]

lemma pos_q (k : ℕ) : (Def.pos k : ℚ) = (3 ^ (2 * k + 1) + 4 * k + 1) / 2 := by
  have hev : 2 ∣ 3 ^ (2 * k + 1) + 4 * k + 1 := by
    have : Odd (3 ^ (2 * k + 1)) := Odd.pow (by decide)
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 2 * k + 1, by omega⟩
  unfold Def.pos
  rw [Nat.cast_div hev (by norm_num)]
  push_cast
  ring

lemma gf_eq (a : ℕ → ℕ)
    (h : (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - PowerSeries.X) ^ 2 * (1 - 9 * PowerSeries.X)) =
      2 * (1 - 3 * PowerSeries.X - 6 * PowerSeries.X ^ 2)) :
    ∀ k, a k = Def.pos k := by
  set A := PowerSeries.mk fun n => (a n : ℚ) with hA
  have hQ : A * ((1 - PowerSeries.X) ^ 2 * (1 - 9 * PowerSeries.X)) =
      A - PowerSeries.C 11 * (A * PowerSeries.X ^ 1) + PowerSeries.C 19 * (A * PowerSeries.X ^ 2) -
        PowerSeries.C 9 * (A * PowerSeries.X ^ 3) := by
    simp only [map_ofNat]
    ring
  have hR : (2 : PowerSeries ℚ) * (1 - 3 * PowerSeries.X - 6 * PowerSeries.X ^ 2) =
      PowerSeries.C 2 - PowerSeries.C 6 * PowerSeries.X ^ 1 - PowerSeries.C 12 * PowerSeries.X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hR] at h
  have hc : ∀ m, (a m : ℚ) - 11 * (if 1 ≤ m then (a (m - 1) : ℚ) else 0) +
      19 * (if 2 ≤ m then (a (m - 2) : ℚ) else 0) - 9 * (if 3 ≤ m then (a (m - 3) : ℚ) else 0) =
      (if m = 0 then 2 else 0) - 6 * (if 1 ≤ m then (if m - 1 = 0 then 1 else 0) else 0) -
        12 * (if 2 ≤ m then (if m - 2 = 0 then 1 else 0) else 0) := by
    intro m
    have := congrArg (PowerSeries.coeff m) h
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_C, hA, PowerSeries.coeff_mk] at this
    convert this using 2 <;> split_ifs <;> first | rfl | simp_all | omega
  have q : ∀ k, (Def.pos k : ℚ) = (3 ^ (2 * k + 1) + 4 * k + 1) / 2 := pos_q
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have goal : (a k : ℚ) = Def.pos k := by
      rcases k with _ | _ | _ | n
      · have := hc 0
        simp at this
        rw [q]; norm_num; linarith
      · have := hc 1
        have h0 := hc 0
        simp at this h0
        rw [q]; norm_num; linarith
      · have := hc 2
        have h1 := hc 1
        have h0 := hc 0
        simp at this h1 h0
        rw [q]; norm_num; linarith
      · have := hc (n + 3)
        simp only [show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega,
          if_true, show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
          show n + 3 - 3 = n by omega, show n + 3 ≠ 0 by omega, show n + 2 ≠ 0 by omega,
          show n + 1 ≠ 0 by omega, if_false, mul_zero, sub_zero] at this
        have e2 : (a (n + 2) : ℚ) = Def.pos (n + 2) := by exact_mod_cast ih (n + 2) (by omega)
        have e1 : (a (n + 1) : ℚ) = Def.pos (n + 1) := by exact_mod_cast ih (n + 1) (by omega)
        have e0 : (a n : ℚ) = Def.pos n := by exact_mod_cast ih n (by omega)
        rw [e2, e1, e0, q, q, q] at this
        rw [q]
        have e9 : (3 : ℚ) ^ (2 * (n + 3) + 1) = 729 * 3 ^ (2 * n + 1) := by
          rw [show 2 * (n + 3) + 1 = (2 * n + 1) + 6 by ring, pow_add]; norm_num; ring
        have e8 : (3 : ℚ) ^ (2 * (n + 2) + 1) = 81 * 3 ^ (2 * n + 1) := by
          rw [show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by ring, pow_add]; norm_num; ring
        have e7 : (3 : ℚ) ^ (2 * (n + 1) + 1) = 9 * 3 ^ (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; norm_num; ring
        rw [e8, e7] at this
        rw [e9]
        push_cast at this ⊢
        linarith
    exact_mod_cast goal

theorem main' : ∀ a : ℕ → ℕ, (PowerSeries.mk fun n => (a n : ℚ)) *
    ((1 - PowerSeries.X) ^ 2 * (1 - 9 * PowerSeries.X)) =
      2 * (1 - 3 * PowerSeries.X - 6 * PowerSeries.X ^ 2) → ∀ k : ℕ, A322469 (a k) = 4 ^ k := by
  intro a h k
  rw [gf_eq a h k, A_eq]
  exact Fischer.special k


end OMA.P338186

theorem OMA.solution : type_of% @OMA.S_oeis_a338186.main := OMA.P338186.main'
