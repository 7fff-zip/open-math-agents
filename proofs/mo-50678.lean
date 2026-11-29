import OMAStatements.S_mo_50678
import Mathlib

open OMA.S_mo_50678

theorem OMA.solution : type_of% @OMA.S_mo_50678.main := by
  classical
  intro m x _ _ rec
  dsimp only
  let B := 3 * 2^m
  let T := m+B
  let test := (Finset.Icc 1 B).filter fun p => ∀ i : Fin (m+1), x (T+i.val+p) = x (T+i.val)
  have extend (u v : ℕ) (h : ∀ j ≤ m, x (u+j) = x (v+j)) :
      ∀ j, x (u+j) = x (v+j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j ≤ m
      · exact h j hj
      let n := j-(m+1)
      have hn : j = n+m+1 := by dsimp [n]; omega
      have a := rec (u+n)
      have b := rec (v+n)
      have h₁ := ih (n+m) (by omega)
      have h₂ := ih n (by omega)
      simpa only [Nat.add_assoc, ← hn] using
        (a.trans ((congrArg₂ (· + ·) (by simpa [Nat.add_assoc] using h₁)
          (congrArg (fun z : ZMod 3 => z^2) h₂)).trans b.symm))
  have next (n : ℕ) : x (m+n+1) = x (m+n) ∨ x (m+n+1) = x (m+n)+1 := by
    have hs : ∀ z : ZMod 3, z^2 = 0 ∨ z^2 = 1 := by decide
    have h := rec n
    rw [Nat.add_comm n m] at h
    rcases hs (x n) with h0 | h1 <;> simp_all
  let code (n : Fin (B+1)) : ZMod 3 × (Fin m → Bool) :=
    (x (m+n.val), fun i => decide (x (m+(n.val+i.val)+1) = x (m+(n.val+i.val))))
  have hc : Fintype.card (ZMod 3 × (Fin m → Bool)) < Fintype.card (Fin (B+1)) := by
    simp [B]
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  have rep : ∃ u v : Fin (B+1), u < v ∧ code u = code v := by
    rcases lt_or_gt_of_ne hab with hh | hh
    · exact ⟨a,b,hh,he⟩
    · exact ⟨b,a,hh,he.symm⟩
  obtain ⟨u,v,huv,heq⟩ := rep
  have hwin : ∀ j ≤ m, x (m+u.val+j) = x (m+v.val+j) := by
    intro j
    induction j with
    | zero => intro _; simpa [code] using congrArg Prod.fst heq
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hh := congrFun (congrArg Prod.snd heq) (⟨j, by omega⟩ : Fin m)
      have h1 := next (u.val+j)
      have h2 := next (v.val+j)
      simp only [code, decide_eq_decide, Nat.add_assoc] at hh
      simp only [Nat.add_assoc] at hprev h1 h2 ⊢
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> grind
  have hrep := extend (m+u.val) (m+v.val) hwin
  let p := v.val - u.val
  have hp : 0 < p := Nat.sub_pos_of_lt huv
  have hper (j : ℕ) : x (T+j+p) = x (T+j) := by
    have hh := (hrep (B-u.val+j)).symm
    have hu := u.isLt
    have hv := v.isLt
    dsimp [T,p] at *
    convert hh using 2 <;> omega
  have hpB : p ≤ B := by dsimp [p]; have := v.isLt; omega
  have mem : p ∈ test := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp,hpB⟩, fun i => hper i.val⟩
  let hne : test.Nonempty := ⟨p,mem⟩
  let a := test.min' hne
  obtain ⟨ha,hat⟩ := Finset.mem_filter.mp (test.min'_mem hne)
  have ha' := Finset.mem_Icc.mp ha
  have haPer (j : ℕ) : x (T+j+a) = x (T+j) := by
    have hh := extend (T+a) T (fun i hi => by
      simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using hat (⟨i,by omega⟩ : Fin (m+1))) j
    simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using hh
  refine ⟨hne, ⟨⟨ha'.1,T,haPer⟩, ?_⟩, ha'.2⟩
  rintro q ⟨hq,n,hqper⟩
  change a ≤ q
  by_cases hqb : q ≤ B
  · apply test.min'_le
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hq,hqb⟩, ?_⟩
    intro i
    have cycle (l j : ℕ) : x (T+j+l*p) = x (T+j) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (by simpa [Nat.add_assoc] using hper (j+l*p) : x (T+j+l*p+p) = x (T+j+l*p)).trans ih
    have far : n ≤ T+i.val+n*p := by nlinarith
    have hh := hqper (T+i.val+n*p-n)
    rw [Nat.add_sub_cancel' far] at hh
    calc
      x (T+i.val+q) = x (T+(i.val+q)+n*p) := by simpa [Nat.add_assoc] using (cycle n (i.val+q)).symm
      _ = x (T+i.val+n*p) := by convert hh using 2 <;> omega
      _ = x (T+i.val) := cycle n i.val
  · exact ha'.2.trans (by omega)
