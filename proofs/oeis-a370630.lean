import OMAStatements.S_oeis_a370630

-- Problem: oeis-a370630
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a370630.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A370630

open OMA.S_oeis_a370630

abbrev top := Nat.greatestFib
abbrev Z (x : ℕ) := (Nat.zeckendorf x).toFinset

theorem top_two {x : ℕ} (hx : 0 < x) : 2 ≤ top x :=
  Nat.le_greatestFib.mpr (by change 1 ≤ x; omega)

theorem top_mem {x : ℕ} (hx : 0 < x) : top x ∈ Z x := by
  change _ ∈ (Nat.zeckendorf x).toFinset
  rw [Nat.zeckendorf_of_pos hx]
  simp

theorem entry_le_sum (l : List ℕ) {k : ℕ} (h : k ∈ l) :
    Nat.fib k ≤ (l.map Nat.fib).sum := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · simp only [List.map_cons, List.sum_cons]
      exact (ih hm).trans (Nat.le_add_left _ _)

theorem mem_le_top {k x : ℕ} (h : k ∈ Z x) : k ≤ top x := by
  apply Nat.le_greatestFib.mpr
  simpa only [Nat.sum_zeckendorf_fib] using entry_le_sum _ (List.mem_toFinset.mp h)

theorem gap {x : ℕ} (hx : 0 < x) : top x - 1 ∉ Z x := by
  intro h
  have htwo := top_two hx
  have hm := List.mem_toFinset.mp h
  rw [Nat.zeckendorf_of_pos hx] at hm
  rcases List.mem_cons.mp hm with he | he
  · change top x - 1 = top x at he
    omega
  · have hb := mem_le_top (x := x - Nat.fib (top x)) (List.mem_toFinset.mpr he)
    have hc := Nat.greatestFib_sub_fib_greatestFib_le_greatestFib hx.ne'
    change top (x - Nat.fib (top x)) ≤ top x - 2 at hc
    omega

theorem pair_rep {j t : ℕ} (hj : 2 ≤ j) (ht : j + 2 ≤ t) :
    Nat.zeckendorf (Nat.fib t + Nat.fib j) = [t,j] := by
  have h : List.IsZeckendorfRep [t,j] := by
    simp [List.IsZeckendorfRep, ht, hj, List.isChain_cons_cons]
  simpa using Nat.zeckendorf_sum_fib h

theorem common_pair {x j t : ℕ} (hj : 2 ≤ j) (ht : j + 2 ≤ t)
    (h : (j ∈ Z x ∧ t ∉ Z x) ∨ (t ∈ Z x ∧ j ∉ Z x)) :
    common x (Nat.fib t + Nat.fib j) = 1 := by
  unfold common
  rw [pair_rep hj ht]
  change (Z x ∩ ([t,j] : List ℕ).toFinset).card = 1
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have e : Z x ∩ ([t,j] : List ℕ).toFinset = {j} := by
      ext k
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_singleton]
      simp only [Z, List.mem_toFinset] at h₁ h₂
      grind
    rw [e, Finset.card_singleton]
  · have e : Z x ∩ ([t,j] : List ℕ).toFinset = {t} := by
      ext k
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_singleton]
      simp only [Z, List.mem_toFinset] at h₁ h₂
      grind
    rw [e, Finset.card_singleton]

noncomputable def v (n : ℕ) := (f n).getD n 0

def eligible (n u : ℕ) : Prop := 0 < u ∧ u ∉ f n ∧ common (v n) u = 1

noncomputable def pick (n : ℕ) := sInf {u | eligible n u}

theorem f_succ (n : ℕ) : f (n+1) = f n ++ [pick n] := rfl

theorem f_len (n : ℕ) : (f n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f_succ, ih]

theorem boundary (l : List ℕ) (x : ℕ) : (l ++ [x]).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem v_succ (n : ℕ) : v (n+1) = pick n := by
  unfold v
  rw [f_succ, ← f_len n]
  exact boundary _ _

theorem prefix_mem (n u : ℕ) : u ∈ f n ↔ ∃ i ≤ n, v i = u := by
  induction n with
  | zero => simp [f, v, eq_comm]
  | succ n ih =>
    rw [f_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i,hi,e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n+1, le_rfl, (v_succ n).trans e.symm⟩
    · rintro ⟨i,hi,e⟩
      by_cases hi' : i ≤ n
      · exact Or.inl ⟨i, hi', e⟩
      · have he : i = n+1 := by omega
        exact Or.inr (e.symm.trans (he ▸ v_succ n))

theorem list_bound (l : List ℕ) {k : ℕ} (h : k ∈ l) : k ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem has_candidate {n : ℕ} (hx : 0 < v n) : ∃ u, eligible n u := by
  let j := top (v n)
  let M := (f n).foldr max 0
  let t := max (j+2) (top M + 1)
  have ht : j+2 ≤ t := le_max_left _ _
  have hgt : top M < t := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hbig := Nat.greatestFib_lt.mp hgt
  refine ⟨Nat.fib t + Nat.fib j, by omega, ?_, ?_⟩
  · intro h
    have hle : Nat.fib t + Nat.fib j ≤ M := list_bound _ h
    omega
  · apply common_pair (top_two hx) ht (Or.inl ⟨top_mem hx, ?_⟩)
    intro h
    have : t ≤ j := mem_le_top h
    omega

theorem v_pos (n : ℕ) : 0 < v n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : eligible n (pick n) := Nat.sInf_mem (s := {u | eligible n u}) (has_candidate ih)
    exact (v_succ n).symm ▸ h.1

theorem fresh (n : ℕ) : v (n+1) ∉ f n := by
  rw [v_succ]
  have h : eligible n (pick n) := Nat.sInf_mem (s := {u | eligible n u}) (has_candidate (v_pos n))
  exact h.2.1

theorem minimal {n u : ℕ} (h : eligible n u) : v (n+1) ≤ u := by
  rw [v_succ]
  exact Nat.sInf_le (s := {u | eligible n u}) h

theorem distinct {i j : ℕ} (h : i < j) : v i ≠ v j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro e
  exact fresh k ((prefix_mem k _).mpr ⟨i, by omega, e⟩)

theorem inj : Function.Injective v := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct h e).elim
  · exact h
  · exact (distinct h e.symm).elim

theorem measure_bound (v₀ w : ℕ → ℕ) (hv : Function.Injective v₀) (b : ℕ) :
    ∃ K, ∀ n, v₀ n < b → w n ≤ K := by
  induction b with
  | zero => exact ⟨0, fun n h => by omega⟩
  | succ b ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases he : ∃ i, v₀ i = b
    · obtain ⟨i,hi⟩ := he
      refine ⟨max K (w i), ?_⟩
      intro n hn
      by_cases hn' : v₀ n < b
      · exact (hK n hn').trans (le_max_left _ _)
      · have e : n = i := hv (by omega)
        rw [e]
        exact le_max_right _ _
    · refine ⟨K, ?_⟩
      intro n hn
      have hne : v₀ n ≠ b := fun e => he ⟨n,e⟩
      exact hK n (by omega)

theorem top_eventually (b : ℕ) : ∃ N, ∀ n ≥ N, b < top (v n) := by
  obtain ⟨K,hK⟩ := measure_bound v id inj (Nat.fib (b+1))
  refine ⟨K+1, ?_⟩
  intro n hn
  by_contra! hb
  have h := hK n (Nat.greatestFib_lt.mp (Nat.lt_succ_of_le hb))
  change n ≤ K at h
  omega

theorem large_ascent (b : ℕ) : ∃ n, b < top (v n) ∧ top (v n) < top (v (n+1)) := by
  obtain ⟨N,hN⟩ := top_eventually b
  by_contra h
  have hs (n : ℕ) (hn : N ≤ n) : top (v (n+1)) ≤ top (v n) := by
    by_contra! hlt
    exact h ⟨n,hN n hn,hlt⟩
  have hdown (t : ℕ) : top (v (N+t)) ≤ top (v N) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hs (N+t) (by omega)).trans ih
  obtain ⟨L,hL⟩ := top_eventually (top (v N))
  exact (not_lt_of_ge (hdown L)) (hL (N+L) (by omega))

theorem neighbor_bound {m : ℕ} (hm : 0 < m) (miss : ∀ i, v i ≠ m) :
    ∃ B, top m ≤ B ∧ ∀ i, common (v i) m = 1 → top (v i) ≤ B := by
  let w := fun i => v (i+1)
  have hw : Function.Injective w := by
    intro i j e
    have : i+1 = j+1 := inj e
    omega
  obtain ⟨K,hK⟩ := measure_bound w (fun i => top (v i)) hw m
  refine ⟨max (top m) K, le_max_left _ _, ?_⟩
  intro i hi
  have hnot : m ∉ f i := by
    intro h
    obtain ⟨k,_,hk⟩ := (prefix_mem i m).mp h
    exact miss k hk
  have hle := minimal (n := i) (u := m) ⟨hm,hnot,hi⟩
  exact (hK i (lt_of_le_of_ne hle (miss (i+1)))).trans (le_max_right _ _)

theorem all_hit {m : ℕ} (hm : 0 < m) : ∃ n, v n = m := by
  by_contra! miss
  obtain ⟨B,hB,hvisited⟩ := neighbor_bound hm miss
  obtain ⟨n,hs,hr⟩ := large_ascent (B+3)
  let s := top (v n)
  let j := top m
  change B+3 < s at hs
  change j ≤ B at hB
  have hj : 2 ≤ j := top_two hm
  let t := if j ∈ Z (v n) then s-1 else s
  have htr : s-1 ≤ t ∧ t ≤ s := by dsimp [t]; split <;> omega
  have ht : j+2 ≤ t := by omega
  let u := Nat.fib t + Nat.fib j
  have hc : common (v n) u = 1 := by
    apply common_pair hj ht
    by_cases h : j ∈ Z (v n)
    · exact Or.inl ⟨h, by simpa [t,h,s] using gap (v_pos n)⟩
    · exact Or.inr ⟨by simpa [t,h,s] using top_mem (v_pos n), h⟩
  have htout : t ∉ Z m := by
    intro h
    have : t ≤ j := mem_le_top h
    omega
  have hcm : common u m = 1 := by
    rw [show common u m = common m u by unfold common; rw [Finset.inter_comm]]
    exact common_pair hj ht (Or.inl ⟨top_mem hm,htout⟩)
  have hu : u ∉ f n := by
    intro h
    obtain ⟨k,_,e⟩ := (prefix_mem n u).mp h
    have hv := hvisited k (e ▸ hcm)
    rw [e] at hv
    have htu : t ≤ top u := Nat.le_greatestFib.mpr (Nat.le_add_right _ _)
    omega
  have hpos : 0 < Nat.fib j := Nat.fib_pos.mpr (by omega)
  have hmin := minimal (n := n) (u := u) ⟨by dsimp [u]; omega,hu,hc⟩
  have hlt : Nat.fib j < Nat.fib (s-1) := (Nat.fib_lt_fib hj).mpr (by omega)
  have hrec : Nat.fib (s-1+2) = Nat.fib (s-1) + Nat.fib (s-1+1) := Nat.fib_add_two
  rw [show s-1+2 = s+1 by omega, show s-1+1 = s by omega] at hrec
  have hsmall := Nat.fib_mono htr.2
  have hlarge : Nat.fib (s+1) ≤ v (n+1) := Nat.le_greatestFib.mp hr
  dsimp only [u] at hmin
  omega

end A370630

theorem OMA.solution : type_of% @OMA.S_oeis_a370630.main := by
  have eqv (i : ℕ) : OMA.S_oeis_a370630.a i = A370630.v (i-1) := rfl
  constructor
  · intro i j hi hj e
    rw [eqv,eqv] at e
    have h := A370630.inj e
    omega
  · intro m hm
    obtain ⟨n,h⟩ := A370630.all_hit hm
    exact ⟨n+1, by omega, by simpa [eqv] using h⟩
