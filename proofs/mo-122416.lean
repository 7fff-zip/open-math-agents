import OMAStatements.S_mo_122416

-- Proof for MathOverflow 122416 (Zykov's bound for triangles): remove a maximum clique A (size k) from S;
-- every outside vertex sees ≤ k-1 vertices of A and every outside edge has ≤ k-2 common neighbours in A,
-- which gives exactly the recursion of (k-1)(k-2)n³/k² for ordered triangles (and (k-1)n²/k for edges).

namespace OMA.P122416
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def a (x y : V) : ℕ := if G.Adj x y then 1 else 0
def t3 (x y z : V) : ℕ := if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0
def E2 (P Q : Finset V) : ℕ := ∑ x ∈ P, ∑ y ∈ Q, a G x y
def W (P Q R : Finset V) : ℕ := ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ R, t3 G x y z

theorem a_symm (x y : V) : a G x y = a G y x := by
  unfold a; simp only [G.adj_comm]

theorem t3_swap12 (x y z : V) : t3 G x y z = t3 G y x z := by
  unfold t3
  have : (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ↔ (G.Adj y x ∧ G.Adj y z ∧ G.Adj x z) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  simp only [this]

theorem t3_swap23 (x y z : V) : t3 G x y z = t3 G x z y := by
  unfold t3
  have : (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ↔ (G.Adj x z ∧ G.Adj x y ∧ G.Adj z y) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
  simp only [this]

theorem W_swap12 (P Q R : Finset V) : W G P Q R = W G Q P R := by
  unfold W; rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun z _ =>
    t3_swap12 G v u z

theorem W_swap23 (P Q R : Finset V) : W G P Q R = W G P R Q := by
  unfold W
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => t3_swap23 G x v u

theorem W_union1 (P P' Q R : Finset V) (h : Disjoint P P') :
    W G (P ∪ P') Q R = W G P Q R + W G P' Q R := by
  unfold W; rw [sum_union h]

theorem W_union2 (P Q Q' R : Finset V) (h : Disjoint Q Q') :
    W G P (Q ∪ Q') R = W G P Q R + W G P Q' R := by
  unfold W; rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_union h

theorem W_union3 (P Q R R' : Finset V) (h : Disjoint R R') :
    W G P Q (R ∪ R') = W G P Q R + W G P Q R' := by
  unfold W; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => sum_union h

theorem E2_union1 (P P' Q : Finset V) (h : Disjoint P P') :
    E2 G (P ∪ P') Q = E2 G P Q + E2 G P' Q := by
  unfold E2; rw [sum_union h]

theorem E2_union2 (P Q Q' : Finset V) (h : Disjoint Q Q') :
    E2 G P (Q ∪ Q') = E2 G P Q + E2 G P Q' := by
  unfold E2; rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_union h

theorem E2_swap (P Q : Finset V) : E2 G P Q = E2 G Q P := by
  unfold E2; rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => a_symm G v u

theorem sum_a (x : V) (A : Finset V) : ∑ y ∈ A, a G x y = #(A.filter (G.Adj x)) := by
  rw [card_filter]; rfl

/-- Triangles through `x` with the other two vertices in `A`. -/
theorem L1 (x : V) (A : Finset V) :
    ∑ y ∈ A, ∑ z ∈ A, t3 G x y z ≤ #(A.filter (G.Adj x)) * (#(A.filter (G.Adj x)) - 1) := by
  set d := #(A.filter (G.Adj x))
  calc ∑ y ∈ A, ∑ z ∈ A, t3 G x y z ≤ ∑ y ∈ A, (if G.Adj x y then d - 1 else 0) := by
        refine sum_le_sum fun y hy => ?_
        split_ifs with h
        · have e : ∑ z ∈ A, t3 G x y z = #(A.filter fun z => G.Adj x z ∧ G.Adj y z) := by
            rw [card_filter]
            exact sum_congr rfl fun z _ => by simp [t3, h]
          rw [e]
          have hy' : y ∈ A.filter (G.Adj x) := mem_filter.2 ⟨hy, h⟩
          rw [show d - 1 = #((A.filter (G.Adj x)).erase y) by rw [card_erase_of_mem hy']]
          apply card_le_card
          intro z hz
          rw [mem_filter] at hz
          rw [mem_erase, mem_filter]
          exact ⟨(G.ne_of_adj hz.2.2).symm, hz.1, hz.2.1⟩
        · exact le_of_eq (sum_eq_zero fun z _ => by simp [t3, h])
    _ = ∑ y ∈ A.filter (G.Adj x), (d - 1) := (sum_filter _ _).symm
    _ = d * (d - 1) := by rw [sum_const, smul_eq_mul]

theorem L2 (x y : V) (A : Finset V) :
    ∑ z ∈ A, t3 G x y z = a G x y * #(A.filter fun z => G.Adj x z ∧ G.Adj y z) := by
  unfold a
  split_ifs with h
  · rw [one_mul, card_filter]
    exact sum_congr rfl fun z _ => by simp [t3, h]
  · rw [zero_mul]
    exact sum_eq_zero fun z _ => by simp [t3, h]

theorem rr_nonneg (r : ℕ) (hr : 1 ≤ r) : 0 ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have : r = 1 := by omega
    subst this; norm_num
  · have : (2 : ℝ) ≤ r := by exact_mod_cast h
    nlinarith

open Classical in
theorem key : ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ r : ℕ, 1 ≤ r →
    (∀ U ⊆ S, ¬ G.IsNClique (r + 1) U) →
    (r : ℝ) * E2 G S S ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 ∧
    (r : ℝ) ^ 2 * W G S S S ≤ ((r : ℝ) - 1) * ((r : ℝ) - 2) * (n : ℝ) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS r hr hfree
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrr := rr_nonneg r hr
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp at hS; subst hS; simp [E2, W]
  -- the largest clique size `k` inside `S`
  set P : ℕ → Prop := fun j => ∃ U ⊆ S, G.IsNClique j U with hP
  have hP1 : P 1 := ⟨{v}, by simpa using hv, by simp⟩
  set k := Nat.findGreatest P r with hkdef
  have hk1 : 1 ≤ k := Nat.le_findGreatest hr hP1
  have hkr : k ≤ r := Nat.findGreatest_le r
  obtain ⟨A, hAS, hA⟩ : P k := Nat.findGreatest_spec hr hP1
  have hnot : ∀ U ⊆ S, ¬ G.IsNClique (k + 1) U := by
    intro U hU hc
    by_cases h : k + 1 ≤ r
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨U, hU, hc⟩
    · have : k = r := by omega
      rw [this] at hc; exact hfree U hU hc
  have hAk : A.card = k := hA.card_eq
  set B := S \ A with hBdef
  have hdisj : Disjoint A B := disjoint_sdiff
  have hSAB : S = A ∪ B := (union_sdiff_of_subset hAS).symm
  have hkn : k ≤ n := by rw [← hS, ← hAk]; exact card_le_card hAS
  set m := n - k with hm
  have hBcard : B.card = m := by rw [card_sdiff_of_subset hAS, hS, hAk]
  have hnm : (n : ℝ) = k + m := by rw [hm, Nat.cast_sub hkn]; ring
  -- `k = 1`: no edges at all
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk : k = 1 := by omega
    have noadj : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have h1 : G.IsNClique 1 ({y} : Finset V) := by simp
      have h2 := h1.insert (a := x) (fun b hb => by simp at hb; subst hb; exact hxy)
      refine hnot {x, y} ?_ (by rw [hk]; exact h2)
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hE : E2 G S S = 0 := by
      unfold E2
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [a, noadj x hx y hy]
    have hW : W G S S S = 0 := by
      unfold W
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z _ => by
        simp [t3, noadj x hx y hy]
    rw [hE, hW]
    constructor
    · simp only [Nat.cast_zero, mul_zero]; positivity
    · simp only [Nat.cast_zero, mul_zero]; exact mul_nonneg hrr (by positivity)
  -- `k ≥ 2`
  have ihB := ih m (by omega) B hBcard k hk1 (fun U hU => hnot U (hU.trans sdiff_subset))
  -- neighbourhood bounds
  have N1 : ∀ z ∈ B, #(A.filter (G.Adj z)) ≤ k - 1 := by
    intro z hz
    by_contra hcon
    have hsub : A.filter (G.Adj z) ⊆ A := filter_subset _ _
    have heq : A.filter (G.Adj z) = A := eq_of_subset_of_card_le hsub (by omega)
    have hzA : z ∉ A := (mem_sdiff.1 hz).2
    have hc := hA.insert (a := z) (fun b hb => by
      have : b ∈ A.filter (G.Adj z) := by rw [heq]; exact hb
      exact (mem_filter.1 this).2)
    exact hnot (insert z A) (insert_subset (mem_sdiff.1 hz).1 hAS) hc
  have N2 : ∀ y ∈ B, ∀ z ∈ B, G.Adj y z →
      #(A.filter fun x => G.Adj y x ∧ G.Adj z x) ≤ k - 2 := by
    intro y hy z hz hyz
    by_contra hcon
    obtain ⟨C, hCs, hCc⟩ := exists_subset_card_eq (s := A.filter fun x => G.Adj y x ∧ G.Adj z x)
      (n := k - 1) (by omega)
    have hCA : C ⊆ A := hCs.trans (filter_subset _ _)
    have hC : G.IsNClique (k - 1) C := ⟨hA.isClique.subset (by exact_mod_cast hCA), hCc⟩
    have hz' := hC.insert (a := z) (fun b hb => ((mem_filter.1 (hCs hb)).2).2)
    have hy' := hz'.insert (a := y) (fun b hb => by
      rcases mem_insert.1 hb with rfl | hb
      · exact hyz
      · exact ((mem_filter.1 (hCs hb)).2).1)
    have hk' : k - 1 + 1 + 1 = k + 1 := by omega
    rw [hk'] at hy'
    refine hnot _ ?_ hy'
    refine insert_subset (mem_sdiff.1 hy).1 (insert_subset (mem_sdiff.1 hz).1 (hCA.trans hAS))
  -- edge count
  have eAA : E2 G A A ≤ k * (k - 1) := by
    unfold E2
    calc ∑ x ∈ A, ∑ y ∈ A, a G x y ≤ ∑ x ∈ A, (k - 1) := by
          refine sum_le_sum fun x hx => ?_
          rw [sum_a, ← hAk, ← card_erase_of_mem hx]
          apply card_le_card
          intro y hy
          rw [mem_filter] at hy
          exact mem_erase.2 ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
      _ = k * (k - 1) := by rw [sum_const, smul_eq_mul, hAk]
  have eBA : E2 G B A ≤ m * (k - 1) := by
    unfold E2
    calc ∑ x ∈ B, ∑ y ∈ A, a G x y ≤ ∑ x ∈ B, (k - 1) :=
          sum_le_sum fun x hx => by rw [sum_a]; exact N1 x hx
      _ = m * (k - 1) := by rw [sum_const, smul_eq_mul, hBcard]
  have hE : E2 G S S = E2 G A A + 2 * E2 G B A + E2 G B B := by
    rw [hSAB, E2_union1 G _ _ _ hdisj, E2_union2 G _ _ _ hdisj, E2_union2 G _ _ _ hdisj,
      E2_swap G A B]
    ring
  -- triangle count
  have wAAA : W G A A A ≤ k * ((k - 1) * (k - 2)) := by
    unfold W
    calc ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, t3 G x y z ≤ ∑ x ∈ A, (k - 1) * (k - 2) := by
          refine sum_le_sum fun x hx => (L1 G x A).trans ?_
          have hd : #(A.filter (G.Adj x)) ≤ k - 1 := by
            rw [← hAk, ← card_erase_of_mem hx]
            apply card_le_card
            intro y hy
            rw [mem_filter] at hy
            exact mem_erase.2 ⟨(G.ne_of_adj hy.2).symm, hy.1⟩
          exact Nat.mul_le_mul hd (by omega)
      _ = k * ((k - 1) * (k - 2)) := by rw [sum_const, smul_eq_mul, hAk]
  have wBAA : W G B A A ≤ m * ((k - 1) * (k - 2)) := by
    unfold W
    calc ∑ x ∈ B, ∑ y ∈ A, ∑ z ∈ A, t3 G x y z ≤ ∑ x ∈ B, (k - 1) * (k - 2) := by
          refine sum_le_sum fun x hx => (L1 G x A).trans ?_
          have hd := N1 x hx
          exact Nat.mul_le_mul hd (by omega)
      _ = m * ((k - 1) * (k - 2)) := by rw [sum_const, smul_eq_mul, hBcard]
  have wBBA : W G B B A ≤ (k - 2) * E2 G B B := by
    unfold W E2
    calc ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ A, t3 G x y z ≤ ∑ x ∈ B, ∑ y ∈ B, (k - 2) * a G x y := by
          refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
          rw [L2]
          by_cases h : G.Adj x y
          · rw [mul_comm]; exact Nat.mul_le_mul_right _ (N2 x hx y hy h)
          · simp [a, h]
      _ = (k - 2) * ∑ x ∈ B, ∑ y ∈ B, a G x y := by rw [mul_sum]; simp_rw [mul_sum]
  have hW : W G S S S = W G A A A + 3 * W G B A A + 3 * W G B B A + W G B B B := by
    rw [hSAB, W_union1 G _ _ _ _ hdisj, W_union2 G _ _ _ _ hdisj, W_union2 G _ _ _ _ hdisj,
      W_union3 G _ _ _ _ hdisj, W_union3 G _ _ _ _ hdisj, W_union3 G _ _ _ _ hdisj,
      W_union3 G _ _ _ _ hdisj]
    have s1 : W G A A B = W G B A A := by rw [W_swap23, W_swap12]
    have s2 : W G A B A = W G B A A := by rw [W_swap12]
    have s3 : W G A B B = W G B B A := by rw [W_swap12, W_swap23]
    have s4 : W G B A B = W G B B A := by rw [W_swap23]
    rw [s1, s2, s3, s4]
    ring
  -- real arithmetic, first with `k`
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have c1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub hk2]; simp
  have eAA' : (E2 G A A : ℝ) ≤ k * (k - 1) := by rw [← c1]; exact_mod_cast eAA
  have eBA' : (E2 G B A : ℝ) ≤ m * (k - 1) := by rw [← c1]; exact_mod_cast eBA
  have wAAA' : (W G A A A : ℝ) ≤ k * ((k - 1) * (k - 2)) := by rw [← c1, ← c2]; exact_mod_cast wAAA
  have wBAA' : (W G B A A : ℝ) ≤ m * ((k - 1) * (k - 2)) := by rw [← c1, ← c2]; exact_mod_cast wBAA
  have wBBA' : (W G B B A : ℝ) ≤ (k - 2) * E2 G B B := by rw [← c2]; exact_mod_cast wBBA
  have hE' : (E2 G S S : ℝ) = E2 G A A + 2 * E2 G B A + E2 G B B := by rw [hE]; push_cast; ring
  have hW' : (W G S S S : ℝ) = W G A A A + 3 * W G B A A + 3 * W G B B A + W G B B B := by
    rw [hW]; push_cast; ring
  obtain ⟨ihE, ihW⟩ := ihB
  have hk0 : (0 : ℝ) < k := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have kE : (k : ℝ) * E2 G S S ≤ ((k : ℝ) - 1) * (n : ℝ) ^ 2 := by
    rw [hE', hnm]
    linarith [mul_le_mul_of_nonneg_left eAA' hk0.le, mul_le_mul_of_nonneg_left eBA' hk0.le]
  have kW : (k : ℝ) ^ 2 * W G S S S ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * (n : ℝ) ^ 3 := by
    rw [hW', hnm]
    have h3 : 0 ≤ 3 * (k : ℝ) * ((k : ℝ) - 2) := by
      have : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
      positivity
    have hEB : 3 * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) * E2 G B B) ≤
        3 * (k : ℝ) * ((k : ℝ) - 2) * (((k : ℝ) - 1) * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ihE h3
    have hk2' : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left wAAA' hk2', mul_le_mul_of_nonneg_left wBAA' hk2',
      mul_le_mul_of_nonneg_left wBBA' hk2']
  -- pass from `k` to `r ≥ k`
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have hE0 : (0 : ℝ) ≤ E2 G S S := Nat.cast_nonneg _
    have : (k : ℝ) * ((r : ℝ) * E2 G S S) ≤ (k : ℝ) * (((r : ℝ) - 1) * (n : ℝ) ^ 2) := by
      have h1 : (r : ℝ) * ((k : ℝ) * E2 G S S) ≤ (r : ℝ) * (((k : ℝ) - 1) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left kE (by linarith)
      have h2 : (r : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) * ((r : ℝ) - 1) := by linarith
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right h2 h3]
    exact le_of_mul_le_mul_left this hk0
  · have hW0 : (0 : ℝ) ≤ W G S S S := Nat.cast_nonneg _
    have hmono : ((k : ℝ) - 1) * ((k : ℝ) - 2) * (r : ℝ) ^ 2 ≤
        ((r : ℝ) - 1) * ((r : ℝ) - 2) * (k : ℝ) ^ 2 := by
      have e : ((r : ℝ) - 1) * ((r : ℝ) - 2) * (k : ℝ) ^ 2 -
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * (r : ℝ) ^ 2 =
          ((r : ℝ) - k) * (3 * r * k - 2 * r - 2 * k) := by ring
      have q1 : (0 : ℝ) ≤ (r : ℝ) * ((k : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      have q2 : (0 : ℝ) ≤ (k : ℝ) * ((r : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      have q3 : (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ ((r : ℝ) - k) * (3 * r * k - 2 * r - 2 * k) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hk2' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have : (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * W G S S S) ≤
        (k : ℝ) ^ 2 * (((r : ℝ) - 1) * ((r : ℝ) - 2) * (n : ℝ) ^ 3) := by
      have h1 : (r : ℝ) ^ 2 * ((k : ℝ) ^ 2 * W G S S S) ≤
          (r : ℝ) ^ 2 * (((k : ℝ) - 1) * ((k : ℝ) - 2) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left kW (by positivity)
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      linarith [mul_le_mul_of_nonneg_right hmono h3]
    exact le_of_mul_le_mul_left this hk2'

set_option maxHeartbeats 2000000 in
/-- Ordered triangles count at least six times the triangles. -/
theorem six_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * #(G.cliqueFinset 3) ≤ W G univ univ univ := by
  have hW : W G univ univ univ = #((univ ×ˢ univ ×ˢ univ : Finset (V × V × V)).filter
      fun q => G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2 ∧ G.Adj q.2.1 q.2.2) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product]; rfl
  rw [hW, card_eq_sum_card_fiberwise (f := fun q : V × V × V => ({q.1, q.2.1, q.2.2} : Finset V))
    (t := G.cliqueFinset 3)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    rw [mem_cliqueFinset_iff] at hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hs.card_eq
    obtain ⟨h1, h2, h3⟩ := is3Clique_triple_iff.1 hs
    have six : ({(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} :
        Finset (V × V × V)).card = 6 := by
      simp [card_insert_of_notMem, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
    rw [← six]
    apply card_le_card
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rw [mem_filter, mem_filter]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨by simp, h1, h2, h3⟩, rfl⟩
    · exact ⟨⟨by simp, h2, h1, h3.symm⟩, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨⟨by simp, h1.symm, h3, h2⟩, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨⟨by simp, h3, h1.symm, h2.symm⟩, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨⟨by simp, h2.symm, h3.symm, h1⟩, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨⟨by simp, h3.symm, h2.symm, h1.symm⟩,
        by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
  · intro q hq
    rw [Finset.mem_coe, mem_filter] at hq
    obtain ⟨-, h1, h2, h3⟩ := hq
    rw [Finset.mem_coe]
    exact mem_cliqueFinset_iff.2 (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

end OMA.P122416

open Classical SimpleGraph Finset OMA.P122416 in
theorem OMA.solution : type_of% @OMA.S_mo_122416.main := by
  intro n r hr G hG
  have hK := (key G n univ (by simp) r hr (fun U _ h => hG U h)).2
  have h6 : (6 : ℝ) * (G.cliqueFinset 3).card ≤ W G univ univ univ := by
    exact_mod_cast six_le G
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hch : (r.choose 3 : ℝ) * 6 = r * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
    rcases Nat.lt_or_ge r 3 with h | h
    · interval_cases r <;> simp <;> rfl
    · have := Nat.descFactorial_eq_factorial_mul_choose r 3
      simp [Nat.descFactorial, Nat.factorial] at this
      have e : ((r * (r - 1) * (r - 2) : ℕ) : ℝ) = r * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [← e]
      have : (r - 2) * ((r - 1) * r) = 6 * r.choose 3 := by linarith
      rw [show r * (r - 1) * (r - 2) = 6 * r.choose 3 by rw [← this]; ring]
      push_cast; ring
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have : (r.choose 3 : ℝ) * (n : ℝ) ^ 3 = r * ((r : ℝ) - 1) * ((r : ℝ) - 2) * (n : ℝ) ^ 3 / 6 := by
    rw [← hch]; ring
  rw [this]
  have h7 : (r : ℝ) ^ 2 * (6 * ((G.cliqueFinset 3).card : ℝ)) ≤ (r : ℝ) ^ 2 * W G univ univ univ :=
    mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left (h7.trans hK) hr0.le
  linarith
