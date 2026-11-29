import OMAStatements.S_oeis_a282715

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a282715

section Proof

private def B (r : ℕ) (w : List ℕ) : Finset ℕ :=
  (support w).filter (fun x => x % 3 = r)

private def v (w : List ℕ) : ℤ × ℤ × ℤ :=
  ((B 0 w).card, (B 1 w).card, (B 2 w).card)

private def tot (p : ℤ × ℤ × ℤ) : ℤ :=
  p.1 + p.2.1 + p.2.2

private def T (d : ℕ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match d with
  | 0 => (p.1 + p.2.1 + p.2.2, p.2.1, p.2.2)
  | 1 => (p.1, p.1 + p.2.1 + p.2.2, p.2.2)
  | _ => (p.1, p.2.1, p.1 + p.2.1 + p.2.2)

private def vN (n : ℕ) : ℤ × ℤ × ℤ :=
  v (Nat.digits 3 n)

private lemma tot_v (w : List ℕ) : tot (v w) = (support w).card := by
  have hunion : B 0 w ∪ B 1 w ∪ B 2 w = support w := by
    ext x
    simp only [B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨h, h0⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
  have hd01 : Disjoint (B 0 w) (B 1 w) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [B, Finset.mem_filter] at hx0 hx1
    omega
  have hd012 : Disjoint (B 0 w ∪ B 1 w) (B 2 w) := by
    rw [Finset.disjoint_left]
    intro x hx01 hx2
    simp only [B, Finset.mem_union, Finset.mem_filter] at hx01 hx2
    omega
  have hcard : (support w).card = (B 0 w).card + (B 1 w).card + (B 2 w).card := by
    rw [← hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  simp only [tot, v, hcard]
  push_cast
  ring

private lemma S_eq_tot (n : ℕ) : S n = tot (vN n) := by
  rw [S, vN, tot_v]

private lemma zero_mem_support (w : List ℕ) : 0 ∈ support w := by
  simp only [support, List.mem_toFinset, List.mem_map, List.mem_sublists']
  exact ⟨[], List.nil_sublist w, rfl⟩

private lemma support_cons (d : ℕ) (w : List ℕ) :
    support (d :: w) = support w ∪ (support w).image (fun x => d + 3 * x) := by
  ext y
  simp only [support, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map,
    List.mem_sublists']
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [List.sublist_cons_iff] at hu
    rcases hu with hu | ⟨u', rfl, hu'⟩
    · left
      exact ⟨u, hu, rfl⟩
    · right
      exact ⟨Nat.ofDigits 3 u', ⟨u', hu', rfl⟩, by simp [Nat.ofDigits_cons]⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨x, ⟨u, hu, rfl⟩, rfl⟩)
    · exact ⟨u, hu.cons d, rfl⟩
    · exact ⟨d :: u, hu.cons_cons d, by simp [Nat.ofDigits_cons]⟩

private lemma B_cons_ne {d r : ℕ} (hd : d < 3) (hne : r ≠ d) (w : List ℕ) :
    B r (d :: w) = B r w := by
  ext y
  simp only [B, support_cons, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hy | ⟨x, _, rfl⟩, hmod⟩
    · exact ⟨hy, hmod⟩
    · omega
  · rintro ⟨hy, hmod⟩
    exact ⟨Or.inl hy, hmod⟩

private lemma B_cons_eq {d : ℕ} (hd : d < 3) {w : List ℕ} (hw : ∀ c ∈ w, c < 3) :
    B d (d :: w) = (support w).image (fun x => d + 3 * x) := by
  ext y
  simp only [B, support_cons, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hy | himg, hmod⟩
    · simp only [support, List.mem_toFinset, List.mem_map, List.mem_sublists'] at hy
      rcases hy with ⟨u, hu, rfl⟩
      cases u with
      | nil =>
        simp only [Nat.ofDigits_nil] at hmod ⊢
        have hd0 : d = 0 := by omega
        subst hd0
        exact ⟨0, zero_mem_support w, by simp⟩
      | cons c u' =>
        have hc_mem : c ∈ w := hu.subset (by simp)
        have hc : c < 3 := hw c hc_mem
        have hu' : u'.Sublist w := List.Sublist.trans (List.sublist_cons_self c u') hu
        simp only [Nat.ofDigits_cons] at hmod ⊢
        have hcd : c = d := by omega
        subst hcd
        refine ⟨Nat.ofDigits 3 u', ?_, rfl⟩
        simp only [support, List.mem_toFinset, List.mem_map, List.mem_sublists']
        exact ⟨u', hu', rfl⟩
    · exact himg
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩

private lemma card_image_affine (d : ℕ) (s : Finset ℕ) :
    (s.image (fun x => d + 3 * x)).card = s.card :=
  Finset.card_image_of_injective s (fun _ _ h => by omega)

private lemma v_cons {d : ℕ} (hd : d < 3) {w : List ℕ} (hw : ∀ c ∈ w, c < 3) :
    v (d :: w) = T d (v w) := by
  have htot : ((support w).card : ℤ) = (B 0 w).card + (B 1 w).card + (B 2 w).card := by
    simpa [tot, v] using (tot_v w).symm
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · simp only [v, T]
    rw [B_cons_eq (by omega) hw, B_cons_ne (by omega) (by omega),
      B_cons_ne (by omega) (by omega), card_image_affine, htot]
  · simp only [v, T]
    rw [B_cons_ne (by omega) (by omega), B_cons_eq (by omega) hw,
      B_cons_ne (by omega) (by omega), card_image_affine, htot]
  · simp only [v, T]
    rw [B_cons_ne (by omega) (by omega), B_cons_ne (by omega) (by omega),
      B_cons_eq (by omega) hw, card_image_affine, htot]

private lemma vN_zero : vN 0 = (1, 0, 0) := by
  have h0 : B 0 [] = {0} := by decide
  have h1 : B 1 [] = ∅ := by decide
  have h2 : B 2 [] = ∅ := by decide
  simp [vN, v, h0, h1, h2]

private lemma vN_mul_three_add (n : ℕ) {d : ℕ} (hd : d < 3) :
    vN (3 * n + d) = T d (vN n) := by
  by_cases h0 : 3 * n + d = 0
  · have hn : n = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hn; subst hd0
    simp [vN_zero, T]
  · have hdig : Nat.digits 3 (3 * n + d) = d :: Nat.digits 3 n := by
      rw [Nat.digits_def' (by norm_num : 1 < 3) (by omega : 0 < 3 * n + d)]
      have hmod : (3 * n + d) % 3 = d := by omega
      have hdiv : (3 * n + d) / 3 = n := by omega
      rw [hmod, hdiv]
    rw [vN, hdig, v_cons hd (fun c hc => Nat.digits_lt_base (by norm_num) hc), ← vN]

private lemma vN_1 : vN 1 = (1, 1, 0) := by
  simpa [vN_zero, T] using vN_mul_three_add 0 (d := 1) (by omega)

private lemma vN_2 : vN 2 = (1, 0, 1) := by
  simpa [vN_zero, T] using vN_mul_three_add 0 (d := 2) (by omega)

private lemma vN_3 : vN 3 = (2, 1, 0) := by
  simpa [vN_1, T] using vN_mul_three_add 1 (d := 0) (by omega)

private lemma vN_4 : vN 4 = (1, 2, 0) := by
  simpa [vN_1, T] using vN_mul_three_add 1 (d := 1) (by omega)

private lemma vN_5 : vN 5 = (1, 1, 2) := by
  simpa [vN_1, T] using vN_mul_three_add 1 (d := 2) (by omega)

private lemma vN_6 : vN 6 = (2, 0, 1) := by
  simpa [vN_2, T] using vN_mul_three_add 2 (d := 0) (by omega)

private lemma vN_7 : vN 7 = (1, 2, 1) := by
  simpa [vN_2, T] using vN_mul_three_add 2 (d := 1) (by omega)

private lemma vN_8 : vN 8 = (1, 0, 2) := by
  simpa [vN_2, T] using vN_mul_three_add 2 (d := 2) (by omega)

private def M : ℕ → ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, _, p => p
  | k + 1, r, p => T (r % 3) (M k (r / 3) p)

private lemma vN_shift (k : ℕ) : ∀ m r : ℕ, r < 3 ^ k →
    vN (m * 3 ^ k + r) = M k r (vN m) := by
  induction k with
  | zero =>
    intro m r hr
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [M]
  | succ k ih =>
    intro m r hr
    have hq : r / 3 < 3 ^ k := by
      rw [pow_succ] at hr
      omega
    have heq : m * 3 ^ (k + 1) + r = 3 * (m * 3 ^ k + r / 3) + r % 3 := by
      have hmul : m * 3 ^ (k + 1) = 3 * (m * 3 ^ k) := by ring
      omega
    rw [heq, vN_mul_three_add _ (Nat.mod_lt r (by omega)), ih m (r / 3) hq]
    rfl

private lemma T_add (d : ℕ) (p q : ℤ × ℤ × ℤ) : T d (p + q) = T d p + T d q := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a', b', c'⟩
  match d with
  | 0 => simp only [T, Prod.mk_add_mk]; ext <;> ring
  | 1 => simp only [T, Prod.mk_add_mk]; ext <;> ring
  | _ + 2 => simp only [T, Prod.mk_add_mk]; ext <;> ring

private lemma T_sub (d : ℕ) (p q : ℤ × ℤ × ℤ) : T d (p - q) = T d p - T d q := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a', b', c'⟩
  match d with
  | 0 => simp only [T, Prod.mk_sub_mk]; ext <;> ring
  | 1 => simp only [T, Prod.mk_sub_mk]; ext <;> ring
  | _ + 2 => simp only [T, Prod.mk_sub_mk]; ext <;> ring

private lemma T_smul (d : ℕ) (s : ℤ) (p : ℤ × ℤ × ℤ) : T d (s • p) = s • T d p := by
  rcases p with ⟨a, b, c⟩
  match d with
  | 0 => simp only [T, Prod.smul_mk, smul_eq_mul]; ext <;> ring
  | 1 => simp only [T, Prod.smul_mk, smul_eq_mul]; ext <;> ring
  | _ + 2 => simp only [T, Prod.smul_mk, smul_eq_mul]; ext <;> ring

private lemma M_add (k : ℕ) : ∀ r p q, M k r (p + q) = M k r p + M k r q := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih => intro r p q; simp [M, ih, T_add]

private lemma M_sub (k : ℕ) : ∀ r p q, M k r (p - q) = M k r p - M k r q := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih => intro r p q; simp [M, ih, T_sub]

private lemma M_smul (k : ℕ) : ∀ (r : ℕ) (s : ℤ) (p : ℤ × ℤ × ℤ),
    M k r (s • p) = s • M k r p := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih => intro r s p; simp only [M, ih, T_smul]

private lemma tot_add (p q : ℤ × ℤ × ℤ) : tot (p + q) = tot p + tot q := by
  simp [tot]; ring

private lemma tot_sub (p q : ℤ × ℤ × ℤ) : tot (p - q) = tot p - tot q := by
  simp [tot]; ring

private lemma tot_smul (c : ℤ) (p : ℤ × ℤ × ℤ) : tot (c • p) = c * tot p := by
  simp [tot]; ring

private def swap (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.2.2, p.2.1, p.1)

private lemma tot_swap (p : ℤ × ℤ × ℤ) : tot (swap p) = tot p := by
  simp [tot, swap]; ring

private lemma T_swap {d : ℕ} (hd : d < 3) (p : ℤ × ℤ × ℤ) :
    T (2 - d) (swap p) = swap (T d p) := by
  rcases p with ⟨a, b, c⟩
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · show (c, b, c + b + a) = (c, b, a + b + c)
    ext <;> ring
  · show (c, c + b + a, a) = (c, a + b + c, a)
    ext <;> ring
  · show (c + b + a, b, a) = (a + b + c, b, a)
    ext <;> ring

private lemma M_compl (k : ℕ) : ∀ r : ℕ, r < 3 ^ k → ∀ p : ℤ × ℤ × ℤ,
    M k (3 ^ k - 1 - r) (swap p) = swap (M k r p) := by
  induction k with
  | zero =>
    intro r hr p
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    rfl
  | succ k ih =>
    intro r hr p
    have hq : r / 3 < 3 ^ k := by
      rw [pow_succ] at hr
      omega
    have hdiv : (3 ^ (k + 1) - 1 - r) / 3 = 3 ^ k - 1 - r / 3 := by
      rw [pow_succ] at hr ⊢
      omega
    have hmod : (3 ^ (k + 1) - 1 - r) % 3 = 2 - r % 3 := by
      rw [pow_succ] at hr ⊢
      omega
    simp only [M, hdiv, hmod]
    rw [ih (r / 3) hq p, T_swap (Nat.mod_lt r (by omega))]

end Proof

end OMA.S_oeis_a282715

open OMA.S_oeis_a282715 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282715.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [S_eq_tot, vN_zero, vN_1, vN_2, tot]
  · intro n
    have h30 : vN (3 * n) = T 0 (vN n) := by simpa using vN_mul_three_add n (d := 0) (by omega)
    have h31 : vN (3 * n + 1) = T 1 (vN n) := vN_mul_three_add n (d := 1) (by omega)
    have h32 : vN (3 * n + 2) = T 2 (vN n) := vN_mul_three_add n (d := 2) (by omega)
    have h90 : vN (9 * n) = T 0 (T 0 (vN n)) := by
      have : 9 * n = 3 * (3 * n) + 0 := by omega
      rw [this, vN_mul_three_add _ (by omega), h30]
    have h91 : vN (9 * n + 1) = T 1 (T 0 (vN n)) := by
      have : 9 * n + 1 = 3 * (3 * n) + 1 := by omega
      rw [this, vN_mul_three_add _ (by omega), h30]
    have h93 : vN (9 * n + 3) = T 0 (T 1 (vN n)) := by
      have : 9 * n + 3 = 3 * (3 * n + 1) + 0 := by omega
      rw [this, vN_mul_three_add _ (by omega), h31]
    have h94 : vN (9 * n + 4) = T 1 (T 1 (vN n)) := by
      have : 9 * n + 4 = 3 * (3 * n + 1) + 1 := by omega
      rw [this, vN_mul_three_add _ (by omega), h31]
    have h96 : vN (9 * n + 6) = T 0 (T 2 (vN n)) := by
      have : 9 * n + 6 = 3 * (3 * n + 2) + 0 := by omega
      rw [this, vN_mul_three_add _ (by omega), h32]
    have h97 : vN (9 * n + 7) = T 1 (T 2 (vN n)) := by
      have : 9 * n + 7 = 3 * (3 * n + 2) + 1 := by omega
      rw [this, vN_mul_three_add _ (by omega), h32]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [S_eq_tot, h30, h31, h32, h90, h91, h93, h94, h96, h97, T, tot] <;> ring
  · intro k r hr
    have h0 : vN r = M k r (vN 0) := by simpa using vN_shift k 0 r hr
    have h1 : vN (3 ^ k + r) = M k r (vN 1) := by simpa using vN_shift k 1 r hr
    have h2 : vN (2 * 3 ^ k + r) = M k r (vN 2) := vN_shift k 2 r hr
    have h3 : vN (3 * 3 ^ k + r) = M k r (vN 3) := vN_shift k 3 r hr
    have h4 : vN (4 * 3 ^ k + r) = M k r (vN 4) := vN_shift k 4 r hr
    have h5 : vN (5 * 3 ^ k + r) = M k r (vN 5) := vN_shift k 5 r hr
    have h6 : vN (6 * 3 ^ k + r) = M k r (vN 6) := vN_shift k 6 r hr
    have h7 : vN (7 * 3 ^ k + r) = M k r (vN 7) := vN_shift k 7 r hr
    have h8 : vN (8 * 3 ^ k + r) = M k r (vN 8) := vN_shift k 8 r hr
    have hv3 : vN 3 = vN 1 + vN 0 := by simp [vN_zero, vN_1, vN_3]
    have hv4 : vN 4 = (2 : ℤ) • vN 1 - vN 0 := by simp [vN_zero, vN_1, vN_4]
    have hv5 : vN 5 = vN 1 + (2 : ℤ) • vN 2 - (2 : ℤ) • vN 0 := by
      simp [vN_zero, vN_1, vN_2, vN_5]
    have hv6 : vN 6 = vN 2 + vN 0 := by simp [vN_zero, vN_2, vN_6]
    have hv7 : vN 7 = vN 2 + (2 : ℤ) • vN 1 - (2 : ℤ) • vN 0 := by
      simp [vN_zero, vN_1, vN_2, vN_7]
    have hv8 : vN 8 = (2 : ℤ) • vN 2 - vN 0 := by simp [vN_zero, vN_2, vN_8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [S_eq_tot, h3, h1, h0, hv3, M_add, tot_add]
    · simp only [S_eq_tot, h4, h1, h0, hv4, M_sub, M_smul, tot_sub, tot_smul]
    · simp only [S_eq_tot, h5, h1, h2, h0, hv5, M_add, M_sub, M_smul, tot_add, tot_sub, tot_smul]
    · simp only [S_eq_tot, h6, h2, h0, hv6, M_add, tot_add]
    · simp only [S_eq_tot, h7, h2, h1, h0, hv7, M_add, M_sub, M_smul, tot_add, tot_sub, tot_smul]
    · simp only [S_eq_tot, h8, h2, h0, hv8, M_sub, M_smul, tot_sub, tot_smul]
  · intro k r hr
    have hcomp : 3 ^ k - 1 - r < 3 ^ k := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      omega
    have hswap2 : swap (vN 2) = vN 2 := by simp [vN_2, swap]
    rw [S_eq_tot, S_eq_tot, vN_shift k 2 r hr, vN_shift k 2 (3 ^ k - 1 - r) hcomp]
    conv_rhs => rw [← hswap2]
    rw [M_compl k r hr (vN 2), tot_swap]
