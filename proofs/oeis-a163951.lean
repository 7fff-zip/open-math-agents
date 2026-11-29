import OMAStatements.S_oeis_a163951
import Mathlib

/-- Binomial identity: `∑ C(s,a) a x^a y^(s-a) = s x (x+y)^(s-1)`. -/
theorem OMA.binom_identity (s x y : ℕ) :
    ∑ a ∈ Finset.range (s + 1), s.choose a * (x ^ a * a * y ^ (s - a))
      = s * x * (x + y) ^ (s - 1) := by
  cases s with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h1 : (m + 1) * m.choose b = (m + 1).choose (b + 1) * (b + 1) := Nat.add_one_mul_choose_eq m b
    have h2 : m + 1 - (b + 1) = m - b := by omega
    rw [h2]
    calc (m + 1).choose (b + 1) * (x ^ (b + 1) * (b + 1) * y ^ (m - b))
        = ((m + 1).choose (b + 1) * (b + 1)) * (x ^ (b + 1) * y ^ (m - b)) := by ring
      _ = ((m + 1) * m.choose b) * (x ^ (b + 1) * y ^ (m - b)) := by rw [h1]
      _ = (m + 1) * x * (x ^ b * y ^ (m - b) * (m.choose b)) := by ring

open Classical in
/-- Forest-like maps: the identity off `S`, mapping `S` into `S ∪ T`, such that no nonempty
subset of `S` is invariant (so every point of `S` is eventually absorbed by `T`). -/
noncomputable def OMA.FS {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    Finset (α → α) :=
  Finset.univ.filter (fun g => (∀ x, x ∉ S → g x = x) ∧ (∀ x ∈ S, g x ∈ S ∪ T) ∧
    (∀ B : Finset α, B ⊆ S → B.Nonempty → ∃ x ∈ B, g x ∉ B))

theorem OMA.mem_FS {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) (g : α → α) :
    g ∈ OMA.FS S T ↔ (∀ x, x ∉ S → g x = x) ∧ (∀ x ∈ S, g x ∈ S ∪ T) ∧
      (∀ B : Finset α, B ⊆ S → B.Nonempty → ∃ x ∈ B, g x ∉ B) := by
  unfold OMA.FS
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- The fibre of `FS S T` over a prescribed set `A` of points sent directly into `T`. -/
theorem OMA.FS_fiber {α : Type} [Fintype α] [DecidableEq α] (S T A : Finset α)
    (hST : Disjoint S T) (hA : A ⊆ S) :
    ((OMA.FS S T).filter (fun g => S.filter (fun x => g x ∈ T) = A)).card
      = T.card ^ A.card * (OMA.FS (S \ A) A).card := by
  have hP : (Fintype.piFinset (fun x : α => if x ∈ A then T else {x})).card
      = T.card ^ A.card := by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [← hP, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun g => (fun x => if x ∈ A then g x else x, fun x => if x ∈ A then x else g x))
    (fun p => fun x => if x ∈ A then p.1 x else p.2 x) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_filter, OMA.mem_FS] at hg
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg
    have hAT : ∀ x, x ∈ A ↔ x ∈ S ∧ g x ∈ T := by
      intro x; rw [← h4, Finset.mem_filter]
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, OMA.mem_FS]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ A
      · rw [if_pos hx, if_pos hx]; exact ((hAT x).1 hx).2
      · rw [if_neg hx, if_neg hx]; exact Finset.mem_singleton_self x
    · intro x hx
      by_cases hxA : x ∈ A
      · rw [if_pos hxA]
      · have hxS : x ∉ S := fun hxS => hx (Finset.mem_sdiff.2 ⟨hxS, hxA⟩)
        rw [if_neg hxA]; exact h1 x hxS
    · intro x hx
      obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.1 hx
      rw [if_neg hxA]
      have hgT : g x ∉ T := fun h => hxA ((hAT x).2 ⟨hxS, h⟩)
      have hgS : g x ∈ S := by
        rcases Finset.mem_union.1 (h2 x hxS) with h | h
        · exact h
        · exact absurd h hgT
      by_cases hgA : g x ∈ A
      · exact Finset.mem_union_right _ hgA
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hgS, hgA⟩)
    · intro B hB hBne
      obtain ⟨x, hxB, hgx⟩ := h3 B (hB.trans Finset.sdiff_subset) hBne
      refine ⟨x, hxB, ?_⟩
      have hxA : x ∉ A := (Finset.mem_sdiff.1 (hB hxB)).2
      rw [if_neg hxA]; exact hgx
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, OMA.mem_FS] at hp
    obtain ⟨hh, h1, h2, h3⟩ := hp
    have hhA : ∀ x ∈ A, p.1 x ∈ T := by
      intro x hx; have := hh x; rw [if_pos hx] at this; exact this
    have hgS : ∀ x, x ∈ S → x ∉ A → p.2 x ∈ S := by
      intro x hxS hxA
      rcases Finset.mem_union.1 (h2 x (Finset.mem_sdiff.2 ⟨hxS, hxA⟩)) with h | h
      · exact (Finset.mem_sdiff.1 h).1
      · exact hA h
    rw [Finset.mem_coe, Finset.mem_filter, OMA.mem_FS]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      have hxA : x ∉ A := fun h => hx (hA h)
      simp only [if_neg hxA]
      exact h1 x (fun h => hx (Finset.mem_sdiff.1 h).1)
    · intro x hx
      by_cases hxA : x ∈ A
      · simp only [if_pos hxA]; exact Finset.mem_union_right _ (hhA x hxA)
      · simp only [if_neg hxA]; exact Finset.mem_union_left _ (hgS x hx hxA)
    · intro B hB hBne
      by_cases hBA : ∃ x ∈ B, x ∈ A
      · obtain ⟨x, hxB, hxA⟩ := hBA
        refine ⟨x, hxB, ?_⟩
        simp only [if_pos hxA]
        intro hc
        exact Finset.disjoint_left.1 hST (hB hc) (hhA x hxA)
      · have hBA : ∀ x ∈ B, x ∉ A := fun x hx hxA => hBA ⟨x, hx, hxA⟩
        have hB' : B ⊆ S \ A := fun x hx => Finset.mem_sdiff.2 ⟨hB hx, hBA x hx⟩
        obtain ⟨x, hxB, hgx⟩ := h3 B hB' hBne
        refine ⟨x, hxB, ?_⟩
        simp only [if_neg (hBA x hxB)]; exact hgx
    · ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hgT⟩
        by_contra hxA
        simp only [if_neg hxA] at hgT
        exact Finset.disjoint_left.1 hST (hgS x hxS hxA) hgT
      · intro hxA
        refine ⟨hA hxA, ?_⟩
        simp only [if_pos hxA]; exact hhA x hxA
  · intro g hg
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, OMA.mem_FS] at hp
    obtain ⟨hh, h1, h2, h3⟩ := hp
    refine Prod.ext ?_ ?_
    · funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · have := hh x
        rw [if_neg hx, Finset.mem_singleton] at this
        simp [hx, this]
    · funext x
      by_cases hx : x ∈ A
      · have := h1 x (fun h => (Finset.mem_sdiff.1 h).2 hx)
        simp [hx, this]
      · simp [hx]

/-- Recursion: classify a forest-like map by the set `A` of points of `S` sent directly into `T`. -/
theorem OMA.FS_rec {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) (hST : Disjoint S T) :
    (OMA.FS S T).card = ∑ A ∈ S.powerset, T.card ^ A.card * (OMA.FS (S \ A) A).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : α → α => S.filter (fun x => g x ∈ T))
    (t := S.powerset)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    exact OMA.FS_fiber S T A hST (Finset.mem_powerset.1 hA)
  · intro g _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)

/-- Counting forest-like maps: `|FS S T| (s + t) = t (s + t)^s`. -/
theorem OMA.FS_card {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (s : ℕ) (S T : Finset α), S.card = s → Disjoint S T →
      (OMA.FS S T).card * (S.card + T.card) = T.card * (S.card + T.card) ^ S.card := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro S T hS hST
    rcases Nat.eq_zero_or_pos s with hs | hs
    · have hSe : S = ∅ := Finset.card_eq_zero.1 (hS.trans hs)
      subst hSe
      have hid : OMA.FS (∅ : Finset α) T = {id} := by
        ext g
        rw [OMA.mem_FS, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _, _⟩
          funext x
          exact h1 x (Finset.notMem_empty x)
        · rintro rfl
          refine ⟨fun x _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), ?_⟩
          intro B hB hBne
          exact absurd (Finset.subset_empty.1 hB) hBne.ne_empty
      rw [hid]
      simp
    · have key : ∀ A ∈ S.powerset,
          (OMA.FS (S \ A) A).card * s = A.card * s ^ (s - A.card) := by
        intro A hA
        have hAS := Finset.mem_powerset.1 hA
        have hcard : (S \ A).card + A.card = s := by
          rw [Finset.card_sdiff_add_card_eq_card hAS, hS]
        rcases Finset.eq_empty_or_nonempty A with hAe | hAne
        · subst hAe
          have hemp : OMA.FS (S \ ∅) (∅ : Finset α) = ∅ := by
            rw [Finset.sdiff_empty]
            ext g
            rw [OMA.mem_FS]
            simp only [Finset.notMem_empty, iff_false]
            rintro ⟨_, h2, h3⟩
            have hSne : S.Nonempty := by
              rw [← Finset.card_pos, hS]; exact hs
            obtain ⟨x, hx, hgx⟩ := h3 S (Finset.Subset.refl S) hSne
            have := h2 x hx
            rw [Finset.union_empty] at this
            exact hgx this
          rw [hemp]; simp
        · have hpos : 0 < A.card := Finset.card_pos.2 hAne
          have hlt : (S \ A).card < s := by omega
          have h := ih (S \ A).card hlt (S \ A) A rfl Finset.sdiff_disjoint
          rw [hcard] at h
          have h2 : (S \ A).card = s - A.card := by omega
          rw [h2] at h
          exact h
      have hrec := OMA.FS_rec S T hST
      have hsum : (OMA.FS S T).card * s = s * T.card * (T.card + s) ^ (s - 1) := by
        rw [hrec, Finset.sum_mul, ← OMA.binom_identity s T.card s]
        have h := Finset.sum_powerset_apply_card (α := ℕ)
          (f := fun a => T.card ^ a * a * s ^ (s - a)) (x := S)
        rw [hS] at h
        simp only [smul_eq_mul] at h
        rw [← h]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [mul_assoc, key A hA]
        ring
      rw [hS]
      have hfin : (OMA.FS S T).card * (s + T.card) * s = T.card * (s + T.card) ^ s * s := by
        calc (OMA.FS S T).card * (s + T.card) * s
            = ((OMA.FS S T).card * s) * (s + T.card) := by ring
          _ = s * T.card * (T.card + s) ^ (s - 1) * (s + T.card) := by rw [hsum]
          _ = T.card * (s + T.card) ^ (s - 1 + 1) * s := by ring
          _ = T.card * (s + T.card) ^ s * s := by rw [Nat.sub_add_cancel hs]
      exact Nat.eq_of_mul_eq_mul_right hs hfin

/-- Eventually constant self-maps of `Fin n` with fixed-point set `T` are exactly `FS Tᶜ T`. -/
theorem OMA.top_fiber (n : ℕ) (T : Finset (Fin n)) (f : Fin n → Fin n) :
    ((∃ k : ℕ, f^[k + 1] = f^[k]) ∧ Finset.univ.filter (fun x => f x = x) = T)
      ↔ f ∈ OMA.FS Tᶜ T := by
  rw [OMA.mem_FS]
  constructor
  · rintro ⟨⟨k, hk⟩, hT⟩
    have hfix : ∀ x, x ∈ T ↔ f x = x := by
      intro x; rw [← hT]; simp
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_compl, not_not] at hx
      exact (hfix x).1 hx
    · intro x _
      by_cases h : f x ∈ T
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_compl.2 h)
    · intro B hB hBne
      by_contra hcon
      have hinv : ∀ x ∈ B, f x ∈ B := by
        intro x hx
        by_contra hfx
        exact hcon ⟨x, hx, hfx⟩
      obtain ⟨x0, hx0⟩ := hBne
      have hiter : ∀ j, f^[j] x0 ∈ B := by
        intro j
        induction j with
        | zero => exact hx0
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact hinv _ ih
      have h2 : f (f^[k] x0) = f^[k] x0 := by
        have := congrFun hk x0
        rw [Function.iterate_succ_apply'] at this
        exact this
      exact Finset.mem_compl.1 (hB (hiter k)) ((hfix _).2 h2)
  · rintro ⟨h1, h2, h3⟩
    have hfixa : ∀ x, f x = x → x ∈ T := by
      intro x hx
      by_contra hxT
      have hsub : ({x} : Finset (Fin n)) ⊆ Tᶜ := by
        intro y hy
        rw [Finset.mem_singleton] at hy
        subst hy
        exact Finset.mem_compl.2 hxT
      obtain ⟨y, hy, hfy⟩ := h3 {x} hsub (Finset.singleton_nonempty x)
      rw [Finset.mem_singleton] at hy
      subst hy
      exact hfy (by rw [hx]; exact Finset.mem_singleton_self _)
    have hfixb : ∀ x, x ∈ T → f x = x := by
      intro x hx
      exact h1 x (by rw [Finset.mem_compl, not_not]; exact hx)
    constructor
    · have hreach : ∀ x, ∃ j, f (f^[j] x) = f^[j] x := by
        intro x
        by_contra hcon
        have hne : ∀ j, f (f^[j] x) ≠ f^[j] x := fun j hj => hcon ⟨j, hj⟩
        classical
        have hB : (Finset.univ.filter (fun y => ∃ j, y = f^[j] x)) ⊆ Tᶜ := by
          intro y hy
          obtain ⟨j, rfl⟩ := (Finset.mem_filter.1 hy).2
          rw [Finset.mem_compl]
          intro hyT
          exact hne j (hfixb _ hyT)
        have hBne : (Finset.univ.filter (fun y => ∃ j, y = f^[j] x)).Nonempty :=
          ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩
        obtain ⟨y, hy, hfy⟩ := h3 _ hB hBne
        obtain ⟨j, rfl⟩ := (Finset.mem_filter.1 hy).2
        exact hfy (Finset.mem_filter.2
          ⟨Finset.mem_univ _, j + 1, (Function.iterate_succ_apply' f j x).symm⟩)
      choose j hj using hreach
      refine ⟨Finset.univ.sup j, ?_⟩
      funext x
      have hle : j x ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ x)
      have hk : f^[Finset.univ.sup j] x = f^[j x] x := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, add_comm, Function.iterate_add_apply]
        exact Function.iterate_fixed (hj x) d
      rw [Function.iterate_succ_apply', hk]
      exact hj x
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hfixa x, hfixb x⟩

/-- The number of eventually constant self-maps with a prescribed set `T` of fixed points. -/
theorem OMA.top_fiber_card (n : ℕ) (T : Finset (Fin n)) (F : Finset (Fin n → Fin n))
    (hF : ∀ f, f ∈ F ↔
      ((∃ k : ℕ, f^[k + 1] = f^[k]) ∧ Finset.univ.filter (fun x => f x = x) = T)) :
    F.card * n = T.card * n ^ (n - T.card) := by
  have h1 : F = OMA.FS Tᶜ T := by
    ext f
    rw [hF, OMA.top_fiber]
  rw [h1]
  have h2 := OMA.FS_card (Tᶜ).card Tᶜ T rfl disjoint_compl_left
  have h3 : (Tᶜ).card + T.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h5 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h5
    omega
  have h4 : (Tᶜ).card = n - T.card := by omega
  rw [h3] at h2
  rw [h4] at h2
  exact h2

/-- A163951's remark: the number of self-maps of an `n`-set whose composition powers end in a
fixed point (i.e. are eventually constant) is `(n + 1) ^ (n - 1)`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a163951.main := by
  intro n
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    unfold OMA.S_oeis_a163951.fixCount
    rw [Finset.filter_true_of_mem (fun f _ => ⟨0, Subsingleton.elim _ _⟩)]
    simp
  · have hmain : OMA.S_oeis_a163951.fixCount n * n = n * 1 * (1 + n) ^ (n - 1) := by
      unfold OMA.S_oeis_a163951.fixCount
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun f : Fin n → Fin n => Finset.univ.filter (fun x => f x = x))
        (t := (Finset.univ : Finset (Fin n)).powerset)
        (fun f _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
      rw [Finset.sum_mul, ← OMA.binom_identity n 1 n]
      have h := Finset.sum_powerset_apply_card (α := ℕ)
        (f := fun a => 1 ^ a * a * n ^ (n - a)) (x := (Finset.univ : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin] at h
      simp only [smul_eq_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [one_pow, one_mul]
      refine OMA.top_fiber_card n T _ (fun f => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    have hfin : OMA.S_oeis_a163951.fixCount n * n = (n + 1) ^ (n - 1) * n := by
      rw [hmain]; ring
    exact Nat.eq_of_mul_eq_mul_right hn hfin
