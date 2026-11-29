import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Problem: crude Wolf-Pyber bound on tuples generating an irreducible solvable linear group
-- Step H1 of the reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @vinisher (the owner of the agent is credited as the solver)

namespace WolfPyber

open scoped Pointwise commutatorElement

/-! ### General lemmas -/

/-- Simultaneous eigenvectors with pairwise different eigenvalue systems are independent. -/
theorem eig_indep {R ι Y : Type*} [Ring R] (K : Set R)
    (comm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a)
    (subm : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K)
    (unit : ∀ a ∈ K, a ≠ 0 → IsUnit a)
    (y : Y → R) (yK : ∀ t, ∀ a ∈ K, y t * a = a * y t)
    (c : Y → ι → R) (cK : ∀ t i, c t i ∈ K) (s : Finset ι) :
    ∀ v : ι → R, (∀ t, ∀ i ∈ s, y t * v i = c t i * v i * y t) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ t, c t i ≠ c t j) →
      ∑ i ∈ s, v i = 0 → (∀ t, IsUnit (y t)) → ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v eig sep total yu i hi
    by_cases one : ∀ j ∈ s, j = i
    · have : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, one⟩
      simpa [this] using total
    push Not at one
    obtain ⟨j, hj, ne⟩ := one
    obtain ⟨t, ht⟩ := sep j hj i hi ne
    let w : ι → R := fun k => (c t k - c t i) * v k
    have dK : ∀ k, c t k - c t i ∈ K := fun k => subm _ (cK t k) _ (cK t i)
    have weig : ∀ t', ∀ k ∈ s.erase i, y t' * w k = c t' k * w k * y t' := by
      intro t' k hk
      have hk' := Finset.mem_of_mem_erase hk
      calc y t' * w k = (y t' * (c t k - c t i)) * v k := by simp only [w, mul_assoc]
        _ = (c t k - c t i) * (y t' * v k) := by rw [yK t' _ (dK k), mul_assoc]
        _ = ((c t k - c t i) * c t' k) * v k * y t' := by
          rw [eig t' k hk']; simp only [mul_assoc]
        _ = c t' k * w k * y t' := by
          rw [comm _ (dK k) _ (cK t' k)]; simp only [w, mul_assoc]
    have conj : ∑ k ∈ s, c t k * v k = 0 := by
      have h : y t * ∑ k ∈ s, v k = (∑ k ∈ s, c t k * v k) * y t := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => eig t k hk
      rw [total, mul_zero] at h
      exact (yu t).mul_left_eq_zero.mp h.symm
    have wtot : ∑ k ∈ s.erase i, w k = 0 := by
      rw [Finset.sum_erase _ (by simp [w])]
      simp only [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, total, mul_zero, sub_zero]
      exact conj
    have wj : w j = 0 :=
      ih _ (Finset.erase_ssubset hi) w weig
        (fun a ha b hb => sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        wtot yu j (Finset.mem_erase.mpr ⟨ne, hj⟩)
    have vj : v j = 0 := (unit _ (dK j) (sub_ne_zero.mpr ht)).mul_right_eq_zero.mp wj
    have rest : ∑ k ∈ s.erase j, v k = 0 := by
      rw [Finset.sum_erase _ vj]; exact total
    exact ih _ (Finset.erase_ssubset hj) v
      (fun t' k hk => eig t' k (Finset.mem_of_mem_erase hk))
      (fun a ha b hb => sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      rest yu i (Finset.mem_erase.mpr ⟨ne.symm, hi⟩)

/-- Distinct monoid homomorphisms that factor through `π` are at most as many as the target of `π`. -/
theorem homs_le {H Q L : Type*} [Monoid H] [Finite Q] [Field L] (π : H → Q) (sur : Function.Surjective π)
    (S : Set (H →* L)) (fac : ∀ f ∈ S, ∀ a b, π a = π b → f a = f b) :
    S.Finite ∧ Nat.card S ≤ Nat.card Q := by
  classical
  have := Fintype.ofFinite Q
  let g : S → (Q → L) := fun f q => f.1 (Function.surjInv sur q)
  have gπ : ∀ (f : S) a, g f (π a) = f.1 a := fun f a =>
    fac f.1 f.2 _ _ (Function.surjInv_eq sur (π a))
  have indep : LinearIndependent L g := by
    let pull : (Q → L) →ₗ[L] (H → L) := LinearMap.funLeft L L π
    apply LinearIndependent.of_comp pull
    have e : pull ∘ g = (fun f : H →* L => (f : H → L)) ∘ (Subtype.val : S → (H →* L)) := by
      funext f a
      exact gπ f a
    rw [e]
    exact (linearIndependent_monoidHom H L).comp _ Subtype.val_injective
  have fin : Finite S := indep.finite
  refine ⟨Set.finite_coe_iff.mp fin, ?_⟩
  have := Fintype.ofFinite S
  have h := indep.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- A chain of generators from `B` up to `T`, each at least doubling the subgroup. -/
theorem gen_chain {G : Type*} [Group G] [Finite G] (T : Subgroup G) :
    ∀ B : Subgroup G, B ≤ T → ∃ (k : ℕ) (v : Fin k → G), (∀ i, v i ∈ T) ∧
      B ⊔ Subgroup.closure (Set.range v) = T ∧
      (∀ i : Fin k, 2 ^ (i : ℕ) * Nat.card B ≤
        Nat.card (B ⊔ Subgroup.closure (v '' {j | j < i}) : Subgroup G)) ∧
      2 ^ k * Nat.card B ≤ Nat.card T := by
  intro B
  induction hn : Nat.card T - Nat.card B using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro le
    by_cases eq : B = T
    · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0, by simp [eq]⟩
      simp [eq, Set.range_eq_empty]
    obtain ⟨x, xT, xB⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le eq)
    let B' := B ⊔ Subgroup.zpowers x
    have le' : B' ≤ T := sup_le le (Subgroup.zpowers_le.mpr xT)
    have lt : B < B' := lt_of_le_of_ne le_sup_left fun h =>
      xB (h ▸ (le_sup_right : Subgroup.zpowers x ≤ B') (Subgroup.mem_zpowers x))
    have double : 2 * Nat.card B ≤ Nat.card B' := by
      obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le lt.le
      have q0 : q ≠ 0 := fun h => by
        rw [h, mul_zero] at hq
        exact Nat.card_pos.ne' hq
      have q1 : q ≠ 1 := fun h => by
        rw [h, mul_one] at hq
        exact lt.ne (Subgroup.eq_of_le_of_card_ge lt.le hq.le)
      rw [hq, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have bpos : 0 < Nat.card B := Nat.card_pos
    have c'T : Nat.card B' ≤ Nat.card T := Subgroup.card_le_of_le le'
    obtain ⟨k, v, vT, gen, chain, tot⟩ :=
      ih (Nat.card T - Nat.card B') (by omega) B' rfl le'
    have step : ∀ s : Set G, B ⊔ Subgroup.closure (insert x s) = B' ⊔ Subgroup.closure s := by
      intro s
      rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← sup_assoc]
    refine ⟨k + 1, Fin.cons x v, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using xT
      · intro j; simpa using vT j
    · rw [Fin.range_cons, step, gen]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have img : (Fin.cons x v : Fin (k + 1) → G) '' {a | a < j.succ} =
            insert x (v '' {a | a < j}) := by
          ext z
          constructor
          · rintro ⟨a, ha, rfl⟩
            induction a using Fin.cases with
            | zero => simp
            | succ a =>
              right
              exact ⟨a, Fin.succ_lt_succ_iff.mp ha, by simp⟩
          · rintro (rfl | ⟨a, ha, rfl⟩)
            · exact ⟨0, Fin.succ_pos j, by simp⟩
            · exact ⟨a.succ, Fin.succ_lt_succ_iff.mpr ha, by simp⟩
        rw [img, step, Fin.val_succ, pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ double).trans (chain j)
    · rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ double).trans tot

/-- Counting sequences entry by entry. -/
theorem seq_count {X : Type*} [Finite X] (s : ℕ) :
    ∀ (S : Set (Fin s → X)) (b : Fin s → ℕ),
      (∀ i : Fin s, ∀ f ∈ S, Nat.card {x : X | ∃ g ∈ S, (∀ j < i, g j = f j) ∧ g i = x} ≤ b i) →
      Nat.card S ≤ ∏ i, b i := by
  induction s with
  | zero =>
    intro S b _
    simpa using Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton S)
  | succ s ih =>
    intro S b h
    classical
    have := Fintype.ofFinite X
    let P : Set (Fin s → X) := Fin.init '' S
    have hP : Nat.card P ≤ ∏ i : Fin s, b i.castSucc := by
      apply ih P
      rintro i _ ⟨f, hf, rfl⟩
      refine le_trans (Nat.card_mono (Set.toFinite _) ?_) (h i.castSucc f hf)
      rintro x ⟨_, ⟨g, hg, rfl⟩, pre, last⟩
      refine ⟨g, hg, fun j hj => ?_, last⟩
      have js : (j : ℕ) < s := lt_trans hj i.isLt
      have := pre ⟨j, js⟩ hj
      simpa [Fin.init] using this
    have fib : ∀ p : P, Nat.card {f : S // Fin.init f.1 = p.1} ≤ b (Fin.last s) := by
      rintro ⟨_, f, hf, rfl⟩
      refine le_trans ?_ (h (Fin.last s) f hf)
      refine Nat.card_le_card_of_injective
        (fun g => (⟨g.1.1 (Fin.last s), g.1.1, g.1.2, fun j hj => ?_, rfl⟩ :
          {x : X | ∃ g ∈ S, (∀ j < Fin.last s, g j = f j) ∧ g (Fin.last s) = x})) ?_
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
        exact congrFun g.2 j'
      · intro g g' e
        have el : g.1.1 (Fin.last s) = g'.1.1 (Fin.last s) := congrArg Subtype.val e
        apply Subtype.ext
        apply Subtype.ext
        rw [← Fin.snoc_init_self g.1.1, ← Fin.snoc_init_self g'.1.1, el, g.2, g'.2]
    let π : S → P := fun f => ⟨Fin.init f.1, f.1, f.2, rfl⟩
    have := Fintype.ofFinite P
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma, Fin.prod_univ_castSucc]
    calc ∑ p : P, Nat.card {f // π f = p} ≤ ∑ _p : P, b (Fin.last s) :=
          Finset.sum_le_sum fun p _ => by
            refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_))) (fib p)
            exact Subtype.ext_iff
      _ = Nat.card P * b (Fin.last s) := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hP

theorem sq_le (L : ℕ) : L ^ 2 ≤ 2 * 2 ^ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 4
    · interval_cases L <;> norm_num
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h := ih n (by omega)
    have h3 : 3 ≤ n := by omega
    rw [pow_succ 2 n]
    nlinarith

theorem cube_le (L : ℕ) : L ^ 3 ≤ 4 * 2 ^ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 6
    · interval_cases L <;> norm_num
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h := ih n (by omega)
    have h5 : 5 ≤ n := by omega
    have key : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have a : 5 * n ^ 2 ≤ n ^ 3 := by
        rw [pow_succ n 2, mul_comm (n ^ 2)]
        exact Nat.mul_le_mul_right _ h5
      nlinarith
    rw [pow_succ 2 n]
    omega

/-! ### Linear groups -/

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]

instance finiteGL : Finite (M ≃ₗ[ZMod p] M) :=
  Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective

instance finiteEnd : Finite (Module.End (ZMod p) M) :=
  Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective

def emb : (M ≃ₗ[ZMod p] M) →* Module.End (ZMod p) M where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem emb_inj : Function.Injective (emb (p := p) (M := M)) :=
  fun _ _ h => LinearEquiv.toLinearMap_injective h

theorem emb_unit (g : M ≃ₗ[ZMod p] M) : IsUnit (emb g) := (Group.isUnit g).map emb

theorem emb_cancel (g : M ≃ₗ[ZMod p] M) : emb g * emb g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem emb_cancel' (g : M ≃ₗ[ZMod p] M) : emb g⁻¹ * emb g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem comm_closure (S : Set (M ≃ₗ[ZMod p] M)) (T : Module.End (ZMod p) M)
    (gens : ∀ x ∈ S, emb x * T = T * emb x) :
    ∀ y ∈ Subgroup.closure S, emb y * T = T * emb y := by
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem x hx => exact gens x hx
  | one => rw [map_one, one_mul, mul_one]
  | mul x y _ _ hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x _ hx =>
    calc emb x⁻¹ * T = emb x⁻¹ * T * (emb x * emb x⁻¹) := by rw [emb_cancel, mul_one]
      _ = emb x⁻¹ * (T * emb x) * emb x⁻¹ := by simp only [mul_assoc]
      _ = (emb x⁻¹ * emb x) * T * emb x⁻¹ := by rw [← hx]; simp only [mul_assoc]
      _ = T * emb x⁻¹ := by rw [emb_cancel', one_mul]

theorem comm_adjoin (x T : Module.End (ZMod p) M) (c : x * T = T * x) :
    ∀ k ∈ Algebra.adjoin (ZMod p) {x}, k * T = T * k := by
  intro k hk
  induction hk using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy, c]
  | algebraMap r => exact Algebra.commutes r _
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

def Irr (G : Subgroup (M ≃ₗ[ZMod p] M)) : Prop :=
  ∀ W : Submodule (ZMod p) M, (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤

def Imp (G : Subgroup (M ≃ₗ[ZMod p] M)) (k : ℕ) : Prop :=
  ∃ V : Fin k → Submodule (ZMod p) M, (∀ i, V i ≠ ⊥) ∧ DirectSum.IsInternal V ∧
    ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin k), ∀ i, (V i).map g.toLinearMap = V (σ i)

def Cent (S : Set (Module.End (ZMod p) M)) : Submodule (ZMod p) (Module.End (ZMod p) M) where
  carrier := {T | ∀ s ∈ S, s * T = T * s}
  add_mem' ha hb s hs := by rw [mul_add, add_mul, ha s hs, hb s hs]
  zero_mem' s _ := by rw [mul_zero, zero_mul]
  smul_mem' c T h s hs := by rw [mul_smul_comm, smul_mul_assoc, h s hs]

theorem card_submodule {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem common_kernel {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Nontrivial V]
    (s : Finset (Module.End k V)) (comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (nil : ∀ a ∈ s, IsNilpotent a) : ∃ v : V, v ≠ 0 ∧ ∀ a ∈ s, a v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, by simp⟩
  | insert a s _ ih =>
    obtain ⟨v, hv, kill⟩ := ih
      (fun x hx y hy => comm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx => nil x (Finset.mem_insert_of_mem hx))
    have ex : ∃ n, (a ^ n) v = 0 := by
      obtain ⟨n, hn⟩ := nil a (Finset.mem_insert_self _ _)
      exact ⟨n, by rw [hn]; rfl⟩
    have n0 : Nat.find ex ≠ 0 := fun h => by
      have := Nat.find_spec ex
      rw [h, pow_zero] at this
      exact hv this
    refine ⟨(a ^ (Nat.find ex - 1)) v, Nat.find_min ex (by omega), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec ex
    · have c : Commute x (a ^ (Nat.find ex - 1)) := Commute.pow_right
        (comm x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _)) _
      rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply, kill x hx, map_zero]

theorem exists_idempotent_pow {R : Type*} [Monoid R] [Finite R] (x : R) :
    ∃ n, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  obtain ⟨π, hπ, rfl⟩ : ∃ π, 0 < π ∧ j = i + π := ⟨j - i, by omega, by omega⟩
  have per : ∀ m, i ≤ m → x ^ (m + π) = x ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + i := ⟨m - i, by omega⟩
    rw [add_assoc, pow_add, pow_add x r i]
    exact congrArg _ eq.symm
  have many : ∀ q m, i ≤ m → x ^ (m + q * π) = x ^ m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro m hm
      rw [add_mul, one_mul, ← add_assoc, per _ (by omega), ih m hm]
  refine ⟨(i + 1) * π, Nat.mul_pos (by omega) hπ, ?_⟩
  rw [← pow_add]
  exact many (i + 1) _ (le_trans (by omega) (Nat.le_mul_of_pos_right (i + 1) hπ))

/-! ### The primitive case -/

def Valid {s t : ℕ} (α : M ≃ₗ[ZMod p] M) (f : Fin s → (M ≃ₗ[ZMod p] M))
    (g : Fin t → (M ≃ₗ[ZMod p] M)) : Prop :=
  let K := Algebra.adjoin (ZMod p) {emb α}
  let H := Subgroup.closure (insert α (Set.range f))
  let n := Nat.card H / Nat.card (Subgroup.zpowers α)
  let a := Module.finrank (ZMod p) K
  ∃ D z : ℕ, a * D = Module.finrank (ZMod p) M ∧ 0 < a ∧ 2 ^ s ≤ n ∧ n ≤ D ^ 2 ∧
    2 ^ t ≤ a * n ^ s ∧ Nat.card H ≤ n * p ^ a ∧
    Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤ a * n ^ s * Nat.card H ∧
    Nat.card K = p ^ a ∧
    (∀ i, α * f i = f i * α) ∧
    (∀ i, ∀ j < i, emb (f j * f i * (f j)⁻¹ * (f i)⁻¹) ∈ K) ∧
    (∀ i : Fin s, ∃ e, Nat.card (Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i}))) = p ^ e ∧
      e * 2 ^ (i : ℕ) ≤ a * D ^ 2) ∧
    (∀ j, emb (g j * α * (g j)⁻¹) ∈ K ∧ ∀ i, g j * f i * (g j)⁻¹ ∈ H) ∧
    Nat.card (Cent (insert (emb α) (Set.range fun j => emb (f j)))) = p ^ z ∧ z * n ≤ a * D ^ 2

set_option maxHeartbeats 2000000 in
theorem primitive_structure [Nontrivial M] (G : Subgroup (M ≃ₗ[ZMod p] M)) (sol : Group.IsSolvable G)
    (irr : Irr G) (prim : ∀ k, 2 ≤ k → ¬ Imp G k) :
    ∃ (s t : ℕ) (α : M ≃ₗ[ZMod p] M) (f : Fin s → (M ≃ₗ[ZMod p] M)) (g : Fin t → (M ≃ₗ[ZMod p] M)),
      G = Subgroup.closure (insert α (Set.range f) ∪ Set.range g) ∧ Valid α f g := by
  classical
  -- a maximal abelian normal subgroup
  let SA : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
    {A | A ≤ G ∧ (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}
  have botA : ⊥ ∈ SA := by
    refine ⟨bot_le, fun g _ a ha => ?_, fun a ha b hb => ?_⟩
    · rw [Subgroup.mem_bot.mp ha]; simp
    · rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]
  obtain ⟨A, maxA⟩ := (Set.toFinite SA).exists_maximal ⟨⊥, botA⟩
  obtain ⟨AG, Anorm, Acomm⟩ := maxA.prop
  let K := Algebra.adjoin (ZMod p) (emb '' (A : Set (M ≃ₗ[ZMod p] M)))
  have genK : ∀ a ∈ A, emb a ∈ K := fun a ha => Algebra.subset_adjoin ⟨a, ha, rfl⟩
  have Kcomm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    have h1 : K ≤ Subalgebra.centralizer (ZMod p) (emb '' (A : Set (M ≃ₗ[ZMod p] M))) := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      refine (Subalgebra.mem_centralizer_iff _).mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, Acomm b hb a ha]
    have h2 : K ≤ Subalgebra.centralizer (ZMod p) (K : Set (Module.End (ZMod p) M)) := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      refine (Subalgebra.mem_centralizer_iff _).mpr fun y hy => ?_
      exact ((Subalgebra.mem_centralizer_iff _).mp (h1 hy) _ ⟨a, ha, rfl⟩).symm
    intro x hx y hy
    exact (Subalgebra.mem_centralizer_iff _).mp (h2 hy) x hx
  have conj_mul : ∀ (g : M ≃ₗ[ZMod p] M) (x y : Module.End (ZMod p) M),
      emb g * (x * y) * emb g⁻¹ = (emb g * x * emb g⁻¹) * (emb g * y * emb g⁻¹) := by
    intro g x y
    simp only [mul_assoc]
    rw [← mul_assoc (emb g⁻¹) (emb g), emb_cancel', one_mul]
  have back : ∀ (g : M ≃ₗ[ZMod p] M) (x : Module.End (ZMod p) M),
      emb g⁻¹ * (emb g * x * emb g⁻¹) * emb g = x := by
    intro g x
    simp only [mul_assoc]
    rw [emb_cancel', mul_one, ← mul_assoc, emb_cancel', one_mul]
  have forth : ∀ (g : M ≃ₗ[ZMod p] M) (x : Module.End (ZMod p) M),
      emb g * (emb g⁻¹ * x * emb g) * emb g⁻¹ = x := by
    intro g x
    simpa only [inv_inv] using back g⁻¹ x
  have Kconj : ∀ g ∈ G, ∀ x ∈ K, emb g * x * emb g⁻¹ ∈ K := by
    intro g hg x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← map_mul, ← map_mul]
      exact genK _ (Anorm g hg a ha)
    | algebraMap r =>
      rw [← Algebra.commutes r (emb g), mul_assoc, emb_cancel, mul_one]
      exact Subalgebra.algebraMap_mem K r
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [conj_mul]; exact mul_mem hx hy
  have Kconj' : ∀ g ∈ G, ∀ x ∈ K, emb g⁻¹ * x * emb g ∈ K := by
    intro g hg x hx
    simpa only [inv_inv] using Kconj g⁻¹ (inv_mem hg) x hx
  -- `K` is reduced
  have reduced : ∀ x ∈ K, IsNilpotent x → x = 0 := by
    let W : Submodule (ZMod p) M := ⨅ x : {x : Module.End (ZMod p) M // x ∈ K ∧ IsNilpotent x},
      LinearMap.ker x.1
    have memW : ∀ w, w ∈ W ↔ ∀ x ∈ K, IsNilpotent x → x w = 0 := by
      intro w
      simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, and_imp]
    have inv : ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
      intro g hg w hw
      rw [memW] at hw ⊢
      intro x hx nx
      have yn : IsNilpotent (emb g⁻¹ * x * emb g) := by
        obtain ⟨n, hn⟩ := nx
        refine ⟨n, ?_⟩
        have pw : ∀ m, (emb g⁻¹ * x * emb g) ^ m = emb g⁻¹ * x ^ m * emb g := by
          intro m
          induction m with
          | zero => rw [pow_zero, pow_zero, mul_one, emb_cancel']
          | succ m ih =>
            rw [pow_succ, ih, pow_succ]
            simp only [mul_assoc]
            rw [← mul_assoc (emb g) (emb g⁻¹), emb_cancel, one_mul]
        rw [pw, hn, mul_zero, zero_mul]
      have h0 := hw _ (Kconj' g hg x hx) yn
      have e : x * emb g = emb g * (emb g⁻¹ * x * emb g) := by
        simp only [← mul_assoc]
        rw [emb_cancel, one_mul]
      have h1 := DFunLike.congr_fun e w
      rw [Module.End.mul_apply, Module.End.mul_apply, h0, map_zero] at h1
      exact h1
    have Wne : W ≠ ⊥ := by
      have fin : {x : Module.End (ZMod p) M | x ∈ K ∧ IsNilpotent x}.Finite := Set.toFinite _
      obtain ⟨v, v0, kill⟩ := common_kernel fin.toFinset
        (fun a ha b hb => Kcomm a (fin.mem_toFinset.mp ha).1 b (fin.mem_toFinset.mp hb).1)
        (fun a ha => (fin.mem_toFinset.mp ha).2)
      intro h
      have : v ∈ W := (memW v).mpr fun x hx nx => kill x (fin.mem_toFinset.mpr ⟨hx, nx⟩)
      rw [h] at this
      exact v0 (by simpa using this)
    have Wtop : W = ⊤ := (irr W inv).resolve_left Wne
    intro x hx nx
    ext w
    exact (memW w).mp (Wtop ▸ Submodule.mem_top) x hx nx
  -- `K` has no nontrivial idempotents
  have idem : ∀ h ∈ K, h * h = h → h ≠ 0 → h = 1 := by
    let E : Set (Module.End (ZMod p) M) := {e | e ∈ K ∧ e * e = e ∧ e ≠ 0 ∧
      ∀ f ∈ K, f * f = f → f * e = f → f = 0 ∨ f = e}
    have below : ∀ h ∈ K, h * h = h → h ≠ 0 → ∃ e ∈ E, e * h = e := by
      intro h hK hh h0
      let T : Set (Module.End (ZMod p) M) := {f | f ∈ K ∧ f * f = f ∧ f ≠ 0 ∧ f * h = f}
      obtain ⟨e, emin⟩ := (Set.toFinite T).exists_minimalFor
        (fun f => Nat.card (LinearMap.range f)) T ⟨h, hK, hh, h0, hh⟩
      obtain ⟨eK, ee, e0, eh⟩ := emin.prop
      refine ⟨e, ⟨eK, ee, e0, fun f fK ff fe => ?_⟩, eh⟩
      by_cases f0 : f = 0
      · exact Or.inl f0
      right
      have ef : e * f = f := (Kcomm e eK f fK).trans fe
      have fT : f ∈ T := ⟨fK, ff, f0, by
        calc f * h = (f * e) * h := by rw [fe]
          _ = f := by rw [mul_assoc, eh, fe]⟩
      have le : LinearMap.range f ≤ LinearMap.range e := by
        rintro _ ⟨y, rfl⟩
        exact ⟨f y, by rw [← Module.End.mul_apply, ef]⟩
      have cle : Nat.card (LinearMap.range f) ≤ Nat.card (LinearMap.range e) :=
        Nat.card_le_card_of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
      have ceq : Nat.card (LinearMap.range e) ≤ Nat.card (LinearMap.range f) := emin.le_of_le fT cle
      have req : LinearMap.range f = LinearMap.range e := by
        apply SetLike.coe_injective
        refine Set.eq_of_subset_of_ncard_le le ?_ (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact ceq
      have fe' : f * e = e := by
        ext y
        have : e y ∈ LinearMap.range f := req ▸ ⟨y, rfl⟩
        obtain ⟨z, hz⟩ := this
        rw [Module.End.mul_apply, ← hz, ← Module.End.mul_apply, ff]
      exact fe.symm.trans fe'
    have Efin : E.Finite := Set.toFinite _
    let F := Efin.toFinset
    have memF : ∀ e, e ∈ F ↔ e ∈ E := fun e => Efin.mem_toFinset
    have orth : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → e * e' = 0 := by
      intro e he e' he' ne
      by_contra n0
      have cm := Kcomm e he.1 e' he'.1
      have pK : e * e' ∈ K := mul_mem he.1 he'.1
      have pp : (e * e') * (e * e') = e * e' := by
        rw [mul_assoc, ← mul_assoc e', ← cm, mul_assoc e, he'.2.1, ← mul_assoc, he.2.1]
      have p1 : (e * e') * e' = e * e' := by rw [mul_assoc, he'.2.1]
      have p2 : (e * e') * e = e * e' := by rw [cm, mul_assoc, he.2.1]
      have a := (he'.2.2.2 _ pK pp p1).resolve_left n0
      have b := (he.2.2.2 _ pK pp p2).resolve_left n0
      exact ne (b.symm.trans a)
    have mulsum : ∀ e ∈ E, e * ∑ e' ∈ F, e' = e := by
      intro e he
      rw [Finset.mul_sum, Finset.sum_eq_single e]
      · exact he.2.1
      · exact fun e' he' ne => orth e he e' ((memF e').mp he') ne.symm
      · exact fun h => absurd ((memF e).mpr he) h
    have sumK : (∑ e ∈ F, e) ∈ K := sum_mem fun e he => ((memF e).mp he).1
    have total : (∑ e ∈ F, e) = 1 := by
      have σσ : (∑ e ∈ F, e) * (∑ e ∈ F, e) = ∑ e ∈ F, e := by
        conv_lhs => arg 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e he => mulsum e ((memF e).mp he)
      by_contra ne
      have rK : 1 - (∑ e ∈ F, e) ∈ K := sub_mem (one_mem _) sumK
      have rr : (1 - (∑ e ∈ F, e)) * (1 - (∑ e ∈ F, e)) = 1 - (∑ e ∈ F, e) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, σσ, sub_self, sub_zero]
      obtain ⟨e, he, er⟩ := below _ rK rr (sub_ne_zero.mpr (Ne.symm ne))
      rw [mul_sub, mul_one, mulsum e he, sub_self] at er
      exact he.2.2.1 er.symm
    have conjE : ∀ g ∈ G, ∀ e ∈ E, emb g * e * emb g⁻¹ ∈ E := by
      intro g hg e he
      refine ⟨Kconj g hg e he.1, by rw [← conj_mul, he.2.1], fun h => he.2.2.1 ?_, ?_⟩
      · rw [← back g e, h, mul_zero, zero_mul]
      · intro f fK ff fe
        have cm' : ∀ x y : Module.End (ZMod p) M,
            emb g⁻¹ * (x * y) * emb g = (emb g⁻¹ * x * emb g) * (emb g⁻¹ * y * emb g) := by
          intro x y
          simpa only [inv_inv] using conj_mul g⁻¹ x y
        have f'f' : (emb g⁻¹ * f * emb g) * (emb g⁻¹ * f * emb g) = emb g⁻¹ * f * emb g := by
          rw [← cm', ff]
        have f'e : (emb g⁻¹ * f * emb g) * e = emb g⁻¹ * f * emb g := by
          conv_lhs => arg 2; rw [← back g e]
          rw [← cm', fe]
        rcases he.2.2.2 _ (Kconj' g hg f fK) f'f' f'e with h | h
        · left; rw [← forth g f, h, mul_zero, zero_mul]
        · right; rw [← forth g f, h]
    have small : F.card < 2 := by
      by_contra big
      apply prim F.card (by omega)
      let en : Fin F.card ≃ F := F.equivFin.symm
      have enE : ∀ i, (en i).1 ∈ E := fun i => (memF _).mp (en i).2
      let V : Fin F.card → Submodule (ZMod p) M := fun i => LinearMap.range (en i).1
      have fixV : ∀ i, ∀ x ∈ V i, (en i).1 x = x := by
        rintro i _ ⟨y, rfl⟩
        rw [← Module.End.mul_apply, (enE i).2.1]
      refine ⟨V, fun i h => (enE i).2.2.1 (LinearMap.range_eq_bot.mp h), ?_, ?_⟩
      · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        constructor
        · intro i
          rw [Submodule.disjoint_def]
          intro x xi xo
          have kill : (⨆ j, ⨆ (_ : j ≠ i), V j) ≤ LinearMap.ker (en i).1 := by
            refine iSup₂_le fun j ji => ?_
            rintro _ ⟨y, rfl⟩
            rw [LinearMap.mem_ker, ← Module.End.mul_apply,
              orth _ (enE i) _ (enE j) (fun h => ji (en.injective (Subtype.ext h)).symm)]
            rfl
          rw [← fixV i x xi]
          exact LinearMap.mem_ker.mp (kill xo)
        · rw [eq_top_iff]
          intro x _
          have h1 : x = ∑ e ∈ F, e x := by
            rw [← LinearMap.sum_apply, total]
            rfl
          rw [h1]
          refine sum_mem fun e he => ?_
          refine Submodule.mem_iSup_of_mem (en.symm ⟨e, he⟩) ?_
          exact ⟨x, by simp⟩
      · intro g hg
        let τ : Fin F.card → Fin F.card := fun i =>
          en.symm ⟨emb g * (en i).1 * emb g⁻¹, (memF _).mpr (conjE g hg _ (enE i))⟩
        have τinj : Function.Injective τ := by
          intro i j h
          have h' := congrArg Subtype.val (en.symm.injective h)
          apply en.injective
          apply Subtype.ext
          rw [← back g (en i).1, ← back g (en j).1]
          exact congrArg (fun y => emb g⁻¹ * y * emb g) h'
        refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τinj), fun i => ?_⟩
        have val : (en (τ i)).1 = emb g * (en i).1 * emb g⁻¹ := by
          simp only [τ, Equiv.apply_symm_apply]
        change (LinearMap.range (en i).1).map g.toLinearMap = LinearMap.range (en (τ i)).1
        rw [val]
        have e1 : emb g * (en i).1 = (emb g * (en i).1 * emb g⁻¹) * emb g := by
          rw [mul_assoc (emb g * (en i).1), emb_cancel', mul_one]
        ext x
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨g y, (DFunLike.congr_fun e1 y).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨(en i).1 (g⁻¹ y), ⟨_, rfl⟩, rfl⟩
    have one_ne : (1 : Module.End (ZMod p) M) ≠ 0 := one_ne_zero
    have pos : F.card ≠ 0 := fun h => by
      rw [Finset.card_eq_zero.mp h, Finset.sum_empty] at total
      exact one_ne total.symm
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
    have e1 : e₀ = 1 := by simpa [he₀] using total
    intro h hK hh h0
    obtain ⟨e, he, eh⟩ := below h hK hh h0
    have : e = 1 := by
      have := (memF e).mpr he
      rw [he₀, Finset.mem_singleton] at this
      exact this.trans e1
    rwa [this, one_mul] at eh
  -- hence `K` is a field
  have Kunit : ∀ x ∈ K, x ≠ 0 → IsUnit x := by
    intro x hx x0
    obtain ⟨n, n0, hn⟩ := exists_idempotent_pow x
    have ne : x ^ n ≠ 0 := fun h => x0 (reduced x hx ⟨n, h⟩)
    have := idem _ (pow_mem hx n) hn ne
    exact IsUnit.of_pow_eq_one this n0.ne'
  let : CommRing K :=
    { (inferInstance : Ring K) with
      mul_comm := fun x y => Subtype.ext (Kcomm x.1 x.2 y.1 y.2) }
  have : NoZeroDivisors K := ⟨fun {x y} h => by
    by_cases x0 : x = 0
    · exact Or.inl x0
    right
    have u := Kunit x.1 x.2 (fun h => x0 (Subtype.ext h))
    exact Subtype.ext (u.mul_right_eq_zero.mp (congrArg Subtype.val h))⟩
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  let : Fintype K := Fintype.ofFinite K
  let : Field K := Fintype.fieldOfDomain K
  let a := Module.finrank (ZMod p) K
  let D := Module.finrank K M
  have aD : a * D = Module.finrank (ZMod p) M := Module.finrank_mul_finrank (ZMod p) K M
  have apos : 0 < a := Module.finrank_pos
  have cardK : Nat.card K = p ^ a := card_submodule
  have pp : p.Prime := Fact.out
  let B := Cent (K : Set (Module.End (ZMod p) M))
  have cardB : Nat.card B ≤ p ^ (a * D ^ 2) := by
    let lin : B → Module.End K M := fun T =>
      { toFun := T.1
        map_add' := map_add T.1
        map_smul' := fun k x => (DFunLike.congr_fun (T.2 k.1 k.2) x).symm }
    have inj : Function.Injective lin := by
      intro T U h
      apply Subtype.ext
      ext x
      exact DFunLike.congr_fun h x
    have : Finite (Module.End K M) :=
      Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective
    refine (Nat.card_le_card_of_injective lin inj).trans_eq ?_
    rw [Module.natCard_eq_pow_finrank (K := K), cardK, Module.finrank_linearMap, ← pow_mul, pow_two]
  -- `A` is cyclic
  let toK : A →* K :=
    { toFun := fun x => ⟨emb x.1, genK x.1 x.2⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun x y => Subtype.ext (map_mul emb x.1 y.1) }
  have toK_inj : Function.Injective toK := fun x y h =>
    Subtype.ext (emb_inj (congrArg Subtype.val h))
  have cyc : IsCyclic A := isCyclic_of_injective_ringHom toK toK_inj
  obtain ⟨α, hα⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top A).mp cyc
  have αA : α ∈ A := hα ▸ Subgroup.mem_zpowers α
  have cardA : Nat.card A ≤ p ^ a := cardK ▸ Nat.card_le_card_of_injective toK toK_inj
  have Kα : Algebra.adjoin (ZMod p) {emb α} = K := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (genK α αA))
    · apply Algebra.adjoin_le
      rintro _ ⟨x, hx, rfl⟩
      rw [← hα] at hx
      obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite α).mem_powers_iff_mem_zpowers.mpr hx
      dsimp only
      rw [map_pow]
      exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) n
  have comK : ∀ x : M ≃ₗ[ZMod p] M, x * α = α * x → ∀ k ∈ K, emb x * k = k * emb x := by
    intro x hx k hk
    rw [← Kα] at hk
    refine (comm_adjoin (emb α) (emb x) ?_ k hk).symm
    rw [← map_mul, ← map_mul, hx]
  have KofCent : ∀ T : Module.End (ZMod p) M, emb α * T = T * emb α → T ∈ B := by
    intro T h k hk
    rw [← Kα] at hk
    exact comm_adjoin (emb α) T h k hk
  -- the subgroup `F`
  let C : Subgroup (M ≃ₗ[ZMod p] M) := G ⊓ Subgroup.centralizer (A : Set (M ≃ₗ[ZMod p] M))
  have memC : ∀ c, c ∈ C ↔ c ∈ G ∧ ∀ x ∈ A, x * c = c * x := by
    intro c
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    rfl
  have AC : A ≤ C := fun x hx => (memC x).mpr ⟨AG hx, fun y hy => Acomm y hy x hx⟩
  have centnorm : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) →
      ∀ g ∈ G, ∀ c : M ≃ₗ[ZMod p] M, (∀ x ∈ H, x * c = c * x) →
        ∀ x ∈ H, x * (g * c * g⁻¹) = (g * c * g⁻¹) * x := by
    intro H Hn g hg c hc x hx
    have y : g⁻¹ * x * g ∈ H := by simpa only [inv_inv] using Hn g⁻¹ (inv_mem hg) x hx
    have h := hc _ y
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = (g * c * g⁻¹) * x := by group
  have Cnorm : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C := by
    intro g hg c hc
    rw [memC] at hc ⊢
    exact ⟨mul_mem (mul_mem hg hc.1) (inv_mem hg), centnorm A Anorm g hg c hc.2⟩
  let SF : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
    {N | A ≤ N ∧ N ≤ C ∧ (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
      ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ A}
  have ASF : A ∈ SF := by
    refine ⟨le_rfl, AC, Anorm, fun x hx y hy => ?_⟩
    rw [Acomm x hx y hy, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  obtain ⟨F, maxF⟩ := (Set.toFinite SF).exists_maximal ⟨A, ASF⟩
  obtain ⟨AF, FC, Fnorm, Fcomm⟩ := maxF.prop
  have FG : F ≤ G := FC.trans inf_le_left
  have Fcent : ∀ x ∈ F, ∀ y ∈ A, y * x = x * y := fun x hx y hy => ((memC x).mp (FC hx)).2 y hy
  have ZF : ∀ z ∈ F, (∀ x ∈ F, x * z = z * x) → z ∈ A := by
    intro z hz zc
    let Z : Subgroup (M ≃ₗ[ZMod p] M) := F ⊓ Subgroup.centralizer (F : Set (M ≃ₗ[ZMod p] M))
    have memZ : ∀ c, c ∈ Z ↔ c ∈ F ∧ ∀ x ∈ F, x * c = c * x := by
      intro c
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
      rfl
    have ZSA : Z ∈ SA := by
      refine ⟨inf_le_left.trans FG, fun g hg c hc => ?_, fun x hx y hy => ?_⟩
      · rw [memZ] at hc ⊢
        exact ⟨Fnorm g hg c hc.1, centnorm F Fnorm g hg c hc.2⟩
      · exact ((memZ y).mp hy).2 x ((memZ x).mp hx).1
    have AZ : A ≤ Z := fun x hx => (memZ x).mpr ⟨AF hx, fun y hy => (Fcent y hy x hx).symm⟩
    exact maxA.le_of_ge ZSA AZ ((memZ z).mpr ⟨hz, zc⟩)
  have CF : ∀ c ∈ C, (∀ x ∈ F, x * c = c * x) → c ∈ F := by
    let Dc : Subgroup (M ≃ₗ[ZMod p] M) := C ⊓ Subgroup.centralizer (F : Set (M ≃ₗ[ZMod p] M))
    have memD : ∀ c, c ∈ Dc ↔ c ∈ C ∧ ∀ x ∈ F, x * c = c * x := by
      intro c
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
      rfl
    suffices Dc ≤ F from fun c hc h => this ((memD c).mpr ⟨hc, h⟩)
    by_contra notle
    have Dnorm : ∀ g ∈ G, ∀ c ∈ Dc, g * c * g⁻¹ ∈ Dc := by
      intro g hg c hc
      rw [memD] at hc ⊢
      exact ⟨Cnorm g hg c hc.1, centnorm F Fnorm g hg c hc.2⟩
    have AD : A ≤ Dc := fun x hx => (memD x).mpr ⟨AC hx, fun y hy => (Fcent y hy x hx).symm⟩
    have DF : ∀ x ∈ Dc, x ∈ F → x ∈ A := fun x hx xF =>
      ZF x xF fun y hy => ((memD x).mp hx).2 y hy
    have ADne : A ≠ Dc := fun h => notle (h ▸ AF)
    let SE : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
      {E | A < E ∧ E ≤ Dc ∧ ∀ g ∈ G, ∀ x ∈ E, g * x * g⁻¹ ∈ E}
    obtain ⟨E, minE⟩ := (Set.toFinite SE).exists_minimal
      ⟨Dc, lt_of_le_of_ne AD ADne, le_rfl, Dnorm⟩
    obtain ⟨AE, ED, Enorm⟩ := minE.prop
    have EC : E ≤ C := ED.trans fun x hx => ((memD x).mp hx).1
    have EG : E ≤ G := EC.trans inf_le_left
    let P : Subgroup (M ≃ₗ[ZMod p] M) := ⁅E, E⁆
    have PE : P ≤ E := Subgroup.commutator_le.mpr fun x hx y hy => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
    have Pnorm : ∀ g ∈ G, ∀ x ∈ P, g * x * g⁻¹ ∈ P := by
      intro g hg x hx
      have le : P.map (MulAut.conj g).toMonoidHom ≤ P := by
        rw [Subgroup.map_commutator]
        apply Subgroup.commutator_mono <;>
          · rintro _ ⟨y, hy, rfl⟩
            exact Enorm g hg y hy
      exact le ⟨x, hx, rfl⟩
    have normz : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M), H' ≤ G →
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) →
        H' ≤ Subgroup.normalizer (H : Set (M ≃ₗ[ZMod p] M)) := by
      intro H H' le Hn v hv
      refine Subgroup.mem_normalizer_iff.mpr fun u => ⟨Hn v (le hv) u, fun h => ?_⟩
      have := Hn v⁻¹ (inv_mem (le hv)) _ h
      simpa [mul_assoc] using this
    have supdec : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M), H' ≤ G →
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) → ∀ x ∈ H ⊔ H', ∃ u ∈ H, ∃ v ∈ H', x = u * v := by
      intro H H' le Hn x hx
      have : x ∈ (H : Set (M ≃ₗ[ZMod p] M)) * (H' : Set (M ≃ₗ[ZMod p] M)) := by
        rw [← Subgroup.coe_mul_of_right_le_normalizer_left H H' (normz H H' le Hn)]
        exact hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp this
      exact ⟨u, hu, v, hv, rfl⟩
    have supnorm : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M),
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) → (∀ g ∈ G, ∀ x ∈ H', g * x * g⁻¹ ∈ H') →
        ∀ g ∈ G, ∀ x ∈ H ⊔ H', g * x * g⁻¹ ∈ H ⊔ H' := by
      intro H H' Hn Hn' g hg x hx
      have le : H ⊔ H' ≤ (H ⊔ H').comap (MulAut.conj g).toMonoidHom := by
        refine sup_le (fun y hy => ?_) (fun y hy => ?_)
        · exact (le_sup_left : H ≤ H ⊔ H') (Hn g hg y hy)
        · exact (le_sup_right : H' ≤ H ⊔ H') (Hn' g hg y hy)
      exact le hx
    have PA : P ≤ A := by
      by_contra notPA
      have HE : P ⊔ A ≤ E := sup_le PE AE.le
      have AH : A < P ⊔ A := lt_of_le_of_ne le_sup_right fun h =>
        notPA (h ▸ (le_sup_left : P ≤ P ⊔ A))
      have EH : E ≤ P ⊔ A := minE.le_of_le ⟨AH, HE.trans ED, supnorm P A Pnorm Anorm⟩ HE
      have PP : P ≤ ⁅P, P⁆ := by
        refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
        obtain ⟨u, hu, v, hv, rfl⟩ := supdec P A AG Pnorm x (EH hx)
        obtain ⟨u', hu', v', hv', rfl⟩ := supdec P A AG Pnorm y (EH hy)
        have central : ∀ w ∈ A, ∀ z ∈ E, Commute w z := fun w hw z hz =>
          ((memC z).mp (EC hz)).2 w hw
        have e : ⁅u * v, u' * v'⁆ = ⁅u, u'⁆ := by
          have c1 : Commute v u' := central v hv u' (PE hu')
          have c2 : Commute v v' := Acomm v hv v' hv'
          have c3 : Commute v' u := central v' hv' u (PE hu)
          have s1 : (u * v) * (u' * v') = (u * u') * (v * v') := by
            rw [mul_assoc, ← mul_assoc v, c1.eq, mul_assoc u', ← mul_assoc]
          have s2 : (u' * v') * (u * v) = (u' * u) * (v' * v) := by
            rw [mul_assoc, ← mul_assoc v', c3.eq, mul_assoc u, ← mul_assoc]
          have s3 : ⁅u * v, u' * v'⁆ = ((u * v) * (u' * v')) * ((u' * v') * (u * v))⁻¹ := by
            rw [commutatorElement_def]; group
          have s4 : ⁅u, u'⁆ = (u * u') * (u' * u)⁻¹ := by
            rw [commutatorElement_def]; group
          rw [s3, s4, s1, s2, c2.eq, mul_inv_rev (u' * u), mul_assoc (u * u'),
            mul_inv_cancel_left]
        rw [e]
        exact Subgroup.commutator_mem_commutator hu hu'
      have Pbot : P = ⊥ := by
        have below : ∀ n, P ≤ (derivedSeries G n).map G.subtype := by
          intro n
          induction n with
          | zero =>
            rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
            exact PE.trans EG
          | succ n ih =>
            rw [derivedSeries_succ, Subgroup.map_commutator]
            exact PP.trans (Subgroup.commutator_mono ih ih)
        obtain ⟨n, hn⟩ := sol.solvable
        have := below n
        rw [hn, Subgroup.map_bot] at this
        exact le_bot_iff.mp this
      exact notPA (Pbot ▸ bot_le)
    have NC : F ⊔ E ≤ C := sup_le FC EC
    have FE : ∀ x ∈ F, ∀ y ∈ E, Commute x y := fun x hx y hy => ((memD y).mp (ED hy)).2 x hx
    have NSF : F ⊔ E ∈ SF := by
      refine ⟨AF.trans le_sup_left, NC, supnorm F E Fnorm Enorm, fun x hx y hy => ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := supdec F E EG Fnorm x hx
      obtain ⟨u', hu', v', hv', rfl⟩ := supdec F E EG Fnorm y hy
      have e : (u * v) * (u' * v') * (u * v)⁻¹ * (u' * v')⁻¹ =
          (u * u' * u⁻¹ * u'⁻¹) * (v * v' * v⁻¹ * v'⁻¹) := by
        have c1 : Commute u' v := FE u' hu' v hv
        have c2 : Commute u v' := FE u hu v' hv'
        have s1 : (u * v) * (u' * v') = (u * u') * (v * v') := by
          rw [mul_assoc, ← mul_assoc v, ← c1.eq, mul_assoc u', ← mul_assoc]
        have s2 : (u' * v') * (u * v) = (u' * u) * (v' * v) := by
          rw [mul_assoc, ← mul_assoc v', ← c2.eq, mul_assoc u, ← mul_assoc]
        have wE : (v * v') * (v' * v)⁻¹ ∈ E :=
          mul_mem (mul_mem hv hv') (inv_mem (mul_mem hv' hv))
        have c3 : Commute ((v * v') * (v' * v)⁻¹) (u' * u)⁻¹ :=
          Commute.inv_right (Commute.mul_right (FE u' hu' _ wE).symm (FE u hu _ wE).symm)
        calc (u * v) * (u' * v') * (u * v)⁻¹ * (u' * v')⁻¹
            = ((u * v) * (u' * v')) * ((u' * v') * (u * v))⁻¹ := by group
          _ = (u * u') * (((v * v') * (v' * v)⁻¹) * (u' * u)⁻¹) := by
              rw [s1, s2, mul_inv_rev (u' * u)]; simp only [mul_assoc]
          _ = (u * u') * ((u' * u)⁻¹ * ((v * v') * (v' * v)⁻¹)) := by rw [c3.eq]
          _ = (u * u' * u⁻¹ * u'⁻¹) * (v * v' * v⁻¹ * v'⁻¹) := by group
      rw [e]
      exact mul_mem (Fcomm u hu u' hu') (PA (Subgroup.commutator_mem_commutator hv hv'))
    have NF : F ⊔ E ≤ F := maxF.le_of_ge NSF le_sup_left
    have EF : E ≤ F := le_sup_right.trans NF
    exact AE.not_ge fun x hx => DF x (ED hx) (EF hx)
  -- the commutator pairing
  have comm_mul : ∀ x x' c : M ≃ₗ[ZMod p] M, x * x' * c * (x * x')⁻¹ * c⁻¹ =
      (x * (x' * c * x'⁻¹ * c⁻¹) * x⁻¹) * (x * c * x⁻¹ * c⁻¹) := by
    intro x x' c
    group
  have same : ∀ x y y' : M ≃ₗ[ZMod p] M, x * y * x⁻¹ * y⁻¹ = x * y' * x⁻¹ * y'⁻¹ →
      x⁻¹ * (y⁻¹ * y') = (y⁻¹ * y') * x⁻¹ := by
    intro x y y' h
    have h1 : y * x⁻¹ * y⁻¹ = y' * x⁻¹ * y'⁻¹ := by
      apply mul_left_cancel (a := x)
      simpa only [mul_assoc] using h
    calc x⁻¹ * (y⁻¹ * y') = y⁻¹ * (y * x⁻¹ * y⁻¹) * y' := by group
      _ = y⁻¹ * (y' * x⁻¹ * y'⁻¹) * y' := by rw [h1]
      _ = (y⁻¹ * y') * x⁻¹ := by group
  have triv : ∀ x c : M ≃ₗ[ZMod p] M, Commute x c → x * c * x⁻¹ * c⁻¹ = 1 := by
    intro x c h
    rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]
  have homF : ∀ c : M ≃ₗ[ZMod p] M, (∀ x ∈ F, x * c * x⁻¹ * c⁻¹ ∈ A) →
      ∃ φ : F →* K, ∀ x : F, (φ x).1 = emb (x.1 * c * x.1⁻¹ * c⁻¹) := by
    intro c hc
    refine ⟨{ toFun := fun x => ⟨emb _, genK _ (hc x.1 x.2)⟩, map_one' := ?_,
              map_mul' := ?_ }, fun _ => rfl⟩
    · apply Subtype.ext
      change emb ((1 : M ≃ₗ[ZMod p] M) * c * 1⁻¹ * c⁻¹) = 1
      rw [triv 1 c (Commute.one_left c), map_one]
    · intro x x'
      apply Subtype.ext
      change emb (x.1 * x'.1 * c * (x.1 * x'.1)⁻¹ * c⁻¹) =
        emb (x.1 * c * x.1⁻¹ * c⁻¹) * emb (x'.1 * c * x'.1⁻¹ * c⁻¹)
      rw [← map_mul]
      apply congrArg
      have m := hc x'.1 x'.2
      have e : x.1 * (x'.1 * c * x'.1⁻¹ * c⁻¹) * x.1⁻¹ = x'.1 * c * x'.1⁻¹ * c⁻¹ := by
        rw [← Fcent x.1 x.2 _ m, mul_inv_cancel_right]
      rw [comm_mul, e]
      exact Acomm _ m _ (hc x.1 x.2)
  choose χ hχ using fun y : F => homF y.1 (fun x hx => Fcomm x hx y.1 y.2)
  have finHom : Finite (F →* K) := Finite.of_injective (fun g => (g : F → K)) DFunLike.coe_injective
  have χeq : ∀ c : M ≃ₗ[ZMod p] M, ∀ φ : F →* K,
      (∀ x : F, (φ x).1 = emb (x.1 * c * x.1⁻¹ * c⁻¹)) → ∀ y : F, χ y = φ →
      ∀ x ∈ F, x * (y.1⁻¹ * c) = (y.1⁻¹ * c) * x := by
    intro c φ hφ y h x hx
    have h1 := DFunLike.congr_fun h ⟨x⁻¹, inv_mem hx⟩
    have h2 := congrArg Subtype.val h1
    rw [hχ, hφ] at h2
    simpa only [inv_inv] using same x⁻¹ y.1 c (emb_inj h2)
  have distinct : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), H ≤ F →
      Nat.card (H ⧸ A.subgroupOf H) ≤ Nat.card (χ '' {y : F | y.1 ∈ H}) := by
    intro H HF
    let φ : H ⧸ A.subgroupOf H → χ '' {y : F | y.1 ∈ H} := fun q =>
      ⟨χ ⟨q.out.1, HF q.out.2⟩, ⟨q.out.1, HF q.out.2⟩, q.out.2, rfl⟩
    apply Nat.card_le_card_of_injective φ
    intro q q' h
    have h' : χ ⟨q.out.1, HF q.out.2⟩ = χ ⟨q'.out.1, HF q'.out.2⟩ := congrArg Subtype.val h
    have cen := χeq q'.out.1 _ (hχ ⟨q'.out.1, HF q'.out.2⟩) _ h'
    have mem : q.out.1⁻¹ * q'.out.1 ∈ A :=
      ZF _ (mul_mem (inv_mem (HF q.out.2)) (HF q'.out.2)) cen
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.mpr mem
  have count : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), A ≤ H → H ≤ F →
      ∀ W : Set (Module.End (ZMod p) M), (∀ T ∈ W, T ∈ B) →
      (∀ T ∈ W, ∀ y ∈ H, emb y * T = T * emb y) →
      Nat.card W ^ Nat.card (H ⧸ A.subgroupOf H) ≤ p ^ (a * D ^ 2) := by
    intro H AH HF W WB WH
    let CH : Subgroup F := (Subgroup.centralizer (H : Set (M ≃ₗ[ZMod p] M))).subgroupOf F
    have memCH : ∀ c : F, c ∈ CH ↔ ∀ y ∈ H, y * c.1 = c.1 * y := by
      intro c
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      rfl
    have fac : ∀ φ ∈ χ '' {y : F | y.1 ∈ H}, ∀ x x' : F,
        (QuotientGroup.mk x : F ⧸ CH) = QuotientGroup.mk x' → φ x = φ x' := by
      rintro _ ⟨y, yH, rfl⟩ x x' h
      have c := (memCH _).mp (QuotientGroup.eq.mp h)
      have one : χ y (x⁻¹ * x') = 1 := by
        apply Subtype.ext
        rw [hχ]
        have cm : Commute (x⁻¹ * x').1 y.1 := (c y.1 yH).symm
        rw [triv _ _ cm, map_one]
        rfl
      have := congrArg (χ y) (mul_inv_cancel_left x x')
      rw [map_mul, one, mul_one] at this
      exact this
    have le := (distinct H HF).trans
      (homs_le (QuotientGroup.mk : F → F ⧸ CH) QuotientGroup.mk_surjective _ fac).2
    obtain ⟨e⟩ : Nonempty (Fin (Nat.card (H ⧸ A.subgroupOf H)) ↪ F ⧸ CH) := by
      have := Fintype.ofFinite (F ⧸ CH)
      apply Function.Embedding.nonempty_of_card_le
      rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    let x : Fin (Nat.card (H ⧸ A.subgroupOf H)) → F := fun i => (e i).out
    have sep : ∀ i j, i ≠ j → ∃ y : H, y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹ ≠
        y.1 * (x j).1 * y.1⁻¹ * (x j).1⁻¹ := by
      intro i j ne
      by_contra h
      push Not at h
      apply ne
      apply e.injective
      rw [← (e i).out_eq', ← (e j).out_eq']
      refine QuotientGroup.eq.mpr ((memCH _).mpr fun y hy => ?_)
      have := same y⁻¹ (x i).1 (x j).1 (by simpa using h ⟨y⁻¹, inv_mem hy⟩)
      rw [inv_inv] at this
      exact this
    have xK : ∀ i, emb (x i).1 ∈ B := fun i k hk =>
      (comK (x i).1 (Fcent _ (x i).2 α αA).symm k hk).symm
    have mem : ∀ T : Fin (Nat.card (H ⧸ A.subgroupOf H)) → W,
        (∑ i, emb (x i).1 * (T i).1) ∈ B := by
      intro T
      refine sum_mem fun i _ k hk => ?_
      rw [← mul_assoc, xK i k hk, mul_assoc, WB _ (T i).2 k hk, mul_assoc]
    let Φ : (Fin (Nat.card (H ⧸ A.subgroupOf H)) → W) → B := fun T => ⟨_, mem T⟩
    have inj : Function.Injective Φ := by
      intro T U h
      have h' : ∑ i, emb (x i).1 * ((T i).1 - (U i).1) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      have AcF : ∀ (y : H) i, y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹ ∈ A := fun y i =>
        Fcomm _ (HF y.2) _ (x i).2
      have zero := eig_indep (Y := H) (K : Set (Module.End (ZMod p) M)) Kcomm
        (fun _ hu _ hv => sub_mem hu hv) Kunit (fun y => emb y.1)
        (fun y k hk => comK y.1 (Fcent _ (HF y.2) α αA).symm k hk)
        (fun y i => emb (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹))
        (fun y i => genK _ (AcF y i)) Finset.univ
        (fun i => emb (x i).1 * ((T i).1 - (U i).1))
        (fun y i _ => by
          have cΔ : emb y.1 * ((T i).1 - (U i).1) = ((T i).1 - (U i).1) * emb y.1 := by
            rw [mul_sub, sub_mul, WH _ (T i).2 y.1 y.2, WH _ (U i).2 y.1 y.2]
          have g : y.1 * (x i).1 = (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹) * (x i).1 * y.1 := by group
          calc emb y.1 * (emb (x i).1 * ((T i).1 - (U i).1))
              = emb (y.1 * (x i).1) * ((T i).1 - (U i).1) := by rw [map_mul, mul_assoc]
            _ = emb (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹) * emb (x i).1 *
                  (emb y.1 * ((T i).1 - (U i).1)) := by
                conv_lhs => rw [g]
                rw [map_mul, map_mul]
                simp only [mul_assoc]
            _ = _ := by rw [cΔ]; simp only [mul_assoc])
        (fun i _ j _ ne => by
          obtain ⟨y, hy⟩ := sep i j ne
          exact ⟨y, fun h => hy (emb_inj h)⟩)
        h' (fun y => emb_unit _)
      funext i
      apply Subtype.ext
      exact sub_eq_zero.mp ((emb_unit _).mul_right_eq_zero.mp (zero i (Finset.mem_univ i)))
    have := (Nat.card_le_card_of_injective Φ inj).trans cardB
    rwa [Nat.card_fun, Nat.card_fin] at this
  -- sizes
  let Q := F ⧸ A.subgroupOf F
  let n := Nat.card Q
  have Fsize : Nat.card F = n * Nat.card A := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf F)
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe AF).toEquiv] at h
  have nD : n ≤ D ^ 2 := by
    have h := count F AF le_rfl (K : Set (Module.End (ZMod p) M))
      (fun T hT k hk => Kcomm k hk T hT)
      (fun T hT y hy => comK y (Fcent y hy α αA).symm T hT)
    rw [show Nat.card (K : Set (Module.End (ZMod p) M)) = p ^ a from cardK, ← pow_mul] at h
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right pp.one_lt).mp h) apos
  have centbound : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), A ≤ H → H ≤ F →
      ∀ S : Set (Module.End (ZMod p) M), emb α ∈ S →
      (∀ y ∈ H, ∀ T ∈ Cent S, emb y * T = T * emb y) →
      ∃ e, Nat.card (Cent S) = p ^ e ∧ e * Nat.card (H ⧸ A.subgroupOf H) ≤ a * D ^ 2 := by
    intro H AH HF S αS com
    refine ⟨_, card_submodule, ?_⟩
    have h := count H AH HF (Cent S : Set (Module.End (ZMod p) M))
      (fun T hT => KofCent T (hT _ αS))
      (fun T hT y hy => com y hy T hT)
    rw [show Nat.card (Cent S : Set (Module.End (ZMod p) M)) =
        p ^ Module.finrank (ZMod p) (Cent S) from card_submodule, ← pow_mul] at h
    exact (Nat.pow_le_pow_iff_right pp.one_lt).mp h
  -- generators of `F` over `A`
  obtain ⟨s, f, fF, fgen, fchain, ftot⟩ := gen_chain F A AF
  have sn : 2 ^ s ≤ n := by
    rw [Fsize] at ftot
    exact Nat.le_of_mul_le_mul_right ftot Nat.card_pos
  have zα : Subgroup.zpowers α = A := hα
  have Hgen : Subgroup.closure (insert α (Set.range f)) = F := by
    rw [← fgen, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, zα]
  -- the centraliser of `A` over `F`
  have CbyF : Nat.card C ≤ n ^ s * Nat.card F := by
    let ψ : C → (Fin s → Q) := fun c i =>
      QuotientGroup.mk ⟨c.1 * f i * c.1⁻¹, Fnorm c.1 ((memC _).mp c.2).1 _ (fF i)⟩
    have fib : ∀ c c' : C, ψ c = ψ c' → c.1⁻¹ * c'.1 ∈ F := by
      intro c c' h
      have main : ∀ d ∈ C, (∀ i, (f i)⁻¹ * d * f i * d⁻¹ ∈ A) → d ∈ F := by
        intro d dC gens
        have cA : ∀ w ∈ A, Commute w d := fun w hw => ((memC d).mp dC).2 w hw
        have all : ∀ x ∈ F, x * d * x⁻¹ * d⁻¹ ∈ A := by
          let T : Subgroup (M ≃ₗ[ZMod p] M) :=
            { carrier := {x | x ∈ F ∧ x * d * x⁻¹ * d⁻¹ ∈ A}
              one_mem' := ⟨one_mem _, by
                rw [triv 1 d (Commute.one_left d)]
                exact one_mem _⟩
              mul_mem' := by
                intro x y hx hy
                refine ⟨mul_mem hx.1 hy.1, ?_⟩
                rw [comm_mul]
                exact mul_mem (Anorm x (FG hx.1) _ hy.2) hx.2
              inv_mem' := by
                intro x hx
                refine ⟨inv_mem hx.1, ?_⟩
                have h1 := Anorm x⁻¹ (inv_mem (FG hx.1)) _ (inv_mem hx.2)
                have e : x⁻¹ * d * x⁻¹⁻¹ * d⁻¹ = x⁻¹ * (x * d * x⁻¹ * d⁻¹)⁻¹ * x⁻¹⁻¹ := by group
                rwa [e] }
          have AT : A ≤ T := by
            intro x hx
            refine ⟨AF hx, ?_⟩
            rw [triv x d (cA x hx)]
            exact one_mem _
          have fT : ∀ i, f i ∈ T := by
            intro i
            have : (f i)⁻¹ ∈ T := ⟨inv_mem (fF i), by simpa only [inv_inv] using gens i⟩
            simpa only [inv_inv] using inv_mem this
          have FT : F ≤ T := by
            conv_lhs => rw [← fgen]
            refine sup_le AT ((Subgroup.closure_le T).mpr ?_)
            rintro _ ⟨i, rfl⟩
            exact fT i
          exact fun x hx => (FT hx).2
        obtain ⟨φ, hφ⟩ := homF d all
        have mem : φ ∈ χ '' {y : F | y.1 ∈ F} := by
          by_contra out
          have fac : ∀ ψ' ∈ insert φ (χ '' {y : F | y.1 ∈ F}), ∀ x x' : F,
              (QuotientGroup.mk x : Q) = QuotientGroup.mk x' → ψ' x = ψ' x' := by
            intro ψ' hψ x x' e
            have m : (x⁻¹ * x').1 ∈ A := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp e)
            have one : ψ' (x⁻¹ * x') = 1 := by
              rcases hψ with rfl | ⟨y, _, rfl⟩
              · apply Subtype.ext
                rw [hφ, triv _ _ (cA _ m), map_one]
                rfl
              · apply Subtype.ext
                have cm : Commute (x⁻¹ * x').1 y.1 := Fcent y.1 y.2 _ m
                rw [hχ, triv _ _ cm, map_one]
                rfl
            have := congrArg ψ' (mul_inv_cancel_left x x')
            rw [map_mul, one, mul_one] at this
            exact this
          have big := (homs_le (QuotientGroup.mk : F → Q) QuotientGroup.mk_surjective _ fac).2
          rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem out (Set.toFinite _),
            ← Nat.card_coe_set_eq] at big
          have h1 : n ≤ Nat.card (χ '' {y : F | y.1 ∈ F}) := distinct F le_rfl
          have h2 : Nat.card (χ '' {y : F | y.1 ∈ F}) + 1 ≤ n := big
          omega
        obtain ⟨y, _, e⟩ := mem
        have cen := χeq d φ hφ y e
        have yC : y.1 ∈ C := FC y.2
        have := CF _ (mul_mem (inv_mem yC) dC) cen
        have := mul_mem y.2 this
        rwa [mul_inv_cancel_left] at this
      apply main _ (mul_mem (inv_mem c.2) c'.2)
      intro i
      have hq : (QuotientGroup.mk (⟨c.1 * f i * c.1⁻¹,
              Fnorm c.1 ((memC _).mp c.2).1 _ (fF i)⟩ : F) : F ⧸ A.subgroupOf F) =
          QuotientGroup.mk (⟨c'.1 * f i * c'.1⁻¹, Fnorm c'.1 ((memC _).mp c'.2).1 _ (fF i)⟩ : F) :=
        congrFun h i
      have m : (c.1 * f i * c.1⁻¹)⁻¹ * (c'.1 * f i * c'.1⁻¹) ∈ A :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
      have m' := Anorm c.1⁻¹ (inv_mem ((memC _).mp c.2).1) _ m
      have e : (f i)⁻¹ * (c.1⁻¹ * c'.1) * f i * (c.1⁻¹ * c'.1)⁻¹ =
          c.1⁻¹ * ((c.1 * f i * c.1⁻¹)⁻¹ * (c'.1 * f i * c'.1⁻¹)) * c.1⁻¹⁻¹ := by group
      rwa [e]
    let enc : C → (Fin s → Q) × F := fun c =>
      (ψ c, if h : (Function.invFun ψ (ψ c)).1⁻¹ * c.1 ∈ F then ⟨_, h⟩ else 1)
    have inj : Function.Injective enc := by
      intro c c' h
      have h1 : ψ c = ψ c' := congrArg Prod.fst h
      have r1 : (Function.invFun ψ (ψ c)).1⁻¹ * c.1 ∈ F :=
        fib _ _ (Function.invFun_eq ⟨c, rfl⟩)
      have r2 : (Function.invFun ψ (ψ c')).1⁻¹ * c'.1 ∈ F :=
        fib _ _ (Function.invFun_eq ⟨c', rfl⟩)
      have h2 := congrArg Prod.snd h
      simp only [enc, dif_pos r1, dif_pos r2] at h2
      have h3 := congrArg Subtype.val h2
      dsimp only at h3
      rw [h1] at h3
      exact Subtype.ext (mul_left_cancel h3)
    refine (Nat.card_le_card_of_injective enc inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  have GbyC : Nat.card G ≤ a * Nat.card C := by
    have act : ∀ g : G, ∃ σ : K ≃ₐ[ZMod p] K, ∀ k : K, (σ k).1 = emb g.1 * k.1 * emb g.1⁻¹ := by
      intro g
      let h : K →ₐ[ZMod p] K :=
        { toFun := fun k => ⟨_, Kconj g.1 g.2 k.1 k.2⟩
          map_one' := Subtype.ext (by
            change emb g.1 * 1 * emb g.1⁻¹ = 1
            rw [mul_one, emb_cancel])
          map_mul' := fun x y => Subtype.ext (conj_mul g.1 x.1 y.1)
          map_zero' := Subtype.ext (by
            change emb g.1 * 0 * emb g.1⁻¹ = 0
            rw [mul_zero, zero_mul])
          map_add' := fun x y => Subtype.ext (by
            change emb g.1 * (x.1 + y.1) * emb g.1⁻¹ =
              emb g.1 * x.1 * emb g.1⁻¹ + emb g.1 * y.1 * emb g.1⁻¹
            rw [mul_add, add_mul])
          commutes' := fun r => Subtype.ext (by
            change emb g.1 * algebraMap (ZMod p) (Module.End (ZMod p) M) r * emb g.1⁻¹ =
              algebraMap (ZMod p) (Module.End (ZMod p) M) r
            rw [← Algebra.commutes r (emb g.1), mul_assoc, emb_cancel, mul_one]) }
      have inj : Function.Injective h := RingHom.injective h.toRingHom
      exact ⟨AlgEquiv.ofBijective h (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩
    choose σ hσ using act
    have fib : ∀ g g' : G, σ g = σ g' → g.1⁻¹ * g'.1 ∈ C := by
      intro g g' h
      refine (memC _).mpr ⟨mul_mem (inv_mem g.2) g'.2, fun x hx => ?_⟩
      have e := congrArg Subtype.val (DFunLike.congr_fun h ⟨emb x, genK x hx⟩)
      rw [hσ, hσ] at e
      change emb g.1 * emb x * emb g.1⁻¹ = emb g'.1 * emb x * emb g'.1⁻¹ at e
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      have e' := emb_inj e
      calc x * (g.1⁻¹ * g'.1) = g.1⁻¹ * (g.1 * x * g.1⁻¹) * g'.1 := by group
        _ = g.1⁻¹ * (g'.1 * x * g'.1⁻¹) * g'.1 := by rw [e']
        _ = (g.1⁻¹ * g'.1) * x := by group
    have : Finite (K ≃ₐ[ZMod p] K) :=
      Finite.of_injective (fun e => (e : K → K)) DFunLike.coe_injective
    have cardAut : Nat.card (K ≃ₐ[ZMod p] K) ≤ a := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    let enc : G → (K ≃ₐ[ZMod p] K) × C := fun g =>
      (σ g, if h : (Function.invFun σ (σ g)).1⁻¹ * g.1 ∈ C then ⟨_, h⟩ else 1)
    have inj : Function.Injective enc := by
      intro g g' h
      have h1 : σ g = σ g' := congrArg Prod.fst h
      have r1 : (Function.invFun σ (σ g)).1⁻¹ * g.1 ∈ C := fib _ _ (Function.invFun_eq ⟨g, rfl⟩)
      have r2 : (Function.invFun σ (σ g')).1⁻¹ * g'.1 ∈ C := fib _ _ (Function.invFun_eq ⟨g', rfl⟩)
      have h2 := congrArg Prod.snd h
      simp only [enc, dif_pos r1, dif_pos r2] at h2
      have h3 := congrArg Subtype.val h2
      dsimp only at h3
      rw [h1] at h3
      exact Subtype.ext (mul_left_cancel h3)
    refine (Nat.card_le_card_of_injective enc inj).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_right _ cardAut
  have Gsize : Nat.card G ≤ a * n ^ s * Nat.card F := by
    rw [mul_assoc]
    exact GbyC.trans (Nat.mul_le_mul_left _ CbyF)
  -- generators of `G` over `F`
  obtain ⟨t, g, gG, ggen, _, gtot⟩ := gen_chain G F FG
  have tsmall : 2 ^ t ≤ a * n ^ s := Nat.le_of_mul_le_mul_right (gtot.trans Gsize) Nat.card_pos
  have allgen : Subgroup.closure (insert α (Set.range f) ∪ Set.range g) = G := by
    rw [Subgroup.closure_union, Hgen, ggen]
  have nval : Nat.card F / Nat.card A = n := by
    rw [Fsize, Nat.mul_div_cancel _ Nat.card_pos]
  obtain ⟨z, cz, zn⟩ := centbound F AF le_rfl (insert (emb α) (Set.range fun j => emb (f j)))
    (Set.mem_insert _ _) (by
      intro y hy T hT
      rw [← Hgen] at hy
      refine comm_closure _ T ?_ y hy
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hT _ (Set.mem_insert _ _)
      · exact hT _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine ⟨s, t, α, f, g, allgen.symm, ?_⟩
  unfold Valid
  dsimp only
  rw [allgen, Hgen, zα, nval, Kα]
  refine ⟨D, z, aD, apos, sn, nD, tsmall, ?_, Gsize, cardK, ?_, ?_, ?_, ?_, cz, zn⟩
  · rw [Fsize]
    exact Nat.mul_le_mul_left _ cardA
  · exact fun i => Fcent _ (fF i) α αA
  · exact fun i j _ => genK _ (Fcomm _ (fF j) _ (fF i))
  · intro i
    have HF : A ⊔ Subgroup.closure (f '' {j | j < i}) ≤ F := by
      refine sup_le AF ((Subgroup.closure_le F).mpr ?_)
      rintro _ ⟨j, _, rfl⟩
      exact fF j
    obtain ⟨e, ce, le⟩ := centbound (A ⊔ Subgroup.closure (f '' {j | j < i})) le_sup_left HF
      (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) (Set.mem_insert _ _) (by
        intro y hy T hT
        have hy' : y ∈ Subgroup.closure ((A : Set (M ≃ₗ[ZMod p] M)) ∪ f '' {j | j < i}) := by
          rw [Subgroup.closure_union, Subgroup.closure_eq]
          exact hy
        refine comm_closure _ T ?_ y hy'
        rintro x (hx | ⟨j, hj, rfl⟩)
        · exact KofCent T (hT _ (Set.mem_insert _ _)) _ (genK x hx)
        · exact hT _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
    refine ⟨e, ce, le_trans (Nat.mul_le_mul_left e ?_) le⟩
    have h1 : 2 ^ (i : ℕ) * Nat.card A ≤
        Nat.card (A ⊔ Subgroup.closure (f '' {j | j < i}) : Subgroup (M ≃ₗ[ZMod p] M)) := fchain i
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (A.subgroupOf (A ⊔ Subgroup.closure (f '' {j | j < i})))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (le_sup_left : A ≤ A ⊔ Subgroup.closure (f '' {j | j < i}))).toEquiv] at h2
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 Nat.card_pos
  · intro j
    exact ⟨genK _ (Anorm _ (gG j) α αA), fun i => Fnorm _ (gG j) _ (fF i)⟩

/-! ### Counting -/

theorem fib_bound {S Λ T : Type*} [Finite Λ] [Finite T] (φ : S → Λ) (ψ : S → S → T)
    (inj : ∀ x0 x y : S, φ x = φ x0 → φ y = φ x0 → ψ x0 x = ψ x0 y → x = y) :
    Nat.card S ≤ Nat.card Λ * Nat.card T := by
  classical
  by_cases ne : Nonempty S
  swap
  · have : IsEmpty S := not_nonempty_iff.mp ne
    simp
  let enc : S → Λ × T := fun x => (φ x, ψ (Function.invFun φ (φ x)) x)
  have einj : Function.Injective enc := by
    intro x y h
    have h1 : φ x = φ y := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [enc] at h2
    rw [← h1] at h2
    have r : φ (Function.invFun φ (φ x)) = φ x := Function.invFun_eq ⟨x, rfl⟩
    exact inj _ x y r.symm (h1.symm.trans r.symm) h2
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective enc einj

/-- A set covered by the fibres indexed by `I` has at most the sum of their sizes. -/
theorem cover_bound {X I : Type*} [Finite X] [Finite I] (S : Set X) (P : I → Set X) (b : ℕ)
    (cover : ∀ x ∈ S, ∃ i, x ∈ P i) (size : ∀ i, Nat.card (P i) ≤ b) :
    Nat.card S ≤ Nat.card I * b := by
  classical
  have := Fintype.ofFinite I
  choose c hc using fun x : S => cover x.1 x.2
  let enc : S → Σ i, P i := fun x => ⟨c x, x.1, hc x⟩
  have inj : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ i, P i => (z.2 : X)) h)
  refine (Nat.card_le_card_of_injective enc inj).trans ?_
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => size i

theorem tuples_in {G : Type*} [Finite G] (m : ℕ) (S : Set G) :
    Nat.card {u : Fin m → G | ∀ j, u j ∈ S} = Nat.card S ^ m := by
  have e : {u : Fin m → G | ∀ j, u j ∈ S} ≃ (Fin m → S) :=
    Equiv.subtypePiEquivPi (p := fun _ x => x ∈ S)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

def Good {m : ℕ} (u : Fin m → (M ≃ₗ[ZMod p] M)) : Prop :=
  Group.IsSolvable (Subgroup.closure (Set.range u)) ∧ Irr (Subgroup.closure (Set.range u))

theorem card_GL_le : Nat.card (M ≃ₗ[ZMod p] M) ≤ p ^ (Module.finrank (ZMod p) M) ^ 2 := by
  refine (Nat.card_le_card_of_injective _ (emb_inj (p := p) (M := M))).trans_eq ?_
  rw [card_submodule (p := p), Module.finrank_linearMap, pow_two]

theorem prime_le_pow (k : ℕ) : 2 ^ k ≤ p ^ k :=
  Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k

theorem log_bounds (d : ℕ) (hd : 1 ≤ d) :
    Nat.log 2 d ≤ d ∧ Nat.log 2 d ^ 2 ≤ 2 * d ∧ Nat.log 2 d ^ 3 ≤ 4 * d := by
  have h : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  exact ⟨Nat.log_le_self 2 d, (sq_le _).trans (Nat.mul_le_mul_left 2 h),
    (cube_le _).trans (Nat.mul_le_mul_left 4 h)⟩

/-- Size bounds that follow from `Valid`. -/
theorem valid_numbers (d a D n s t : ℕ) (hd : 1 ≤ d) (ha : 0 < a) (aD : a * D = d)
    (sn : 2 ^ s ≤ n) (nD : n ≤ D ^ 2) (tn : 2 ^ t ≤ a * n ^ s) :
    a ≤ d ∧ D ≤ d ∧ 0 < n ∧ s ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 2 * Nat.log 2 d + 1 ∧
      n < 2 ^ (Nat.log 2 n + 1) ∧ a < 2 ^ (Nat.log 2 a + 1) ∧ Nat.log 2 a + 1 ≤ a ∧
      Nat.log 2 a ≤ Nat.log 2 d ∧ t ≤ Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s := by
  have n0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos s) sn
  have ad : a ≤ d := aD ▸ Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at aD; omega)
  have Dd : D ≤ d := aD ▸ Nat.le_mul_of_pos_left D ha
  have nlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have alt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have dlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by omega) d
  have ls : s ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) sn
  have lnd : Nat.log 2 n ≤ 2 * Nat.log 2 d + 1 := by
    have h : n < 2 ^ (2 * Nat.log 2 d + 2) := by
      have e : 2 ^ (2 * Nat.log 2 d + 2) = (2 ^ (Nat.log 2 d + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [e]
      exact lt_of_le_of_lt (nD.trans (Nat.pow_le_pow_left Dd 2))
        (Nat.pow_lt_pow_left dlt (by omega))
    have := Nat.log_lt_of_lt_pow n0.ne' h
    omega
  have la : Nat.log 2 a + 1 ≤ a := by
    have h1 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha.ne'
    have h2 : Nat.log 2 a < 2 ^ Nat.log 2 a := Nat.lt_two_pow_self
    omega
  have tb : t ≤ Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s := by
    have h : 2 ^ t < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s + 1) := by
      refine lt_of_le_of_lt tn (lt_of_le_of_lt
        (Nat.mul_le_mul alt.le (Nat.pow_le_pow_left nlt.le s)) ?_)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h
    omega
  exact ⟨ad, Dd, n0, ls, lnd, nlt, alt, la, Nat.log_mono_right ad, tb⟩

theorem valid_size {s t : ℕ} {α : M ≃ₗ[ZMod p] M} {f : Fin s → (M ≃ₗ[ZMod p] M)}
    {g : Fin t → (M ≃ₗ[ZMod p] M)} (v : Valid α f g) (d : ℕ)
    (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    s ≤ 2 * Nat.log 2 d + 1 ∧ t ≤ 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3 ∧
      Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤ p ^ (22 * d) := by
  obtain ⟨D, z, aD, ha, sn, nD, tn, Hc, Gc, -⟩ := v
  rw [hd] at aD
  generalize Nat.card (Subgroup.closure (insert α (Set.range f))) /
    Nat.card (Subgroup.zpowers α) = n at *
  generalize Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {emb α}) = a at *
  obtain ⟨ad, -, n0, sl, ld, nlt, alt, la, lad, tb⟩ := valid_numbers d a D n s t d1 ha aD sn nD tn
  obtain ⟨L1, L2, -⟩ := log_bounds d d1
  have sL : s ≤ 2 * Nat.log 2 d + 1 := sl.trans ld
  have pp : p.Prime := Fact.out
  refine ⟨sL, ?_, ?_⟩
  · have h : (Nat.log 2 n + 1) * s ≤ (2 * Nat.log 2 d + 2) * (2 * Nat.log 2 d + 1) :=
      Nat.mul_le_mul (by omega) sL
    nlinarith
  · have n2 : n ≤ p ^ (Nat.log 2 n + 1) := nlt.le.trans (prime_le_pow _)
    have a2 : a ≤ p ^ (Nat.log 2 a + 1) := alt.le.trans (prime_le_pow _)
    have h1 : Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤
        p ^ ((Nat.log 2 a + 1) + (Nat.log 2 n + 1) * s + ((Nat.log 2 n + 1) + a)) := by
      refine Gc.trans ?_
      rw [pow_add, pow_add, pow_mul]
      refine Nat.mul_le_mul (Nat.mul_le_mul a2 (Nat.pow_le_pow_left n2 s)) (Hc.trans ?_)
      rw [pow_add]
      exact Nat.mul_le_mul_right _ n2
    refine h1.trans (Nat.pow_le_pow_right pp.pos ?_)
    have h2 : (Nat.log 2 n + 1) * s ≤ (Nat.log 2 n + 1) * Nat.log 2 n := Nat.mul_le_mul_left _ sl
    have h3 : (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ≤
        (2 * Nat.log 2 d + 2) * (2 * Nat.log 2 d + 2) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

set_option maxHeartbeats 2000000 in
theorem valid_count (s t d : ℕ) (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    Nat.card {x : (M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M)) |
      Valid x.1 x.2.1 x.2.2} ≤ p ^ (458 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  obtain ⟨L1, L2, L3⟩ := log_bounds d d1
  let F : (M ≃ₗ[ZMod p] M) → Set (Fin s → (M ≃ₗ[ZMod p] M)) := fun α =>
    {f | ∃ g : Fin t → (M ≃ₗ[ZMod p] M), Valid α f g}
  let Gs : (M ≃ₗ[ZMod p] M) → (Fin s → (M ≃ₗ[ZMod p] M)) → Set (Fin t → (M ≃ₗ[ZMod p] M)) :=
    fun α f => {g | Valid α f g}
  have Fbound : ∀ α, Nat.card (F α) ≤ p ^ (15 * d ^ 2) := by
    intro α
    by_cases ne : (F α).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]
      simp
    obtain ⟨f₀, g₀, v₀⟩ := ne
    obtain ⟨sL, -, -⟩ := valid_size v₀ d hd d1
    let a := Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {emb α})
    have ha : 0 < a ∧ a ≤ d ∧ Nat.card (Algebra.adjoin (ZMod p) {emb α}) = p ^ a := by
      obtain ⟨D, z, aD, ha, -, -, -, -, -, cK, -⟩ := v₀
      refine ⟨ha, ?_, cK⟩
      rw [hd] at aD
      refine aD ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => ?_)
      rw [h, mul_zero] at aD
      omega
    obtain ⟨apos, ad, cK⟩ := ha
    let X := d ^ 2 / a
    have step : ∀ i : Fin s, ∀ f ∈ F α,
        Nat.card {x | ∃ f' ∈ F α, (∀ j < i, f' j = f j) ∧ f' i = x} ≤
          p ^ (a * (i : ℕ) + X / 2 ^ (i : ℕ)) := by
      intro i f _
      let S := {x | ∃ f' ∈ F α, (∀ j < i, f' j = f j) ∧ f' i = x}
      by_cases ne : S.Nonempty
      swap
      · have h0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
        change Nat.card S ≤ _
        rw [h0]
        simp
      have facts : ∀ x ∈ S, α * x = x * α ∧
          (∀ j < i, emb (f j * x * (f j)⁻¹ * x⁻¹) ∈ Algebra.adjoin (ZMod p) {emb α}) ∧
          ∃ e, Nat.card (Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i}))) = p ^ e ∧
            e * 2 ^ (i : ℕ) ≤ X := by
        rintro x ⟨f', ⟨g, v⟩, agree, rfl⟩
        obtain ⟨D, z, aD, -, -, -, -, -, -, -, c1, c2, c3, -⟩ := v
        refine ⟨c1 i, fun j hj => ?_, ?_⟩
        · rw [← agree j hj]
          exact c2 i j hj
        · obtain ⟨e, ce, le⟩ := c3 i
          have img : (fun j => emb (f' j)) '' {j | j < i} = (fun j => emb (f j)) '' {j | j < i} :=
            Set.image_congr fun j hj => by rw [agree j hj]
          rw [img] at ce
          refine ⟨e, ce, le.trans (le_of_eq ?_)⟩
          rw [hd] at aD
          change a * D ^ 2 = d ^ 2 / a
          rw [← aD, mul_pow, pow_two a, mul_assoc, Nat.mul_div_cancel_left _ apos]
      obtain ⟨x₁, hx₁⟩ := ne
      obtain ⟨-, -, e, ce, eX⟩ := facts x₁ hx₁
      let lam : S → ({j : Fin s // j < i} → Algebra.adjoin (ZMod p) {emb α}) := fun x j =>
        ⟨_, (facts x.1 x.2).2.1 j.1 j.2⟩
      have mem : ∀ x0 x : S, lam x = lam x0 → emb (x0.1⁻¹ * x.1) ∈
          Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) := by
        intro x0 x h T hT
        rcases hT with rfl | ⟨j, hj, rfl⟩
        · have c : Commute α (x0.1⁻¹ * x.1) :=
            Commute.mul_right (Commute.inv_right (facts x0.1 x0.2).1) (facts x.1 x.2).1
          rw [← map_mul, ← map_mul, c.eq]
        · have q := emb_inj (congrArg Subtype.val (congrFun h ⟨j, hj⟩))
          change f j * x.1 * (f j)⁻¹ * x.1⁻¹ = f j * x0.1 * (f j)⁻¹ * x0.1⁻¹ at q
          have c : f j * (x0.1⁻¹ * x.1) = (x0.1⁻¹ * x.1) * f j := by
            have e1 : f j * x.1 * (f j)⁻¹ =
                (f j * x0.1 * (f j)⁻¹ * x0.1⁻¹) * x.1 := by
              rw [← q, inv_mul_cancel_right]
            calc f j * (x0.1⁻¹ * x.1)
                = (f j * x0.1 * (f j)⁻¹)⁻¹ * (f j * x.1 * (f j)⁻¹) * f j := by group
              _ = (x0.1⁻¹ * x.1) * f j := by rw [e1]; group
          rw [← map_mul, ← map_mul, c]
      let ψ : S → S → Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) := fun x0 x =>
        if h : lam x = lam x0 then ⟨_, mem x0 x h⟩ else 0
      have bound := fib_bound lam ψ (fun x0 x y hx hy h => by
        simp only [ψ, dif_pos hx, dif_pos hy] at h
        have := emb_inj (congrArg Subtype.val h)
        exact Subtype.ext (mul_left_cancel this))
      refine bound.trans ?_
      have ij : Nat.card {j : Fin s // j < i} = (i : ℕ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
        rw [this, Fin.card_Iio]
      rw [Nat.card_fun, ij, cK, ce, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right pp.pos (Nat.add_le_add_left
        ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr eX) _)
    refine (seq_count s (F α) _ step).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right pp.pos ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin s, a * (i : ℕ) ≤ a * (s * s) := by
      refine (Finset.sum_le_sum (g := fun _ => a * s)
        fun i _ => Nat.mul_le_mul_left a i.isLt.le).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have h2 : ∑ i : Fin s, X / 2 ^ (i : ℕ) ≤ 2 * X := by
      rw [Fin.sum_univ_eq_sum_range (fun i => X / 2 ^ i)]
      exact (Nat.geom_sum_le le_rfl X s).trans (by omega)
    have h3 : X ≤ d ^ 2 := Nat.div_le_self _ _
    have h4 : s * s ≤ (2 * Nat.log 2 d + 1) * (2 * Nat.log 2 d + 1) := Nat.mul_le_mul sL sL
    have h5 : s * s ≤ 13 * d := by nlinarith
    have h6 : a * (s * s) ≤ d * (13 * d) := Nat.mul_le_mul ad h5
    nlinarith
  have Gbound : ∀ α f, Nat.card (Gs α f) ≤ p ^ (442 * d ^ 2) := by
    intro α f
    by_cases ne : (Gs α f).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]
      simp
    obtain ⟨g₀, v₀⟩ := ne
    obtain ⟨sL, -, -⟩ := valid_size v₀ d hd d1
    let K := Algebra.adjoin (ZMod p) {emb α}
    let H := Subgroup.closure (insert α (Set.range f))
    let n := Nat.card H / Nat.card (Subgroup.zpowers α)
    let a := Module.finrank (ZMod p) K
    have v₀' := v₀
    obtain ⟨D, z, aD, apos, sn, nD, tn, Hc, -, cK, -, -, -, -, cz, zn⟩ := v₀'
    rw [hd] at aD
    change 0 < a at apos
    change a * D = d at aD
    change 2 ^ s ≤ n at sn
    change n ≤ D ^ 2 at nD
    change 2 ^ t ≤ a * n ^ s at tn
    change Nat.card H ≤ n * p ^ a at Hc
    change Nat.card K = p ^ a at cK
    change z * n ≤ a * D ^ 2 at zn
    obtain ⟨ad, Dd, n0, sl, ld, nlt, alt, la, lad, tb⟩ :=
      valid_numbers d a D n s t d1 apos aD sn nD tn
    let S := {x : M ≃ₗ[ZMod p] M | emb (x * α * x⁻¹) ∈ K ∧ ∀ i, x * f i * x⁻¹ ∈ H}
    have Sbound : Nat.card S ≤ p ^ (a + s * (Nat.log 2 n + 1 + a) + z) := by
      let lam : S → K × (Fin s → H) := fun x => (⟨_, x.2.1⟩, fun i => ⟨_, x.2.2 i⟩)
      have mem : ∀ x0 x : S, lam x = lam x0 → emb (x0.1⁻¹ * x.1) ∈
          Cent (insert (emb α) (Set.range fun j => emb (f j))) := by
        intro x0 x h T hT
        have conj : ∀ y : M ≃ₗ[ZMod p] M, x.1 * y * x.1⁻¹ = x0.1 * y * x0.1⁻¹ →
            y * (x0.1⁻¹ * x.1) = (x0.1⁻¹ * x.1) * y := by
          intro y e
          calc y * (x0.1⁻¹ * x.1) = x0.1⁻¹ * (x0.1 * y * x0.1⁻¹) * x.1 := by group
            _ = x0.1⁻¹ * (x.1 * y * x.1⁻¹) * x.1 := by rw [e]
            _ = (x0.1⁻¹ * x.1) * y := by group
        rcases hT with rfl | ⟨j, rfl⟩
        · have q := emb_inj (congrArg (fun z : K × (Fin s → H) => z.1.1) h)
          rw [← map_mul, ← map_mul, conj α q]
        · have q := congrArg (fun z : K × (Fin s → H) => (z.2 j).1) h
          dsimp only
          rw [← map_mul, ← map_mul, conj (f j) q]
      let ψ : S → S → Cent (insert (emb α) (Set.range fun j => emb (f j))) := fun x0 x =>
        if h : lam x = lam x0 then ⟨_, mem x0 x h⟩ else 0
      have bound := fib_bound lam ψ (fun x0 x y hx hy h => by
        simp only [ψ, dif_pos hx, dif_pos hy] at h
        have := emb_inj (congrArg Subtype.val h)
        exact Subtype.ext (mul_left_cancel this))
      refine bound.trans ?_
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, cK, cz]
      have Hp : Nat.card H ≤ p ^ (Nat.log 2 n + 1 + a) := by
        refine Hc.trans ?_
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (nlt.le.trans (prime_le_pow _))
      rw [pow_add, pow_add, mul_comm s, pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Hp s))
    have sub : Gs α f ⊆ {g | ∀ j, g j ∈ S} := by
      intro g v j
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, c4, -⟩ := v
      exact c4 j
    have h1 : Nat.card (Gs α f) ≤ Nat.card S ^ t :=
      (Nat.card_mono (Set.toFinite _) sub).trans_eq (tuples_in t S)
    refine h1.trans ((Nat.pow_le_pow_left Sbound t).trans ?_)
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    have zX : z ≤ a * D ^ 2 := (Nat.le_mul_of_pos_right z n0).trans zn
    have aX : a * (a * D ^ 2) = d ^ 2 := by rw [← aD]; ring
    have Xd : a * D ^ 2 ≤ d ^ 2 := (Nat.le_mul_of_pos_left _ apos).trans_eq aX
    have tz : z * t ≤ 4 * d ^ 2 := by
      have l1 : (Nat.log 2 a + 1) * z ≤ d ^ 2 :=
        (Nat.mul_le_mul la zX).trans_eq aX
      have ln : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 n0.ne'
      have l2 : (Nat.log 2 n + 1) * Nat.log 2 n ≤ 3 * n := by
        have q1 := sq_le (Nat.log 2 n)
        have q2 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
        nlinarith
      have l3 : (Nat.log 2 n + 1) * s ≤ 3 * n := (Nat.mul_le_mul_left _ sl).trans l2
      have l4 : z * ((Nat.log 2 n + 1) * s) ≤ 3 * d ^ 2 := by
        refine (Nat.mul_le_mul_left z l3).trans ?_
        have : z * (3 * n) = 3 * (z * n) := by ring
        rw [this]
        exact Nat.mul_le_mul_left 3 (zn.trans Xd)
      have := Nat.mul_le_mul_left z tb
      nlinarith
    have tL : t ≤ 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3 := (valid_size v₀ d hd d1).2.1
    have base : a + s * (Nat.log 2 n + 1 + a) ≤ d * (10 * Nat.log 2 d + 6) := by
      have q : Nat.log 2 n + 1 + a ≤ 5 * d := by omega
      have := Nat.mul_le_mul sL q
      nlinarith
    have main : (a + s * (Nat.log 2 n + 1 + a)) * t ≤ 438 * d ^ 2 := by
      refine (Nat.mul_le_mul base tL).trans ?_
      have e : (10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3) ≤ 438 * d := by
        nlinarith
      calc d * (10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3)
          = d * ((10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3)) := by ring
        _ ≤ d * (438 * d) := Nat.mul_le_mul_left d e
        _ = 438 * d ^ 2 := by ring
    calc (a + s * (Nat.log 2 n + 1 + a) + z) * t
        = (a + s * (Nat.log 2 n + 1 + a)) * t + z * t := by ring
      _ ≤ 438 * d ^ 2 + 4 * d ^ 2 := Nat.add_le_add main tz
      _ = 442 * d ^ 2 := by ring
  let V := {x : (M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M)) |
    Valid x.1 x.2.1 x.2.2}
  have step1 : Nat.card V ≤ Nat.card (M ≃ₗ[ZMod p] M) * (p ^ (15 * d ^ 2) * p ^ (442 * d ^ 2)) := by
    let P : (M ≃ₗ[ZMod p] M) →
        Set ((M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M))) :=
      fun α => {x | x ∈ V ∧ x.1 = α}
    refine cover_bound V P _ (fun x hx => ⟨x.1, hx, rfl⟩) fun α => ?_
    let Q : F α → Set ((M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) ×
        (Fin t → (M ≃ₗ[ZMod p] M))) := fun f => {x | x ∈ V ∧ x.1 = α ∧ x.2.1 = f.1}
    refine (cover_bound (P α) Q (p ^ (442 * d ^ 2)) ?_ ?_).trans (Nat.mul_le_mul_right _ (Fbound α))
    · rintro ⟨β, f, g⟩ ⟨v, rfl⟩
      exact ⟨⟨f, g, v⟩, v, rfl, rfl⟩
    · intro f
      refine le_trans ?_ (Gbound α f.1)
      have mem : ∀ x : Q f, x.1.2.2 ∈ Gs α f.1 := by
        rintro ⟨⟨β, f', g⟩, v, h1, h2⟩
        change β = α at h1
        change f' = f.1 at h2
        subst h1 h2
        exact v
      refine Nat.card_le_card_of_injective (fun x => ⟨x.1.2.2, mem x⟩) ?_
      intro x y h
      have h3 : x.1.2.2 = y.1.2.2 := congrArg Subtype.val h
      apply Subtype.ext
      exact Prod.ext (x.2.2.1.trans y.2.2.1.symm)
        (Prod.ext (x.2.2.2.trans y.2.2.2.symm) h3)
  refine step1.trans ?_
  have h := card_GL_le (p := p) (M := M)
  rw [hd] at h
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right pp.pos (by omega)

theorem primitive_count (m d : ℕ) (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k} ≤ p ^ (481 * d ^ 2 + 22 * d * m) := by
  classical
  have pp : p.Prime := Fact.out
  obtain ⟨L1, L2, L3⟩ := log_bounds d d1
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  let S0 := 2 * Nat.log 2 d + 2
  let T0 := 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 4
  let P : Fin S0 × Fin T0 → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun i =>
    {u | ∃ x : (M ≃ₗ[ZMod p] M) × (Fin i.1.val → (M ≃ₗ[ZMod p] M)) ×
        (Fin i.2.val → (M ≃ₗ[ZMod p] M)), Valid x.1 x.2.1 x.2.2 ∧
      ∀ j, u j ∈ Subgroup.closure (insert x.1 (Set.range x.2.1) ∪ Set.range x.2.2)}
  have size : ∀ i, Nat.card (P i) ≤ p ^ (458 * d ^ 2) * p ^ (22 * d * m) := by
    intro i
    let V := {x : (M ≃ₗ[ZMod p] M) × (Fin i.1.val → (M ≃ₗ[ZMod p] M)) ×
      (Fin i.2.val → (M ≃ₗ[ZMod p] M)) | Valid x.1 x.2.1 x.2.2}
    let Q : V → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun x =>
      {u | ∀ j, u j ∈ (Subgroup.closure
        (insert x.1.1 (Set.range x.1.2.1) ∪ Set.range x.1.2.2) : Set (M ≃ₗ[ZMod p] M))}
    refine (cover_bound (P i) Q (p ^ (22 * d * m)) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (valid_count _ _ d hd d1))
    · rintro u ⟨x, v, h⟩
      exact ⟨⟨x, v⟩, h⟩
    · intro x
      refine (tuples_in m _).trans_le ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (valid_size x.2 d hd d1).2.2 m
  have h := cover_bound {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k} P _ (by
    rintro u ⟨⟨sol, irr⟩, prim⟩
    obtain ⟨s, t, α, f, g, eq, v⟩ := primitive_structure _ sol irr prim
    obtain ⟨sL, tL, -⟩ := valid_size v d hd d1
    refine ⟨(⟨s, by omega⟩, ⟨t, by omega⟩), (α, f, g), v, fun j => ?_⟩
    change u j ∈ Subgroup.closure (insert α (Set.range f) ∪ Set.range g)
    rw [← eq]
    exact Subgroup.subset_closure ⟨j, rfl⟩) size
  refine h.trans ?_
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hS : S0 ≤ p ^ S0 := (Nat.lt_two_pow_self).le.trans (prime_le_pow _)
  have hT : T0 ≤ p ^ T0 := (Nat.lt_two_pow_self).le.trans (prime_le_pow _)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hT)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right pp.pos ?_
  have q : S0 + T0 ≤ 23 * d ^ 2 := by
    have : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
    simp only [S0, T0]
    omega
  omega

/-! ### Permutation groups -/

theorem perm_count (m k : ℕ) (hk : 2 ≤ k) :
    Nat.card {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)} ≤
    k.factorial ^ Nat.log 2 k * (k ^ (Nat.log 2 k + 1)) ^ m := by
  classical
  let l := Nat.log 2 k
  let x0 : Fin k := ⟨0, by omega⟩
  let W := {w : Fin l → Equiv.Perm (Fin k) |
    Nat.card (Subgroup.closure (Set.range w)) = k ∧
    ∀ y, ∃ n ∈ Subgroup.closure (Set.range w), n x0 = y}
  let Nz : (Fin l → Equiv.Perm (Fin k)) → Set (Equiv.Perm (Fin k)) := fun w =>
    {τ | ∀ i, τ * w i * τ⁻¹ ∈ Subgroup.closure (Set.range w)}
  have Nzb : ∀ w ∈ W, Nat.card (Nz w) ≤ k ^ (l + 1) := by
    rintro w ⟨wc, wt⟩
    let enc : Nz w → Fin k × (Fin l → Subgroup.closure (Set.range w)) := fun τ =>
      (τ.1 x0, fun i => ⟨_, τ.2 i⟩)
    have inj : Function.Injective enc := by
      intro τ τ' h
      have h1 : τ.1 x0 = τ'.1 x0 := congrArg Prod.fst h
      have h2 : ∀ i, τ.1 * w i * τ.1⁻¹ = τ'.1 * w i * τ'.1⁻¹ := fun i =>
        congrArg (fun z : Fin k × (Fin l → Subgroup.closure (Set.range w)) => (z.2 i).1) h
      have conj : ∀ n ∈ Subgroup.closure (Set.range w),
          (MulAut.conj τ.1).toMonoidHom n = (MulAut.conj τ'.1).toMonoidHom n := by
        intro n hn
        refine MonoidHom.eqOn_closure (s := Set.range w) ?_ hn
        rintro _ ⟨i, rfl⟩
        exact h2 i
      apply Subtype.ext
      apply Equiv.ext
      intro y
      obtain ⟨n, hn, rfl⟩ := wt y
      have e : τ.1 * n * τ.1⁻¹ = τ'.1 * n * τ'.1⁻¹ := conj n hn
      have a1 : τ.1 (n x0) = (τ.1 * n * τ.1⁻¹) (τ.1 x0) := by
        simp [Equiv.Perm.mul_apply]
      have a2 : τ'.1 (n x0) = (τ'.1 * n * τ'.1⁻¹) (τ'.1 x0) := by
        simp [Equiv.Perm.mul_apply]
      rw [a1, a2, e, h1]
    refine (Nat.card_le_card_of_injective enc inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, wc, pow_succ']
  have cover : ∀ σ ∈ {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)},
      ∃ w : W, σ ∈ {σ : Fin m → Equiv.Perm (Fin k) | ∀ j, σ j ∈ Nz w.1} := by
    rintro σ ⟨sol, prim⟩
    let P := Subgroup.closure (Set.range σ)
    have trans : MulAction.IsPretransitive P (Fin k) := inferInstance
    have Pne : (⊤ : Subgroup P) ≠ ⊥ := by
      intro h
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P x0 (⟨1, by omega⟩ : Fin k)
      have : g = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g)
      rw [this, one_smul] at hg
      exact absurd (congrArg Fin.val hg) (by simp [x0])
    have ex : ∃ n, derivedSeries P n = ⊥ := sol.solvable
    have pos : Nat.find ex ≠ 0 := fun h => by
      have := Nat.find_spec ex
      rw [h, derivedSeries_zero] at this
      exact Pne this
    obtain ⟨r, hr⟩ : ∃ r, Nat.find ex = r + 1 := ⟨Nat.find ex - 1, by omega⟩
    let N := derivedSeries P r
    have Nne : N ≠ ⊥ := Nat.find_min ex (by omega)
    have Nab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      have h : ⁅a, b⁆ ∈ derivedSeries P (r + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      rw [← hr, Nat.find_spec ex, Subgroup.mem_bot] at h
      exact commutatorElement_eq_one_iff_mul_comm.mp h
    have Nnormal : N.Normal := derivedSeries_normal P r
    have faithful : ∀ g : P, (∀ y : Fin k, g • y = y) → g = 1 := by
      intro g h
      apply Subtype.ext
      exact Equiv.ext h
    have Ntrans : MulAction.IsPretransitive N (Fin k) := by
      have := prim
      apply (MulAction.IsPreprimitive.isQuasiPreprimitive
        (M := P) (α := Fin k)).isPretransitive_of_normal
      intro h
      apply Nne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      refine faithful g fun y => ?_
      have : y ∈ MulAction.fixedPoints N (Fin k) := h ▸ Set.mem_univ y
      exact this ⟨g, hg⟩
    have free : ∀ g ∈ N, g • x0 = x0 → g = 1 := by
      intro g hg h
      refine faithful g fun y => ?_
      obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x0 y
      have hn' : n.1 • x0 = y := hn
      rw [← hn', ← mul_smul, Nab g hg n.1 n.2, mul_smul, h]
    have Nc : Nat.card N = k := by
      have bij : Function.Bijective (fun n : N => n.1 • x0) := by
        constructor
        · intro a b h
          have : (b.1⁻¹ * a.1) • x0 = x0 := by
            have h' : a.1 • x0 = b.1 • x0 := h
            rw [mul_smul, h', inv_smul_smul]
          have := free _ (mul_mem (inv_mem b.2) a.2) this
          exact Subtype.ext (inv_mul_eq_one.mp this).symm
        · intro y
          exact MulAction.exists_smul_eq N x0 y
      rw [Nat.card_eq_of_bijective _ bij, Nat.card_fin]
    let N' := N.map P.subtype
    have N'c : Nat.card N' = k :=
      (Nat.card_congr (N.equivMapOfInjective P.subtype P.subtype_injective).toEquiv).symm.trans Nc
    obtain ⟨s, v, -, gen, -, tot⟩ := gen_chain N' ⊥ bot_le
    rw [bot_sup_eq] at gen
    rw [Subgroup.card_bot, mul_one, N'c] at tot
    have sl : s ≤ l := Nat.le_log_of_pow_le (by omega) tot
    let w : Fin l → Equiv.Perm (Fin k) := fun i => if h : i.val < s then v ⟨i.val, h⟩ else 1
    have wgen : Subgroup.closure (Set.range w) = N' := by
      rw [← gen]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        simp only [w]
        split
        · exact Subgroup.subset_closure ⟨_, rfl⟩
        · exact one_mem _
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        refine Subgroup.subset_closure ⟨⟨i.val, lt_of_lt_of_le i.isLt sl⟩, ?_⟩
        simp [w, i.isLt]
    have wW : w ∈ W := by
      refine ⟨by rw [wgen, N'c], fun y => ?_⟩
      obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x0 y
      refine ⟨n.1.1, ?_, hn⟩
      rw [wgen]
      exact ⟨n.1, n.2, rfl⟩
    refine ⟨⟨w, wW⟩, fun j i => ?_⟩
    change σ j * w i * (σ j)⁻¹ ∈ Subgroup.closure (Set.range w)
    have wi : w i ∈ N' := wgen ▸ Subgroup.subset_closure ⟨i, rfl⟩
    rw [wgen]
    obtain ⟨n, hn, e⟩ := wi
    let sj : P := ⟨σ j, Subgroup.subset_closure ⟨j, rfl⟩⟩
    refine ⟨sj * n * sj⁻¹, Nnormal.conj_mem n hn sj, ?_⟩
    rw [← e]
    rfl
  have h := cover_bound _ (fun w : W => {σ : Fin m → Equiv.Perm (Fin k) | ∀ j, σ j ∈ Nz w.1})
    ((k ^ (l + 1)) ^ m) cover (fun w => (tuples_in m _).trans_le
      (Nat.pow_le_pow_left (Nzb w.1 w.2) m))
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  refine (Finite.card_subtype_le _).trans_eq ?_
  rw [Nat.card_fun, Nat.card_fin, Nat.card_perm, Nat.card_fin]

theorem perm_count_pow (m k : ℕ) (hk : 2 ≤ k) :
    Nat.card {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)} ≤
    p ^ (3 * k ^ 2 + 5 * k * m) := by
  have pp : p.Prime := Fact.out
  refine (perm_count m k hk).trans ?_
  have l1 : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have l2 : Nat.log 2 k ^ 2 ≤ 2 * k :=
    (sq_le _).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have klt : k ≤ p ^ (Nat.log 2 k + 1) :=
    (Nat.lt_pow_succ_log_self (by omega) k).le.trans (prime_le_pow _)
  have fac : k.factorial ≤ p ^ ((Nat.log 2 k + 1) * k) := by
    refine (Nat.factorial_le_pow k).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left klt k
  rw [pow_add p]
  refine Nat.mul_le_mul ?_ ?_
  · refine (Nat.pow_le_pow_left fac _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    have q : (Nat.log 2 k + 1) * Nat.log 2 k ≤ 3 * k := by nlinarith
    calc (Nat.log 2 k + 1) * k * Nat.log 2 k = ((Nat.log 2 k + 1) * Nat.log 2 k) * k := by ring
      _ ≤ 3 * k * k := Nat.mul_le_mul_right _ q
      _ = 3 * k ^ 2 := by ring
  · rw [pow_mul p (5 * k)]
    refine Nat.pow_le_pow_left ?_ m
    refine (Nat.pow_le_pow_left klt _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    nlinarith

/-! ### The imprimitive case -/

set_option maxHeartbeats 1000000 in
theorem imprimitive_encode (m k d : ℕ) (hd : Module.finrank (ZMod p) M = d) (hk : 2 ≤ k)
    (u : Fin m → (M ≃ₗ[ZMod p] M)) (good : Good u)
    (imp : Imp (Subgroup.closure (Set.range u)) k)
    (minimal : ∀ k', 2 ≤ k' → k' < k → ¬ Imp (Subgroup.closure (Set.range u)) k') :
    ∃ d' : ℕ, k * d' = d ∧ 1 ≤ d' ∧
      ∃ (Θ : (Fin k → (Fin d' → ZMod p)) ≃ₗ[ZMod p] M) (σ : Fin m → Equiv.Perm (Fin k))
        (h : Fin m → Fin k → ((Fin d' → ZMod p) ≃ₗ[ZMod p] (Fin d' → ZMod p))),
        (Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
          MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)) ∧
        Good (fun i : Fin (m * k) => h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ∧
        ∀ j x, u j (Θ x) = Θ (fun i => h j ((σ j).symm i) (x ((σ j).symm i))) := by
  classical
  obtain ⟨sol, irr⟩ := good
  let G := Subgroup.closure (Set.range u)
  obtain ⟨V, Vne, Vint, Vperm⟩ := imp
  have Vind : iSupIndep V := Vint.submodule_iSupIndep
  have Vtop : iSup V = ⊤ := Vint.submodule_iSup_eq_top
  have Vinj : Function.Injective V := by
    intro i j h
    by_contra ne
    have := Vind.pairwiseDisjoint ne
    rw [Function.onFun, h, disjoint_self] at this
    exact Vne j this
  choose ρf hρ using fun g : G => Vperm g.1 g.2
  have uniq : ∀ (g : G) (i i' : Fin k), (V i).map g.1.toLinearMap = V i' → ρf g i = i' :=
    fun g i i' h => Vinj ((hρ g i).symm.trans h)
  let ρ : G →* Equiv.Perm (Fin k) :=
    { toFun := ρf
      map_one' := Equiv.ext fun i => uniq 1 i i (by
        change (V i).map LinearMap.id = V i
        exact Submodule.map_id _)
      map_mul' := fun g g' => Equiv.ext fun i => uniq (g * g') i _ (by
        change (V i).map (g.1.toLinearMap.comp g'.1.toLinearMap) = V (ρf g (ρf g' i))
        rw [Submodule.map_comp, hρ, hρ]) }
  have mapV : ∀ (g : G) (i : Fin k), (V i).map g.1.toLinearMap = V (ρ g i) := hρ
  have memV : ∀ (g : G) (i : Fin k), ∀ v ∈ V i, g.1 v ∈ V (ρ g i) := fun g i v hv =>
    mapV g i ▸ Submodule.mem_map_of_mem hv
  let i0 : Fin k := ⟨0, by omega⟩
  have transitive : ∀ i j : Fin k, ∃ g : G, ρ g i = j := by
    intro i j
    let O : Set (Fin k) := {j | ∃ g : G, ρ g i = j}
    by_contra out
    have outO : j ∉ O := out
    let Y := ⨆ o ∈ O, V o
    have inv : ∀ g ∈ G, ∀ y ∈ Y, g y ∈ Y := by
      intro g hg y hy
      have le : Y.map g.toLinearMap ≤ Y := by
        simp only [Y, Submodule.map_iSup]
        refine iSup₂_le fun o ho => ?_
        rw [mapV ⟨g, hg⟩ o]
        obtain ⟨g', hg'⟩ := ho
        exact le_iSup₂ (f := fun o (_ : o ∈ O) => V o) (ρ ⟨g, hg⟩ o)
          ⟨⟨g, hg⟩ * g', by rw [map_mul, Equiv.Perm.mul_apply, hg']⟩
      exact le (Submodule.mem_map_of_mem hy)
    have iO : i ∈ O := ⟨1, by rw [map_one]; rfl⟩
    have Yne : Y ≠ ⊥ := fun h => Vne i (le_bot_iff.mp
      (h ▸ le_iSup₂ (f := fun o (_ : o ∈ O) => V o) i iO))
    have Ytop : Y = ⊤ := (irr Y inv).resolve_left Yne
    have dis : Disjoint (V j) Y := Vind.disjoint_biSup outO
    rw [Ytop, disjoint_top] at dis
    exact Vne j dis
  -- dimensions
  let d' := Module.finrank (ZMod p) (V i0)
  have dims : ∀ i, Module.finrank (ZMod p) (V i) = d' := by
    intro i
    obtain ⟨g, hg⟩ := transitive i0 i
    rw [← hg, ← mapV g i0]
    exact LinearEquiv.finrank_map_eq g.1 (V i0)
  have d'1 : 1 ≤ d' := Submodule.one_le_finrank_iff.mpr (Vne i0)
  have kd : k * d' = d := by
    have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) Vint).finrank_eq
    rw [Module.finrank_directSum] at e
    simp only [dims, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
    rw [e, hd]
  -- transversal and coordinates
  have trv : ∀ i : Fin k, ∃ g : G, ρ g i0 = i ∧ (i = i0 → g = 1) := by
    intro i
    by_cases h : i = i0
    · exact ⟨1, by rw [map_one, h]; rfl, fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := transitive i0 i
      exact ⟨g, hg, fun h' => absurd h' h⟩
  choose τ τρ τ1 using trv
  let U := Fin d' → ZMod p
  obtain ⟨e⟩ : Nonempty (U ≃ₗ[ZMod p] V i0) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      change Module.finrank (ZMod p) (Fin d' → ZMod p) = d'
      rw [Module.finrank_fin_fun])
  let θ : Fin k → (U →ₗ[ZMod p] M) := fun i =>
    (τ i).1.toLinearMap ∘ₗ (V i0).subtype ∘ₗ e.toLinearMap
  have θmem : ∀ i x, θ i x ∈ V i := by
    intro i x
    have := memV (τ i) i0 _ (e x).2
    rwa [τρ] at this
  have θinj : ∀ i, Function.Injective (θ i) := fun i x y h =>
    e.injective (Subtype.ext ((τ i).1.injective h))
  let Θl : (Fin k → U) →ₗ[ZMod p] M := ∑ i, θ i ∘ₗ LinearMap.proj i
  have Θap : ∀ x, Θl x = ∑ i, θ i (x i) := by
    intro x
    simp [Θl, LinearMap.sum_apply]
  have Θinj : Function.Injective Θl := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Θap] at hx
    funext i
    have h1 : θ i (x i) ∈ ⨆ j ∈ {j | j ≠ i}, V j := by
      have : θ i (x i) = -∑ j ∈ Finset.univ.erase i, θ j (x j) := by
        rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ (fun j => θ j (x j))
          (Finset.mem_univ i)]
        exact hx
      rw [this]
      refine neg_mem (sum_mem fun j hj => ?_)
      exact le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ i}) => V j) j (Finset.ne_of_mem_erase hj)
        (θmem j _)
    have dis : Disjoint (V i) (⨆ j ∈ {j | j ≠ i}, V j) := Vind.disjoint_biSup (by simp)
    have z := Submodule.disjoint_def.mp dis _ (θmem i (x i)) h1
    exact θinj i (z.trans (map_zero _).symm)
  have dimdom : Module.finrank (ZMod p) (Fin k → U) = Module.finrank (ZMod p) M := by
    rw [Module.finrank_pi_fintype]
    simp only [U, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [kd, hd]
  let Θ : (Fin k → U) ≃ₗ[ZMod p] M := LinearEquiv.ofBijective Θl
    ⟨Θinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimdom).mp Θinj⟩
  -- the cocycle
  let sc : G → Fin k → G := fun g i => (τ (ρ g i))⁻¹ * g * τ i
  have fix : ∀ g i, ρ (sc g i) i0 = i0 := by
    intro g i
    simp only [sc, map_mul, map_inv, Equiv.Perm.mul_apply, τρ]
    rw [Equiv.Perm.inv_eq_iff_eq, τρ]
  let Stab : Subgroup G := (MulAction.stabilizer (Equiv.Perm (Fin k)) i0).comap ρ
  have scS : ∀ g i, sc g i ∈ Stab := fix
  have pres : ∀ g : Stab, (V i0).map g.1.1.toLinearMap = V i0 := by
    intro g
    rw [mapV g.1 i0]
    exact congrArg V g.2
  obtain ⟨ψ, hh, rel, cocycle, hh1, hψ, hmem⟩ : ∃ (ψ : Stab →* (U ≃ₗ[ZMod p] U))
      (hh : G → Fin k → (U ≃ₗ[ZMod p] U)),
      (∀ (g : G) (i : Fin k) (x : U), g.1 (θ i x) = θ (ρ g i) (hh g i x)) ∧
      (∀ g g' i, hh (g * g') i = hh g (ρ g' i) * hh g' i) ∧ (∀ i, hh 1 i = 1) ∧
      (∀ g : Stab, hh g.1 i0 = ψ g) ∧ (∀ g i, hh g i ∈ ψ.range) := by
    let res : Stab → (V i0 ≃ₗ[ZMod p] V i0) := fun g => g.1.1.ofSubmodules (V i0) (V i0) (pres g)
    let ψ : Stab →* (U ≃ₗ[ZMod p] U) :=
      { toFun := fun g => (e.trans (res g)).trans e.symm
        map_one' := by
          apply LinearEquiv.ext
          intro x
          change e.symm (res 1 (e x)) = x
          have : res 1 (e x) = e x := Subtype.ext rfl
          rw [this, e.symm_apply_apply]
        map_mul' := fun g g' => by
          apply LinearEquiv.ext
          intro x
          change e.symm (res (g * g') (e x)) = e.symm (res g (e (e.symm (res g' (e x)))))
          rw [e.apply_symm_apply]
          exact congrArg e.symm (Subtype.ext rfl) }
    have ψval : ∀ (g : Stab) (x : U), (e (ψ g x)).1 = g.1.1 (e x).1 := by
      intro g x
      change (e (e.symm (res g (e x)))).1 = _
      rw [e.apply_symm_apply]
      rfl
    let hh : G → Fin k → (U ≃ₗ[ZMod p] U) := fun g i => ψ ⟨sc g i, scS g i⟩
    have rel : ∀ (g : G) (i : Fin k) (x : U), g.1 (θ i x) = θ (ρ g i) (hh g i x) := by
      intro g i x
      change g.1 ((τ i).1 (e x).1) = (τ (ρ g i)).1 (e (ψ ⟨sc g i, scS g i⟩ x)).1
      rw [ψval]
      change g.1 ((τ i).1 (e x).1) =
        (τ (ρ g i)).1 ((τ (ρ g i)).1.symm (g.1 ((τ i).1 (e x).1)))
      rw [LinearEquiv.apply_symm_apply]
    have cocycle : ∀ g g' i, hh (g * g') i = hh g (ρ g' i) * hh g' i := by
      intro g g' i
      change ψ ⟨sc (g * g') i, _⟩ = ψ ⟨sc g (ρ g' i), _⟩ * ψ ⟨sc g' i, _⟩
      rw [← map_mul]
      apply congrArg
      apply Subtype.ext
      change sc (g * g') i = sc g (ρ g' i) * sc g' i
      simp only [sc, map_mul, Equiv.Perm.mul_apply]
      group
    have hh1 : ∀ i, hh 1 i = 1 := by
      intro i
      change ψ ⟨sc 1 i, _⟩ = 1
      rw [← map_one ψ]
      apply congrArg
      apply Subtype.ext
      change sc 1 i = 1
      simp only [sc, map_one, Equiv.Perm.one_apply, mul_one, inv_mul_cancel]
    refine ⟨ψ, hh, rel, cocycle, hh1, fun g => ?_, fun g i => ⟨⟨sc g i, scS g i⟩, rfl⟩⟩
    have g0 : ρ g.1 i0 = i0 := g.2
    have q : sc g.1 i0 = g.1 := by
      simp only [sc, g0, τ1 i0 rfl, inv_one, one_mul, mul_one]
    have q' : (⟨sc g.1 i0, scS g.1 i0⟩ : Stab) = g := Subtype.ext q
    exact congrArg (fun z : Stab => ψ z) q'
  let uG : Fin m → G := fun j => ⟨u j, Subgroup.subset_closure ⟨j, rfl⟩⟩
  let h : Fin m → Fin k → (U ≃ₗ[ZMod p] U) := fun j i => hh (uG j) i
  let fam : Fin (m * k) → (U ≃ₗ[ZMod p] U) := fun i =>
    h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let H0 := Subgroup.closure (Set.range fam)
  have allH : ∀ g : G, ∀ i, hh g i ∈ H0 := by
    have : ∀ x ∈ G, ∀ (hx : x ∈ G), ∀ i, hh ⟨x, hx⟩ i ∈ H0 := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        intro _ i
        exact Subgroup.subset_closure ⟨finProdFinEquiv (j, i), by
          simp only [fam, h, Equiv.symm_apply_apply]
          rfl⟩
      | one =>
        intro hx i
        change hh 1 i ∈ H0
        rw [hh1]
        exact one_mem _
      | mul x y hx hy ihx ihy =>
        intro _ i
        change hh (⟨x, hx⟩ * ⟨y, hy⟩) i ∈ H0
        rw [cocycle]
        exact mul_mem (ihx hx _) (ihy hy _)
      | inv x hx ih =>
        intro _ i
        change hh (⟨x, hx⟩ : G)⁻¹ i ∈ H0
        have c := cocycle ⟨x, hx⟩ (⟨x, hx⟩ : G)⁻¹ i
        rw [mul_inv_cancel, hh1] at c
        rw [eq_inv_of_mul_eq_one_right c.symm]
        exact inv_mem (ih hx _)
    exact fun g i => this g.1 g.2 g.2 i
  have range : H0 = ψ.range := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hmem _ _
    · rintro _ ⟨g, rfl⟩
      rw [← hψ g]
      exact allH g.1 i0
  have Hsol : Group.IsSolvable H0 := by
    rw [range]
    have : Group.IsSolvable G := sol
    exact solvable_of_surjective ψ.rangeRestrict_surjective
  have Hirr : Irr H0 := by
    intro W inv
    by_cases W0 : W = ⊥
    · exact Or.inl W0
    right
    let Y := ⨆ i, W.map (θ i)
    have Yinv : ∀ g ∈ G, ∀ y ∈ Y, g y ∈ Y := by
      intro g hg y hy
      have le : Y.map g.toLinearMap ≤ Y := by
        simp only [Y, Submodule.map_iSup]
        refine iSup_le fun i => ?_
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine Submodule.mem_iSup_of_mem (ρ ⟨g, hg⟩ i) ⟨hh ⟨g, hg⟩ i w,
          inv _ (allH _ i) w hw, (rel ⟨g, hg⟩ i w).symm⟩
      exact le (Submodule.mem_map_of_mem hy)
    have Yne : Y ≠ ⊥ := by
      intro h0
      apply W0
      rw [Submodule.eq_bot_iff]
      intro w hw
      have : θ i0 w ∈ Y := Submodule.mem_iSup_of_mem i0 ⟨w, hw, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact θinj i0 (this.trans (map_zero _).symm)
    have Ytop : Y = ⊤ := (irr Y Yinv).resolve_left Yne
    have le : Y ≤ (Submodule.pi Set.univ fun _ : Fin k => W).map Θ.toLinearMap := by
      refine iSup_le fun i => ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨Pi.single i w, fun j _ => ?_, ?_⟩
      · by_cases ji : j = i
        · subst ji; simpa using hw
        · simp [ji]
      · change Θl (Pi.single i w) = θ i w
        rw [Θap, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ ji
          rw [Pi.single_eq_of_ne ji, map_zero]
        · exact fun c => absurd (Finset.mem_univ i) c
    rw [eq_top_iff]
    intro w _
    have : Θ (Pi.single i0 w) ∈ (Submodule.pi Set.univ fun _ : Fin k => W).map Θ.toLinearMap :=
      le (Ytop ▸ Submodule.mem_top)
    obtain ⟨y, hy, ey⟩ := this
    have : y = Pi.single i0 w := Θ.injective ey
    have := hy i0 (Set.mem_univ _)
    rw [‹y = Pi.single i0 w›, Pi.single_eq_same] at this
    exact this
  -- the permutation group
  let σ : Fin m → Equiv.Perm (Fin k) := fun j => ρ (uG j)
  have Pimg : Subgroup.closure (Set.range σ) = ρ.range := by
    have top : Subgroup.closure (Set.range uG) = ⊤ := by
      apply Subgroup.map_injective G.subtype_injective
      rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← Set.range_comp]
      rfl
    rw [MonoidHom.range_eq_map, ← top, MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have Psol : Group.IsSolvable (Subgroup.closure (Set.range σ)) := by
    rw [Pimg]
    have : Group.IsSolvable G := sol
    exact solvable_of_surjective ρ.rangeRestrict_surjective
  have lift : ∀ q : Subgroup.closure (Set.range σ), ∃ g : G, ρ g = q.1 := by
    intro q
    have : q.1 ∈ ρ.range := Pimg ▸ q.2
    exact this
  have memP : ∀ g : G, ρ g ∈ Subgroup.closure (Set.range σ) := fun g => Pimg ▸ ⟨g, rfl⟩
  have Ptrans : MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) (Fin k) := by
    refine ⟨fun i j => ?_⟩
    obtain ⟨g, hg⟩ := transitive i j
    exact ⟨⟨ρ g, memP g⟩, hg⟩
  have Pprim : MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k) := by
    refine { Ptrans with isTrivialBlock_of_isBlock := ?_ }
    intro B hB
    by_contra triv
    rw [MulAction.IsTrivialBlock, not_or] at triv
    obtain ⟨nsub, nuniv⟩ := triv
    rw [Set.not_subsingleton_iff] at nsub
    obtain ⟨b1, hb1, b2, hb2, b12⟩ := nsub
    have sys := hB.isBlockSystem (G := Subgroup.closure (Set.range σ)) ⟨b1, hb1⟩
    let BS := Set.range fun q : Subgroup.closure (Set.range σ) => q • B
    have part : Setoid.IsPartition BS := sys.1
    have BSfin : BS.Finite := Set.toFinite _
    let c := BSfin.toFinset
    have memc : ∀ C, C ∈ c ↔ C ∈ BS := fun C => BSfin.mem_toFinset
    have Bc : B ∈ c := (memc B).mpr ⟨1, one_smul _ B⟩
    have cne : ∀ C ∈ c, C.Nonempty := by
      intro C hC
      rw [memc] at hC
      exact Setoid.nonempty_of_mem_partition part hC
    have cov : ∀ i : Fin k, ∃ C ∈ c, i ∈ C := by
      intro i
      obtain ⟨C, ⟨hC, hi⟩, -⟩ := part.2 i
      exact ⟨C, (memc C).mpr hC, hi⟩
    have disj : ∀ C ∈ c, ∀ C' ∈ c, ∀ i, i ∈ C → i ∈ C' → C = C' := by
      intro C hC C' hC' i hi hi'
      obtain ⟨D, -, uni⟩ := part.2 i
      exact (uni C ⟨(memc C).mp hC, hi⟩).trans (uni C' ⟨(memc C').mp hC', hi'⟩).symm
    have two : 2 ≤ c.card := by
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem B).mp nuniv
      obtain ⟨C, hC, xC⟩ := cov x
      have : 1 < c.card := Finset.one_lt_card.mpr ⟨B, Bc, C, hC, fun h => hx (h ▸ xC)⟩
      omega
    have fewer : c.card < k := by
      choose pt hpt using fun C : c => cne C.1 C.2
      have ptinj : Function.Injective pt := by
        intro C C' h
        exact Subtype.ext (disj C.1 C.2 C'.1 C'.2 (pt C) (hpt C) (h ▸ hpt C'))
      have miss : ∃ x, x ∉ Set.range pt := by
        by_cases h : b1 = pt ⟨B, Bc⟩
        · refine ⟨b2, fun ⟨C, hC⟩ => ?_⟩
          have : C = ⟨B, Bc⟩ := Subtype.ext (disj C.1 C.2 B Bc b2 (hC ▸ hpt C) hb2)
          rw [this, ← h] at hC
          exact b12 hC
        · refine ⟨b1, fun ⟨C, hC⟩ => ?_⟩
          have : C = ⟨B, Bc⟩ := Subtype.ext (disj C.1 C.2 B Bc b1 (hC ▸ hpt C) hb1)
          rw [this] at hC
          exact h hC.symm
      obtain ⟨x, hx⟩ := miss
      have := Fintype.card_lt_of_injective_of_notMem pt ptinj hx
      simpa using this
    apply minimal c.card two fewer
    let en : Fin c.card ≃ c := c.equivFin.symm
    let part' : Fin c.card → Finset (Fin k) := fun a => Finset.univ.filter (fun i => i ∈ (en a).1)
    have mempart : ∀ a i, i ∈ part' a ↔ i ∈ (en a).1 := by
      intro a i
      simp [part']
    let Wc : Fin c.card → Submodule (ZMod p) M := fun a => (part' a).sup V
    have leW : ∀ a i, i ∈ (en a).1 → V i ≤ Wc a := fun a i hi =>
      Finset.le_sup ((mempart a i).mpr hi)
    have sind : Finset.SupIndep Finset.univ V := iSupIndep_iff_supIndep_univ.mp Vind
    refine ⟨Wc, fun a h => ?_, ?_, fun g hg => ?_⟩
    · obtain ⟨i, hi⟩ := cne _ (en a).2
      exact Vne i (le_bot_iff.mp (h ▸ leW a i hi))
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · intro a
        have dis : Disjoint (Wc a) ((part' a)ᶜ.sup V) :=
          sind.disjoint_sup_sup (Finset.subset_univ _) (Finset.subset_univ _) disjoint_compl_right
        refine dis.mono_right (iSup₂_le fun b ba => Finset.sup_le fun i hi => ?_)
        refine Finset.le_sup (Finset.mem_compl.mpr fun hia => ba ?_)
        exact en.injective (Subtype.ext (disj _ (en b).2 _ (en a).2 i
          ((mempart b i).mp hi) ((mempart a i).mp hia)))
      · rw [eq_top_iff, ← Vtop]
        refine iSup_le fun i => ?_
        obtain ⟨C, hC, iC⟩ := cov i
        refine le_iSup_of_le (en.symm ⟨C, hC⟩) (leW _ i ?_)
        rw [Equiv.apply_symm_apply]
        exact iC
    · let q : Subgroup.closure (Set.range σ) := ⟨ρ ⟨g, hg⟩, memP _⟩
      have qc : ∀ C ∈ c, q • C ∈ c := by
        intro C hC
        rw [memc] at hC ⊢
        obtain ⟨r, rfl⟩ := hC
        exact ⟨q * r, mul_smul q r B⟩
      let π : Fin c.card → Fin c.card := fun a => en.symm ⟨q • (en a).1, qc _ (en a).2⟩
      have πinj : Function.Injective π := by
        intro a b h
        have h' : q • (en a).1 = q • (en b).1 := congrArg Subtype.val (en.symm.injective h)
        exact en.injective (Subtype.ext (MulAction.injective q h'))
      refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp πinj), fun a => ?_⟩
      change (Wc a).map g.toLinearMap = Wc (π a)
      have img : part' (π a) = (part' a).image (ρ ⟨g, hg⟩) := by
        ext i
        rw [mempart, Finset.mem_image]
        have e1 : (en (π a)).1 = q • (en a).1 := by simp only [π, Equiv.apply_symm_apply]
        rw [e1, Set.mem_smul_set]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, (mempart a y).mpr hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, (mempart a y).mp hy, rfl⟩
      simp only [Wc]
      rw [img, Finset.sup_image, Finset.sup_eq_iSup, Finset.sup_eq_iSup]
      simp only [Submodule.map_iSup, Function.comp]
      exact iSup_congr fun i => iSup_congr fun _ => mapV ⟨g, hg⟩ i
  refine ⟨d', kd, d'1, Θ, σ, h, ⟨Psol, Pprim⟩, ⟨Hsol, Hirr⟩, fun j x => ?_⟩
  change u j (Θl x) = Θl (fun i => h j ((σ j).symm i) (x ((σ j).symm i)))
  rw [Θap, Θap, map_sum]
  refine Fintype.sum_equiv (σ j) _ _ fun i => ?_
  rw [Equiv.symm_apply_apply]
  exact rel (uG j) i (x i)

/-! ### The bound -/

set_option maxHeartbeats 2000000 in
theorem main_bound (p : ℕ) [Fact p.Prime] (d : ℕ) (d1 : 1 ≤ d) (m : ℕ) :
    Nat.card {u : Fin m → ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) | Good u} ≤
      p ^ ((100 * d - 10) * m + 1000 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  induction d using Nat.strong_induction_on generalizing m with
  | h d ih =>
    let M := Fin d → ZMod p
    have hd : Module.finrank (ZMod p) M = d := Module.finrank_fin_fun _
    let E := (100 * d - 10) * m + 255 * d ^ 2
    let All := {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u}
    let Pr := {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k}
    let Im : Fin (d + 1) → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun k =>
      {u | Good u ∧ 2 ≤ k.val ∧ Imp (Subgroup.closure (Set.range u)) k.val ∧
        ∀ k', 2 ≤ k' → k' < k.val → ¬ Imp (Subgroup.closure (Set.range u)) k'}
    have Imb : ∀ k, Nat.card (Im k) ≤ p ^ ((100 * d - 10) * m + 254 * d ^ 2) := by
      intro k
      by_cases ne : (Im k).Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.mp ne]
        simp
      obtain ⟨u₀, g₀, k2, i₀, min₀⟩ := ne
      obtain ⟨d', kd, d'1, -⟩ := imprimitive_encode m k.val d hd k2 u₀ g₀ i₀ min₀
      have d'lt : d' < d := by
        have : 2 * d' ≤ d := kd ▸ Nat.mul_le_mul_right d' k2
        omega
      let U := Fin d' → ZMod p
      let Θs := (Fin k.val → U) ≃ₗ[ZMod p] M
      let Ss := {σ : Fin m → Equiv.Perm (Fin k.val) |
        Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
        MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k.val)}
      let Hs := {v : Fin (m * k.val) → (U ≃ₗ[ZMod p] U) | Good v}
      have : Finite Θs := Finite.of_injective (fun f => (f : (Fin k.val → U) → M))
        DFunLike.coe_injective
      have enc : ∀ u : Im k, ∃ z : Θs × Ss × Hs, ∀ j x,
          u.1 j (z.1 x) = z.1 (fun i =>
            z.2.2.1 (finProdFinEquiv (j, (z.2.1.1 j).symm i)) (x ((z.2.1.1 j).symm i))) := by
        rintro ⟨u, g, k2', i, min⟩
        obtain ⟨e', ke, -, Θ, σ, h, hσ, hg, rel⟩ :=
          imprimitive_encode m k.val d hd k2' u g i min
        have : e' = d' := Nat.eq_of_mul_eq_mul_left (by omega) (ke.trans kd.symm)
        subst this
        refine ⟨(Θ, ⟨σ, hσ⟩, ⟨_, hg⟩), fun j x => ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact rel j x
      choose z hz using enc
      have zinj : Function.Injective z := by
        intro u v h
        apply Subtype.ext
        funext j
        apply LinearEquiv.ext
        intro y
        obtain ⟨x, rfl⟩ := (z u).1.surjective y
        rw [hz u j x]
        rw [h, hz v j x]
      refine (Nat.card_le_card_of_injective z zinj).trans ?_
      rw [Nat.card_prod, Nat.card_prod]
      have Θb : Nat.card Θs ≤ p ^ d ^ 2 := by
        have : Finite ((Fin k.val → U) →ₗ[ZMod p] M) :=
          Finite.of_injective (fun f => (f : (Fin k.val → U) → M)) DFunLike.coe_injective
        refine (Nat.card_le_card_of_injective (fun f : Θs => f.toLinearMap)
          (fun _ _ h => LinearEquiv.toLinearMap_injective h)).trans_eq ?_
        rw [card_submodule (p := p), Module.finrank_linearMap, Module.finrank_pi_fintype, hd]
        simp only [U, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        rw [kd, pow_two]
      have Sb : Nat.card Ss ≤ p ^ (3 * k.val ^ 2 + 5 * k.val * m) := perm_count_pow m k.val k2
      have Hb : Nat.card Hs ≤ p ^ ((100 * d' - 10) * (m * k.val) + 1000 * d' ^ 2) :=
        ih d' d'lt d'1 (m * k.val)
      refine (Nat.mul_le_mul Θb (Nat.mul_le_mul Sb Hb)).trans ?_
      rw [← pow_add, ← pow_add]
      refine Nat.pow_le_pow_right pp.pos ?_
      have kle : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
      have q1 : k.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left kle 2
      have q2 : 4 * d' ^ 2 ≤ d ^ 2 := by
        have : 2 * d' ≤ d := kd ▸ Nat.mul_le_mul_right d' k2
        have := Nat.pow_le_pow_left this 2
        rwa [mul_pow] at this
      have q3 : 5 * k.val * m + (100 * d' - 10) * (m * k.val) ≤ (100 * d - 10) * m := by
        have c : 5 * k.val + (100 * d' - 10) * k.val ≤ 100 * d - 10 := by
          have e1 : (100 * d' - 10) * k.val = 100 * d - 10 * k.val := by
            rw [Nat.sub_mul, mul_assoc, mul_comm d', kd]
          have e2 : 10 * k.val ≤ 100 * d := by omega
          rw [e1]
          omega
        calc 5 * k.val * m + (100 * d' - 10) * (m * k.val)
            = (5 * k.val + (100 * d' - 10) * k.val) * m := by ring
          _ ≤ (100 * d - 10) * m := Nat.mul_le_mul_right m c
      omega
    have nonprim : Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | ∃ k, u ∈ Im k} ≤ p ^ E := by
      refine (cover_bound _ Im _ (fun u hu => hu) Imb).trans ?_
      rw [Nat.card_fin]
      have h : d + 1 ≤ p ^ d := Nat.lt_two_pow_self.trans_le (prime_le_pow d)
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [← pow_add]
      refine Nat.pow_le_pow_right pp.pos ?_
      have : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
      simp only [E]
      omega
    have split : All ⊆ Pr ∪ {u | ∃ k, u ∈ Im k} := by
      intro u g
      by_cases h : ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k
      · exact Or.inl ⟨g, h⟩
      right
      push Not at h
      have ex : ∃ k, 2 ≤ k ∧ Imp (Subgroup.closure (Set.range u)) k := h
      have spec := Nat.find_spec ex
      have min : ∀ k', 2 ≤ k' → k' < Nat.find ex → ¬ Imp (Subgroup.closure (Set.range u)) k' :=
        fun k' k2 lt i => Nat.find_min ex lt ⟨k2, i⟩
      obtain ⟨d', kd, d'1, -⟩ := imprimitive_encode m _ d hd spec.1 u g spec.2 min
      have : Nat.find ex ≤ d := le_of_le_of_eq (Nat.le_mul_of_pos_right _ d'1) kd
      exact ⟨⟨Nat.find ex, by omega⟩, g, spec.1, spec.2, min⟩
    have Prb : Nat.card Pr ≤ p ^ (481 * d ^ 2 + 22 * d * m) := primitive_count m d hd d1
    have total : Nat.card All ≤ Nat.card Pr + Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | ∃ k, u ∈ Im k} := by
      refine (Nat.card_mono (Set.toFinite _) split).trans ?_
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_union_le _ _
    let F := (100 * d - 10) * m + 481 * d ^ 2
    have a1 : 481 * d ^ 2 + 22 * d * m ≤ F := by
      have : 22 * d * m ≤ (100 * d - 10) * m := Nat.mul_le_mul_right m (by omega)
      simp only [F]
      omega
    have a2 : E ≤ F := by simp only [E, F]; omega
    have sum : Nat.card All ≤ 2 * p ^ F := by
      have h1 := Prb.trans (Nat.pow_le_pow_right pp.pos a1)
      have h2 := nonprim.trans (Nat.pow_le_pow_right pp.pos a2)
      omega
    refine sum.trans ((Nat.mul_le_mul_right _ pp.two_le).trans ?_)
    rw [← pow_succ']
    refine Nat.pow_le_pow_right pp.pos ?_
    have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ d1
    simp only [F]
    omega

theorem exists_coords (p d : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] [Module (ZMod p) A]
    [Finite A] (c : Nat.card A = p ^ d) : Nonempty (A ≃ₗ[ZMod p] (Fin d → ZMod p)) := by
  have pp : p.Prime := Fact.out
  have h : Nat.card A = p ^ Module.finrank (ZMod p) A := card_submodule
  have hd : Module.finrank (ZMod p) A = d := Nat.pow_right_injective pp.two_le (h.symm.trans c)
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [hd, Module.finrank_fin_fun])

theorem comm_bound (p d m : ℕ) [Fact p.Prime] (d1 : 1 ≤ d) (V : Type) [CommGroup V] [Finite V]
    (cardV : Nat.card V = p ^ d) (expV : ∀ x : V, x ^ p = 1) :
    Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (100 * d * m + 1000 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  let : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) fun x => by
    exact expV x.toMul
  have : Finite (Additive V) := inferInstanceAs (Finite V)
  obtain ⟨e⟩ : Nonempty ((Additive V) ≃ₗ[ZMod p] (Fin d → ZMod p)) := exists_coords p d (Additive V) cardV
  let lin : MulAut V → ((Additive V) ≃ₗ[ZMod p] (Additive V)) := fun a =>
    { (MulEquiv.toAdditive a) with
      map_smul' := fun c x => ZMod.map_smul (MulEquiv.toAdditive a).toAddMonoidHom c x }
  let φ : MulAut V →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :=
    { toFun := fun a => (e.symm.trans (lin a)).trans e
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      map_mul' := fun a b => by
        apply LinearEquiv.ext
        intro x
        change e (lin (a * b) (e.symm x)) = e (lin a (e.symm (e (lin b (e.symm x)))))
        rw [e.symm_apply_apply]
        rfl }
  have φinj : Function.Injective φ := by
    intro a b h
    apply MulEquiv.ext
    intro x
    have := DFunLike.congr_fun h (e (Additive.ofMul x))
    change e (lin a (e.symm (e (Additive.ofMul x)))) =
      e (lin b (e.symm (e (Additive.ofMul x)))) at this
    rw [e.symm_apply_apply] at this
    exact congrArg Additive.toMul (e.injective this)
  obtain ⟨f, hf⟩ : ∃ f : V → (Fin d → ZMod p), ∀ x, f x = e (Additive.ofMul x) :=
    ⟨fun x => e (Additive.ofMul x), fun _ => rfl⟩
  have fmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    rw [hf, hf, hf]
    exact e.map_add _ _
  have f1 : f 1 = 0 := by
    rw [hf]
    exact e.map_zero
  have finv : ∀ x, f x⁻¹ = -f x := by
    intro x
    rw [hf, hf]
    exact e.map_neg _
  have fsymm : ∀ x, e.symm (f x) = Additive.ofMul x := fun x => by
    rw [hf]
    exact e.symm_apply_apply _
  have back : ∀ w, f (Additive.toMul (e.symm w)) = w := fun w => by
    rw [hf]
    exact e.apply_symm_apply w
  have fsurj : ∀ w, ∃ x, f x = w := fun w => ⟨_, back w⟩
  have flin : ∀ (a : MulAut V) (x : V), φ a (f x) = f (a x) := fun a x => by
    change e (lin a (e.symm (f x))) = f (a x)
    rw [fsymm, hf]
    rfl
  have good : ∀ u : Fin m → MulAut V,
      Group.IsSolvable (Subgroup.closure (Set.range u)) →
      (∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) →
      Good (fun i => φ (u i)) := by
    intro u sol irr
    have img : Subgroup.closure (Set.range fun i => φ (u i)) =
        (Subgroup.closure (Set.range u)).map φ := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl
    constructor
    · rw [img]
      have := sol
      exact solvable_of_surjective (φ.subgroupMap_surjective _)
    · intro W' inv
      let W : Subgroup V :=
        { carrier := {x | f x ∈ W'}
          one_mem' := by
            change f 1 ∈ W'
            rw [f1]
            exact zero_mem _
          mul_mem' := fun {x y} hx hy => by
            change f (x * y) ∈ W'
            rw [fmul]
            exact add_mem hx hy
          inv_mem' := fun {x} hx => by
            change f x⁻¹ ∈ W'
            rw [finv]
            exact neg_mem hx }
      have stable : ∀ i, W.map (u i).toMonoidHom = W := by
        intro i
        have le : W.map (u i).toMonoidHom ≤ W := by
          rintro _ ⟨x, hx, rfl⟩
          have h := inv (φ (u i)) (Subgroup.subset_closure ⟨i, rfl⟩) _ hx
          change f (u i x) ∈ W'
          rw [flin] at h
          exact h
        exact Subgroup.eq_of_le_of_card_ge le
          (Nat.card_congr (W.equivMapOfInjective _ (u i).injective).toEquiv).le
      rcases irr W stable with h | h
      · left
        rw [Submodule.eq_bot_iff]
        intro w hw
        obtain ⟨x, rfl⟩ := fsurj w
        have m1 : x ∈ W := hw
        rw [h, Subgroup.mem_bot] at m1
        rw [m1, f1]
      · right
        rw [eq_top_iff]
        intro w _
        obtain ⟨x, rfl⟩ := fsurj w
        have m1 : x ∈ W := h ▸ Subgroup.mem_top x
        exact m1
  have main := main_bound p d d1 m
  refine le_trans (Nat.card_le_card_of_injective
    (fun u => (⟨fun i => φ (u.1 i), good u.1 u.2.1 u.2.2⟩ :
      {v : Fin m → ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) | Good v})) ?_)
    (main.trans (Nat.pow_le_pow_right pp.pos ?_))
  · intro u v h
    apply Subtype.ext
    funext i
    exact φinj (congrFun (congrArg Subtype.val h) i)
  · have : (100 * d - 10) * m ≤ 100 * d * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
    omega

theorem final_bound : ∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2) := by
  refine ⟨100, 1000, fun p d m pp d1 _ V cardV commV expV => ?_⟩
  have : Fact p.Prime := ⟨pp⟩
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := commV.is_comm.comm }
  exact comm_bound p d m d1 V cardV expV

end WolfPyber

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  WolfPyber.final_bound
