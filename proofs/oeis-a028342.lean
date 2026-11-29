import OMAStatements.S_oeis_a028342

/-!
# Proof of OEIS A028342 (Bala's Congruence Conjecture / Kallat 2026)

We prove all three congruences for `a n = n! * [x^n] exp(Sum_{m>=1} d(m) x^m / m)`:
1. Exponential formula: `a n = (S_nat divCount n : ℚ)`.
2. Product congruence: `S_nat f (n + k) ≡ S_nat f n * S_nat f k [MOD k]` for all `n, k` (`1 ≤ k`).
3. Iterated wreath-product collapse: `S_nat divCount (p^r) ≡ (T p)^[r] divCount 1 [MOD p^r]`.
4. Exact evaluation of `(T p)^[r] divCount 1 mod p^r` for all primes `p` and `r ≥ 1`.
5. Prime-power factorization (CRT) combines all moduli `p^r ∥ k` into all three parts.
-/

namespace OeisA028342Proof

open scoped BigOperators
open Equiv Equiv.Perm Finset

/-! ### Part 1: Cycle-weighted permutations -/

private noncomputable def permWeight (f : ℕ → ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) : ℕ :=
  f 1 ^ (Fintype.card α - σ.support.card) * (σ.cycleType.map f).prod

private noncomputable def S_type (f : ℕ → ℕ) (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  ∑ σ : Perm α, permWeight f σ

private noncomputable def S_nat (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  S_type f (Fin n)

private def divCount (m : ℕ) : ℕ := m.divisors.card

private lemma exists_disjoint_cycle_list {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    ∃ l : List (Perm α), l.prod = σ ∧ (∀ c ∈ l, c.IsCycle) ∧ l.Pairwise Perm.Disjoint := by
  classical
  have hgen : ∀ (s : Finset (Perm α)) (hcomm : (s : Set (Perm α)).Pairwise Commute),
      (∀ c ∈ s, c.IsCycle) →
      (s : Set (Perm α)).Pairwise Perm.Disjoint →
      ∃ l : List (Perm α), l.prod = s.noncommProd id hcomm ∧
        (∀ c ∈ l, c ∈ s) ∧ (∀ c ∈ l, c.IsCycle) ∧ l.Pairwise Perm.Disjoint := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _
      exact ⟨[], by rw [List.prod_nil, Finset.noncommProd_empty], by simp, by simp, List.Pairwise.nil⟩
    | insert a s ha ih =>
      intro hcomm hcyc hdisj
      have hcomm_s : (s : Set (Perm α)).Pairwise Commute :=
        hcomm.mono (by simp [Finset.coe_insert])
      have hcyc_s : ∀ c ∈ s, c.IsCycle := fun c hc => hcyc c (Finset.mem_insert_of_mem hc)
      have hdisj_s : (s : Set (Perm α)).Pairwise Perm.Disjoint :=
        hdisj.mono (by simp [Finset.coe_insert])
      obtain ⟨l, hprod, hsub, hcl, hdl⟩ := ih hcomm_s hcyc_s hdisj_s
      refine ⟨a :: l, ?_, ?_, ?_, ?_⟩
      · rw [List.prod_cons, hprod, Finset.noncommProd_insert_of_notMem s a id hcomm ha, id_eq]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Finset.mem_insert_self c s
        · exact Finset.mem_insert_of_mem (hsub c hc')
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcyc c (Finset.mem_insert_self c s)
        · exact hcl c hc'
      · refine List.pairwise_cons.mpr ⟨?_, hdl⟩
        intro c hc
        have hcs : c ∈ s := hsub c hc
        have hne : a ≠ c := fun h => ha (h ▸ hcs)
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hcs) hne
  have hcomm : (σ.cycleFactorsFinset : Set (Perm α)).Pairwise Commute :=
    fun a ha b hb hab => (σ.cycleFactorsFinset_pairwise_disjoint ha hb hab).commute
  have hcyc : ∀ c ∈ σ.cycleFactorsFinset, c.IsCycle :=
    fun c hc => (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨l, hprod, _, hcl, hdl⟩ :=
    hgen σ.cycleFactorsFinset hcomm hcyc σ.cycleFactorsFinset_pairwise_disjoint
  rw [σ.cycleFactorsFinset_noncommProd hcomm] at hprod
  exact ⟨l, hprod, hcl, hdl⟩

private lemma support_permCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).support = σ.support.map e.toEmbedding := by
  ext b
  simp only [mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    intro h
    apply hb
    rw [Equiv.permCongr_apply, h, e.apply_symm_apply]
  · rintro ⟨a, ha, rfl⟩
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    intro h
    exact ha (e.injective h)

private lemma card_support_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).support.card = σ.support.card := by
  rw [support_permCongr, Finset.card_map]

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := e.permCongr
  map_mul' := e.permCongr_mul

private lemma isCycle_permCongr {α β : Type*} (e : α ≃ β) {σ : Perm α} (hσ : σ.IsCycle) :
    (e.permCongr σ).IsCycle := by
  rcases hσ with ⟨x, hx, hsame⟩
  refine ⟨e x, ?_, ?_⟩
  · intro h
    rw [Equiv.permCongr_apply, e.symm_apply_apply] at h
    exact hx (e.injective h)
  · intro y hy
    have hpre : σ (e.symm y) ≠ e.symm y := by
      intro h
      apply hy
      rw [Equiv.permCongr_apply, h, e.apply_symm_apply]
    rcases hsame hpre with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpow : ∀ z : ℤ, ((e.permCongr σ) ^ z) (e x) = e ((σ ^ z) x) := by
      intro z
      have hz : (e.permCongr σ) ^ z = e.permCongr (σ ^ z) :=
        (map_zpow (permCongrMulEquiv e) σ z).symm
      rw [hz, Equiv.permCongr_apply, e.symm_apply_apply]
    rw [hpow, hk, e.apply_symm_apply]

private lemma disjoint_permCongr {α β : Type*} (e : α ≃ β) {σ τ : Perm α} (h : σ.Disjoint τ) :
    (e.permCongr σ).Disjoint (e.permCongr τ) := by
  intro b
  rcases h (e.symm b) with h1 | h2
  · left; rw [Equiv.permCongr_apply, h1, e.apply_symm_apply]
  · right; rw [Equiv.permCongr_apply, h2, e.apply_symm_apply]

private lemma cycleType_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  obtain ⟨l, hprod, hcyc, hdisj⟩ := exists_disjoint_cycle_list σ
  have h1 := Perm.cycleType_eq l hprod hcyc hdisj
  have hprod' : (l.map (permCongrMulEquiv e)).prod = e.permCongr σ := by
    rw [← map_list_prod (permCongrMulEquiv e) l, hprod]; rfl
  have hcyc' : ∀ c ∈ l.map (permCongrMulEquiv e), c.IsCycle := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    exact isCycle_permCongr e (hcyc a ha)
  have hdisj' : (l.map (permCongrMulEquiv e)).Pairwise Perm.Disjoint := by
    rw [List.pairwise_map]
    exact hdisj.imp (fun h => disjoint_permCongr e h)
  have h2 := Perm.cycleType_eq (l.map (permCongrMulEquiv e)) hprod' hcyc' hdisj'
  rw [h2, h1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact card_support_permCongr e a

private lemma permWeight_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : ℕ → ℕ) (e : α ≃ β) (σ : Perm α) :
    permWeight f (e.permCongr σ) = permWeight f σ := by
  unfold permWeight
  rw [Fintype.card_congr e, card_support_permCongr, cycleType_permCongr]

private lemma permWeight_conj {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℕ → ℕ) (τ σ : Perm α) :
    permWeight f (τ * σ * τ⁻¹) = permWeight f σ := by
  have h : τ * σ * τ⁻¹ = τ.permCongr σ := by
    ext x; simp
  rw [h]
  exact permWeight_permCongr f τ σ

private lemma S_type_congr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : ℕ → ℕ) (e : α ≃ β) : S_type f α = S_type f β := by
  unfold S_type
  refine Fintype.sum_equiv e.permCongr _ _ ?_
  intro σ
  exact (permWeight_permCongr f e σ).symm

private lemma permWeight_one {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → ℕ) :
    permWeight f (1 : Perm α) = f 1 ^ Fintype.card α := by
  simp [permWeight]

private lemma permWeight_isCycle_full {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℕ → ℕ) {σ : Perm α} (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    permWeight f σ = f (Fintype.card α) := by
  unfold permWeight
  rw [hσ.cycleType, hfull, Finset.card_univ, Nat.sub_self, pow_zero, one_mul,
    Multiset.map_singleton, Multiset.prod_singleton]

private lemma dvd_permWeight_of_ne_one {α : Type*} [Fintype α] [DecidableEq α]
    {f : ℕ → ℕ} {d : ℕ} (hd : ∀ L, 2 ≤ L → d ∣ f L) {σ : Perm α} (hσ : σ ≠ 1) :
    d ∣ permWeight f σ := by
  have hne : σ.cycleType ≠ 0 := by
    rwa [ne_eq, Perm.cycleType_eq_zero]
  obtain ⟨L, hL⟩ := Multiset.exists_mem_of_ne_zero hne
  have h2 : 2 ≤ L := Perm.two_le_of_mem_cycleType hL
  have hdL : d ∣ f L := hd L h2
  have hmem : f L ∈ σ.cycleType.map f := Multiset.mem_map_of_mem f hL
  exact dvd_mul_of_dvd_right (dvd_trans hdL (Multiset.dvd_prod hmem)) _

private lemma support_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ₁ : Perm α) (σ₂ : Perm β) :
    (Perm.sumCongr σ₁ σ₂).support =
      σ₁.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      σ₂.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext x
  cases x with
  | inl a => simp [mem_support]
  | inr b => simp [mem_support]

private lemma card_support_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ₁ : Perm α) (σ₂ : Perm β) :
    (Perm.sumCongr σ₁ σ₂).support.card = σ₁.support.card + σ₂.support.card := by
  rw [support_sumCongr, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
  rcases hx1 with ⟨a, _, rfl⟩
  rcases hx2 with ⟨b, _, hb⟩
  cases hb

private lemma isCycle_sumCongr_inl {α β : Type*} {σ : Perm α} (hσ : σ.IsCycle) :
    (Perm.sumCongr σ (1 : Perm β)).IsCycle := by
  rcases hσ with ⟨x, hx, hsame⟩
  refine ⟨Sum.inl x, by simpa using hx, ?_⟩
  intro y hy
  cases y with
  | inl a =>
    have ha : σ a ≠ a := by simpa using hy
    rcases hsame ha with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpow : ∀ z : ℤ, (Perm.sumCongr σ (1 : Perm β) ^ z) (Sum.inl x) = Sum.inl ((σ ^ z) x) := by
      intro z
      have hz : Perm.sumCongr σ (1 : Perm β) ^ z = Perm.sumCongr (σ ^ z) 1 := by
        simpa using (map_zpow (Perm.sumCongrHom α β) (σ, (1 : Perm β)) z).symm
      rw [hz, Perm.sumCongr_apply, Sum.map_inl]
    rw [hpow, hk]
  | inr b =>
    simp at hy

private lemma cycleType_sumCongr_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : Perm α) :
    (Perm.sumCongr σ (1 : Perm β)).cycleType = σ.cycleType := by
  obtain ⟨l, hprod, hcyc, hdisj⟩ := exists_disjoint_cycle_list σ
  let inj : Perm α →* Perm (α ⊕ β) :=
    (Perm.sumCongrHom α β).comp (MonoidHom.inl (Perm α) (Perm β))
  have hinj_apply : ∀ c : Perm α, inj c = Perm.sumCongr c 1 := fun _ => rfl
  have hprod' : (l.map inj).prod = Perm.sumCongr σ 1 := by
    rw [← map_list_prod inj l, hprod]; rfl
  have hcyc' : ∀ c ∈ l.map inj, c.IsCycle := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    exact isCycle_sumCongr_inl (hcyc a ha)
  have hdisj' : (l.map inj).Pairwise Perm.Disjoint := by
    rw [List.pairwise_map]
    refine hdisj.imp fun {a b} hab x => ?_
    cases x with
    | inl u =>
      rcases hab u with h1 | h2
      · left; simp [hinj_apply, h1]
      · right; simp [hinj_apply, h2]
    | inr v => left; simp [hinj_apply]
  rw [Perm.cycleType_eq (l.map inj) hprod' hcyc' hdisj',
      Perm.cycleType_eq l hprod hcyc hdisj, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [hinj_apply, card_support_sumCongr]

private lemma cycleType_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ₁ : Perm α) (σ₂ : Perm β) :
    (Perm.sumCongr σ₁ σ₂).cycleType = σ₁.cycleType + σ₂.cycleType := by
  have hsplit : Perm.sumCongr σ₁ σ₂ = Perm.sumCongr σ₁ 1 * Perm.sumCongr 1 σ₂ := by
    ext x; cases x <;> simp
  have hdisj : (Perm.sumCongr σ₁ (1 : Perm β)).Disjoint (Perm.sumCongr (1 : Perm α) σ₂) := by
    intro x; cases x <;> simp
  rw [hsplit, hdisj.cycleType_mul, cycleType_sumCongr_inl]
  congr 1
  have hswap : Perm.sumCongr (1 : Perm α) σ₂ =
      (Equiv.sumComm β α).permCongr (Perm.sumCongr σ₂ (1 : Perm α)) := by
    ext x; cases x <;> simp
  rw [hswap, cycleType_permCongr, cycleType_sumCongr_inl]

private lemma permWeight_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : ℕ → ℕ) (σ₁ : Perm α) (σ₂ : Perm β) :
    permWeight f (Perm.sumCongr σ₁ σ₂) = permWeight f σ₁ * permWeight f σ₂ := by
  unfold permWeight
  rw [Fintype.card_sum, card_support_sumCongr, cycleType_sumCongr, Multiset.map_add,
      Multiset.prod_add]
  have h1 : σ₁.support.card ≤ Fintype.card α := Finset.card_le_univ _
  have h2 : σ₂.support.card ≤ Fintype.card β := Finset.card_le_univ _
  have hsub : Fintype.card α + Fintype.card β - (σ₁.support.card + σ₂.support.card) =
      (Fintype.card α - σ₁.support.card) + (Fintype.card β - σ₂.support.card) := by omega
  rw [hsub, pow_add]
  ring

/-! ### Part 2: Canonical `L`-cycle `rot` and exponential formula `a n = S_nat divCount n` -/

private def rot (L : ℕ) (hL : 1 ≤ L) : Perm (Fin L) where
  toFun i := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp only
    by_cases hi : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + L - 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hieq : i.val + 1 = L := by omega
      rw [hieq, Nat.mod_self, show 0 + L - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    by_cases hi : i.val = 0
    · rw [hi, show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          show L - 1 + 1 = L by omega, Nat.mod_self]
    · rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < L), show i.val - 1 + 1 = i.val by omega,
          Nat.mod_eq_of_lt i.isLt]

private lemma rot_pow_val (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (i : Fin L) :
    ((rot L hL ^ k) i).val = (i.val + k) % L := by
  induction k with
  | zero =>
    change i.val = (i.val + 0) % L
    rw [add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change (((rot L hL ^ k) i).val + 1) % L = (i.val + (k + 1)) % L
    rw [ih, Nat.mod_add_mod, add_assoc]

private lemma permWeight_rot (f : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L) :
    permWeight f (rot L hL) = f L := by
  by_cases h1 : L = 1
  · subst h1
    have hrot1 : rot 1 (le_rfl) = 1 := by
      ext i
      change (i.val + 1) % 1 = i.val
      have := i.isLt
      omega
    rw [hrot1, permWeight_one, Fintype.card_fin, pow_one]
  · have hL2 : 2 ≤ L := by omega
    have hfull : (rot L hL).support = Finset.univ := by
      ext i
      simp only [mem_support, Finset.mem_univ, iff_true]
      intro h
      have hv := congrArg Fin.val h
      change (i.val + 1) % L = i.val at hv
      by_cases hi : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · have hieq : i.val + 1 = L := by omega
        rw [hieq, Nat.mod_self] at hv; omega
    have hcyc : (rot L hL).IsCycle := by
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        change (0 + 1) % L = 0 at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
        omega
      · intro y _
        refine ⟨(y.val : ℤ), ?_⟩
        rw [zpow_natCast]
        ext
        rw [rot_pow_val]
        simp [Nat.mod_eq_of_lt y.isLt]
    simpa [Fintype.card_fin] using permWeight_isCycle_full f hcyc hfull

private lemma L_constantCoeff :
    PowerSeries.constantCoeff OMA.S_oeis_a028342.L = 0 := by
  simp [OMA.S_oeis_a028342.L]

private lemma a_zero : OMA.S_oeis_a028342.a 0 = 1 := by
  unfold OMA.S_oeis_a028342.a
  have hsub : PowerSeries.HasSubst OMA.S_oeis_a028342.L :=
    PowerSeries.HasSubst.of_constantCoeff_zero L_constantCoeff
  have hc0 : PowerSeries.coeff 0 (PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)) = 1
    rw [PowerSeries.constantCoeff_subst hsub]
    have hL0 : MvPowerSeries.constantCoeff OMA.S_oeis_a028342.L = 0 := L_constantCoeff
    simp only [PowerSeries.coeff_exp]
    rw [finsum_eq_single _ 0 (fun d hd => by simp [hL0, hd])]
    simp
  simp [hc0]

private lemma a_succ (n : ℕ) :
    OMA.S_oeis_a028342.a (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        ((n.descFactorial j * divCount (j + 1) : ℕ) : ℚ) *
          OMA.S_oeis_a028342.a (n - j) := by
  set E : PowerSeries ℚ := PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)
  have hsub : PowerSeries.HasSubst OMA.S_oeis_a028342.L :=
    PowerSeries.HasSubst.of_constantCoeff_zero L_constantCoeff
  have hderiv : PowerSeries.derivative ℚ E = E * PowerSeries.derivative ℚ OMA.S_oeis_a028342.L := by
    dsimp only [E]
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have hcoeff := congrArg (PowerSeries.coeff n) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have ha_lhs : OMA.S_oeis_a028342.a (n + 1) =
      (n.factorial : ℚ) * (PowerSeries.coeff (n + 1) E * ((n : ℚ) + 1)) := by
    unfold OMA.S_oeis_a028342.a
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [ha_lhs, hcoeff, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx1 : n.succ - 1 - j = n - j := by omega
  have hidx2 : n - (n - j) = j := Nat.sub_sub_self hjle
  rw [hidx1, hidx2]
  have hdL : PowerSeries.coeff j (PowerSeries.derivative ℚ OMA.S_oeis_a028342.L) =
      (divCount (j + 1) : ℚ) := by
    rw [PowerSeries.coeff_derivative]
    simp only [OMA.S_oeis_a028342.L, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, divCount]
    have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    push_cast at hne ⊢
    field_simp [hne]
  rw [hdL]
  unfold OMA.S_oeis_a028342.a
  have hfac_nat : n.factorial = n.descFactorial j * (n - j).factorial := by
    calc n.factorial = n.choose j * j.factorial * (n - j).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hjle).symm
      _ = j.factorial * n.choose j * (n - j).factorial := by ring
      _ = n.descFactorial j * (n - j).factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (n.factorial : ℚ) = (n.descFactorial j : ℚ) * ((n - j).factorial : ℚ) := by
    exact_mod_cast hfac_nat
  rw [hfac]
  push_cast
  ring

private lemma cycleLen_pos_and_le {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ Fintype.card α ∧ (σ ^ L) x = x ∧
      ∀ k, 0 < k → k < L → (σ ^ k) x ≠ x := by
  classical
  have hex : ∃ L : ℕ, 0 < L ∧ (σ ^ L) x = x := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    rw [pow_orderOf_eq_one, Perm.coe_one, id_eq]
  let L := Nat.find hex
  have hL_spec : 0 < L ∧ (σ ^ L) x = x := Nat.find_spec hex
  have hL_min : ∀ k, 0 < k → k < L → (σ ^ k) x ≠ x := by
    intro k hk1 hk2 heq
    exact Nat.find_min hex hk2 ⟨hk1, heq⟩
  have hinj : Function.Injective (fun k : Fin L => (σ ^ k.val) x) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hdiff : (σ ^ (b.val - a.val)) x = x := by
        apply (σ ^ a.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
      exact hL_min (b.val - a.val) (by omega) (by omega) hdiff
    · have hdiff : (σ ^ (a.val - b.val)) x = x := by
        apply (σ ^ b.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab.symm]
      exact hL_min (a.val - b.val) (by omega) (by omega) hdiff
  have hcard : L ≤ Fintype.card α := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact ⟨L, hL_spec.1, hcard, hL_spec.2, hL_min⟩

private noncomputable def orbitLen {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) : ℕ :=
  Classical.choose (cycleLen_pos_and_le σ x)

private lemma orbitLen_spec {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x : α) :
    1 ≤ orbitLen σ x ∧ orbitLen σ x ≤ Fintype.card α ∧ (σ ^ orbitLen σ x) x = x ∧
      ∀ k, 0 < k → k < orbitLen σ x → (σ ^ k) x ≠ x :=
  Classical.choose_spec (cycleLen_pos_and_le σ x)

private lemma orbit_inj {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x : α) :
    Function.Injective (fun k : Fin (orbitLen σ x) => (σ ^ k.val) x) := by
  have hs := orbitLen_spec σ x
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hlt_or : a.val < b.val ∨ b.val < a.val := by
    have : a.val ≠ b.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have hdiff : (σ ^ (b.val - a.val)) x = x := by
      apply (σ ^ a.val).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
    exact hs.2.2.2 (b.val - a.val) (by omega) (by omega) hdiff
  · have hdiff : (σ ^ (a.val - b.val)) x = x := by
      apply (σ ^ b.val).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab.symm]
    exact hs.2.2.2 (a.val - b.val) (by omega) (by omega) hdiff

private lemma S_nat_succ (f : ℕ → ℕ) (n : ℕ) :
    S_nat f (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        n.descFactorial j * f (j + 1) * S_nat f (n - j) := by
  classical
  have hcard_fin : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
  let getJ : Perm (Fin (n + 1)) → ℕ := fun σ => orbitLen σ 0 - 1
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin (n + 1)))), getJ σ ∈ Finset.range (n + 1) := by
    intro σ _
    have hs := orbitLen_spec σ 0
    rw [hcard_fin] at hs
    exact Finset.mem_range.mpr (by dsimp [getJ]; omega)
  unfold S_nat S_type
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let orbSet (v : Fin j ↪ Fin n) : Finset (Fin (n + 1)) :=
    insert 0 (Finset.univ.image fun i : Fin j => (v i).succ)
  have horb_card : ∀ v : Fin j ↪ Fin n, (orbSet v).card = j + 1 := fun v => by
    have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.image (fun i : Fin j => (v i).succ) := by
      simp [Fin.succ_ne_zero]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact v.injective (Fin.succ_injective _ hab)
  let seqOf (v : Fin j ↪ Fin n) (k : Fin (j + 1)) : Fin (n + 1) :=
    Fin.cases 0 (fun i => (v i).succ) k
  have hseq_inj : ∀ v : Fin j ↪ Fin n, Function.Injective (seqOf v) := by
    intro v a b
    refine Fin.cases (fun b => ?_) (fun a' b => ?_) a b
    · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
      simp [seqOf] at hab
      exact absurd hab.symm (Fin.succ_ne_zero _)
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
      · simp [seqOf] at hab
      · simp only [seqOf, Fin.cases_succ] at hab
        exact congrArg Fin.succ (v.injective (Fin.succ_injective _ hab))
  have hseq_mem : ∀ (v : Fin j ↪ Fin n) (k : Fin (j + 1)), seqOf v k ∈ orbSet v := by
    intro v k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [seqOf, orbSet]
    · simp only [seqOf, Fin.cases_succ, orbSet, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; exact ⟨i, rfl⟩
  let equivOf (v : Fin j ↪ Fin n) : Fin (j + 1) ⊕ {x : Fin (n + 1) // x ∉ orbSet v} ≃ Fin (n + 1) :=
    Equiv.ofBijective
      (fun s => match s with | Sum.inl k => seqOf v k | Sum.inr x => x.val)
      ⟨by
        intro s₁ s₂ h
        cases s₁ with
        | inl k₁ =>
          cases s₂ with
          | inl k₂ => exact congrArg Sum.inl (hseq_inj v h)
          | inr x₂ => dsimp only at h; exact absurd (h ▸ hseq_mem v k₁) x₂.property
        | inr x₁ =>
          cases s₂ with
          | inl k₂ => dsimp only at h; exact absurd (h.symm ▸ hseq_mem v k₂) x₁.property
          | inr x₂ => exact congrArg Sum.inr (Subtype.ext h),
       by
        intro y
        by_cases hy : y ∈ orbSet v
        · simp only [orbSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with rfl | ⟨i, rfl⟩
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl i.succ, rfl⟩
        · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩⟩
  let buildPerm (v : Fin j ↪ Fin n) (τ : Perm {x : Fin (n + 1) // x ∉ orbSet v}) : Perm (Fin (n + 1)) :=
    (equivOf v).permCongr (Perm.sumCongr (rot (j + 1) (Nat.succ_pos j)) τ)
  have hbuild_pow : ∀ (v : Fin j ↪ Fin n) (τ : Perm {x : Fin (n + 1) // x ∉ orbSet v}) (k : ℕ)
      (hk : k ≤ j), (buildPerm v τ ^ k) 0 = seqOf v ⟨k, by omega⟩ := by
    intro v τ k hk
    induction k with
    | zero => simp [seqOf]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      dsimp only [buildPerm]
      rw [Equiv.permCongr_apply]
      have hsymm : (equivOf v).symm (seqOf v ⟨k, by omega⟩) = Sum.inl ⟨k, by omega⟩ :=
        (equivOf v).symm_apply_eq.mpr rfl
      rw [hsymm, Perm.sumCongr_apply, Sum.map_inl]
      have hrot : rot (j + 1) (Nat.succ_pos j) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
        ext; change (k + 1) % (j + 1) = k + 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hrot]
      rfl
  have hbuild_ret : ∀ (v : Fin j ↪ Fin n) (τ : Perm {x : Fin (n + 1) // x ∉ orbSet v}),
      (buildPerm v τ ^ (j + 1)) 0 = 0 := by
    intro v τ
    rw [pow_succ', Perm.mul_apply, hbuild_pow v τ j le_rfl]
    dsimp only [buildPerm]
    rw [Equiv.permCongr_apply]
    have hsymm : (equivOf v).symm (seqOf v ⟨j, by omega⟩) = Sum.inl ⟨j, by omega⟩ :=
      (equivOf v).symm_apply_eq.mpr rfl
    rw [hsymm, Perm.sumCongr_apply, Sum.map_inl]
    have hrot : rot (j + 1) (Nat.succ_pos j) ⟨j, by omega⟩ = 0 := by
      ext; change (j + 1) % (j + 1) = 0; exact Nat.mod_self _
    rw [hrot]
    rfl
  have hbuild_orbLen : ∀ (v : Fin j ↪ Fin n) (τ : Perm {x : Fin (n + 1) // x ∉ orbSet v}),
      orbitLen (buildPerm v τ) 0 = j + 1 := by
    intro v τ
    have hs := orbitLen_spec (buildPerm v τ) 0
    have hle : orbitLen (buildPerm v τ) 0 ≤ j + 1 := by
      by_contra hgt
      exact hs.2.2.2 (j + 1) (Nat.succ_pos j) (by omega) (hbuild_ret v τ)
    have hge : j + 1 ≤ orbitLen (buildPerm v τ) 0 := by
      by_contra hlt
      have hk1 : 0 < orbitLen (buildPerm v τ) 0 := hs.1
      have hk2 : orbitLen (buildPerm v τ) 0 ≤ j := by omega
      have heq := hs.2.2.1
      rw [hbuild_pow v τ _ hk2] at heq
      have heq' : seqOf v ⟨orbitLen (buildPerm v τ) 0, by omega⟩ = seqOf v 0 := heq
      have hfin := hseq_inj v heq'
      have hval := congrArg Fin.val hfin
      simp at hval
      omega
    omega
  let Fset := Finset.univ.filter (fun σ : Perm (Fin (n + 1)) => getJ σ = j)
  have hcard_comp : ∀ v : Fin j ↪ Fin n,
      Fintype.card {x : Fin (n + 1) // x ∉ orbSet v} = n - j := fun v => by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, horb_card v]
    omega
  have hsum_sigma :
      ∑ p : (v : Fin j ↪ Fin n) × Perm {x : Fin (n + 1) // x ∉ orbSet v},
        permWeight f (buildPerm p.1 p.2) =
      n.descFactorial j * f (j + 1) * S_nat f (n - j) := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ v : Fin j ↪ Fin n,
        ∑ τ : Perm {x : Fin (n + 1) // x ∉ orbSet v}, permWeight f (buildPerm v τ) =
        f (j + 1) * S_nat f (n - j) := fun v => by
      have hterm : ∀ τ, permWeight f (buildPerm v τ) = f (j + 1) * permWeight f τ := fun τ => by
        dsimp only [buildPerm]
        rw [permWeight_permCongr, permWeight_sumCongr, permWeight_rot]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact S_type_congr f (Fintype.equivFinOfCardEq (hcard_comp v))
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_fin]
    ring
  unfold S_nat S_type at hsum_sigma
  rw [← hsum_sigma]
  symm
  refine Finset.sum_bij (fun p _ => buildPerm p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, getJ]
    rw [hbuild_orbLen]
    omega
  · intro p₁ _ p₂ _ heq
    have hv : p₁.1 = p₂.1 := by
      ext i
      have h1 := hbuild_pow p₁.1 p₁.2 (i.val + 1) (by omega)
      have h2 := hbuild_pow p₂.1 p₂.2 (i.val + 1) (by omega)
      rw [heq] at h1
      have hseq : seqOf p₁.1 ⟨i.val + 1, by omega⟩ = seqOf p₂.1 ⟨i.val + 1, by omega⟩ :=
        h1.symm.trans h2
      have hsucc : (p₁.1 i).succ = (p₂.1 i).succ := by
        simpa [seqOf, Fin.succ] using hseq
      exact congrArg Fin.val (Fin.succ_injective _ hsucc)
    rcases p₁ with ⟨v₁, τ₁⟩
    rcases p₂ with ⟨v₂, τ₂⟩
    dsimp only at hv heq
    subst hv
    congr 1
    ext x
    have hx := congrArg (fun σ => σ x.val) heq
    dsimp only [buildPerm] at hx
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply] at hx
    have hsymm : (equivOf v₁).symm x.val = Sum.inr x := (equivOf v₁).symm_apply_eq.mpr rfl
    rw [hsymm, Perm.sumCongr_apply, Perm.sumCongr_apply, Sum.map_inr, Sum.map_inr] at hx
    exact congrArg Fin.val (Subtype.ext_iff.mp (Sum.inr.inj ((equivOf v₁).injective hx)))
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, getJ] at hσ
    have hs := orbitLen_spec σ 0
    have hlen : orbitLen σ 0 = j + 1 := by omega
    have hinj := orbit_inj σ 0
    have hne0 : ∀ i : Fin j, (σ ^ (i.val + 1)) 0 ≠ 0 := fun i =>
      hs.2.2.2 (i.val + 1) (Nat.succ_pos _) (by omega)
    let v : Fin j ↪ Fin n :=
      ⟨fun i => ((σ ^ (i.val + 1)) 0).pred (hne0 i), by
        intro a b hab
        have h1 : (σ ^ (a.val + 1)) 0 = (σ ^ (b.val + 1)) 0 := by
          have := congrArg Fin.succ hab
          simpa using this
        have h2 : (⟨a.val + 1, by omega⟩ : Fin (orbitLen σ 0)) = ⟨b.val + 1, by omega⟩ :=
          hinj h1
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)⟩
    have hv_seq : ∀ k : Fin (j + 1), seqOf v k = (σ ^ k.val) 0 := by
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [seqOf]
      · simp only [seqOf, Fin.cases_succ, Fin.val_succ]
        exact Fin.succ_pred _ (hne0 i)
    have hstab : ∀ x : Fin (n + 1), x ∈ orbSet v ↔ σ x ∈ orbSet v := by
      have hmem_iff : ∀ y, y ∈ orbSet v ↔ ∃ k : Fin (j + 1), (σ ^ k.val) 0 = y := fun y => by
        constructor
        · intro hy
          simp only [orbSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with rfl | ⟨i, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨i.succ, (hv_seq i.succ).symm⟩
        · rintro ⟨k, rfl⟩
          rw [← hv_seq k]
          exact hseq_mem v k
      intro x
      rw [hmem_iff, hmem_iff]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k.val + 1 < j + 1
        · exact ⟨⟨k.val + 1, hk⟩, by rw [pow_succ', Perm.mul_apply]⟩
        · have hkeq : k.val + 1 = j + 1 := by omega
          refine ⟨0, ?_⟩
          simp only [Fin.val_zero, pow_zero, Perm.coe_one, id_eq]
          rw [← Perm.mul_apply, ← pow_succ', hkeq, ← hlen]
          exact hs.2.2.1.symm
      · rintro ⟨k, hk⟩
        by_cases hk0 : k.val = 0
        · refine ⟨Fin.last j, ?_⟩
          apply σ.injective
          rw [← Perm.mul_apply, ← pow_succ', show (Fin.last j).val + 1 = orbitLen σ 0 by simp [hlen],
              hs.2.2.1, ← hk, hk0, pow_zero, Perm.coe_one, id_eq]
        · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
          apply σ.injective
          rw [← Perm.mul_apply, ← pow_succ', show k.val - 1 + 1 = k.val by omega, hk]
    let τ : Perm {x : Fin (n + 1) // x ∉ orbSet v} :=
      { toFun := fun x => ⟨σ x.val, fun h => x.property ((hstab x.val).mpr h)⟩
        invFun := fun x => ⟨σ.symm x.val, fun h =>
          x.property ((hstab (σ.symm x.val)).mp h |> fun h' => by simpa using h')⟩
        left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }
    refine ⟨⟨v, τ⟩, Finset.mem_univ _, ?_⟩
    ext y
    by_cases hy : y ∈ orbSet v
    · obtain ⟨k, hk⟩ : ∃ k : Fin (j + 1), seqOf v k = y := by
        simp only [orbSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with rfl | ⟨i, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
      subst hk
      dsimp only [buildPerm]
      rw [Equiv.permCongr_apply]
      have hsymm : (equivOf v).symm (seqOf v k) = Sum.inl k := (equivOf v).symm_apply_eq.mpr rfl
      rw [hsymm, Perm.sumCongr_apply, Sum.map_inl]
      apply congrArg Fin.val
      change seqOf v (rot (j + 1) (Nat.succ_pos j) k) = σ (seqOf v k)
      rw [hv_seq, hv_seq]
      by_cases hk : k.val + 1 < j + 1
      · have hrot : (rot (j + 1) (Nat.succ_pos j) k).val = k.val + 1 := by
          change (k.val + 1) % (j + 1) = k.val + 1; exact Nat.mod_eq_of_lt hk
        rw [hrot, pow_succ', Perm.mul_apply]
      · have hkeq : k.val + 1 = j + 1 := by omega
        have hrot : (rot (j + 1) (Nat.succ_pos j) k).val = 0 := by
          change (k.val + 1) % (j + 1) = 0; rw [hkeq, Nat.mod_self]
        rw [hrot, pow_zero, Perm.coe_one, id_eq, ← Perm.mul_apply, ← pow_succ', hkeq, ← hlen]
        exact hs.2.2.1.symm
    · dsimp only [buildPerm]
      rw [Equiv.permCongr_apply]
      have hsymm : (equivOf v).symm y = Sum.inr ⟨y, hy⟩ := (equivOf v).symm_apply_eq.mpr rfl
      rw [hsymm, Perm.sumCongr_apply, Sum.map_inr]
      rfl
  · intro _ _; rfl

private lemma a_eq_S_nat (n : ℕ) : OMA.S_oeis_a028342.a n = (S_nat divCount n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [a_zero]
      have h0 : S_nat divCount 0 = 1 := by simp [S_nat, S_type, permWeight]
      rw [h0]; norm_num
    | succ n =>
      rw [a_succ, S_nat_succ]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih (n - j) (by omega)]

/-! ### Part 3: Free group orbit divisibility & Product congruence `S_nat f (n + k) ≡ S_nat f n * S_nat f k [MOD k]` -/

private lemma card_mul_dvd_sum_of_free_action {G T : Type*} [Group G] [Fintype G]
    [Fintype T] [DecidableEq T]
    (act : G → T → T)
    (h1 : ∀ t, act 1 t = t)
    (hmul : ∀ g₁ g₂ t, act (g₁ * g₂) t = act g₁ (act g₂ t))
    (w : T → ℕ) (hw : ∀ g t, w (act g t) = w t)
    (S : Finset T) (hS : ∀ g, ∀ t ∈ S, act g t ∈ S)
    (hfree : ∀ t ∈ S, ∀ g : G, act g t = t → g = 1)
    {d : ℕ} (hd : ∀ t ∈ S, d ∣ w t) :
    Fintype.card G * d ∣ ∑ t ∈ S, w t := by
  classical
  let orb (t : T) : Finset T := Finset.univ.image (fun g : G => act g t)
  have horb_sub : ∀ t ∈ S, orb t ⊆ S := fun t ht x hx => by
    rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
    exact hS g t ht
  have horb_mem_self : ∀ t, t ∈ orb t := fun t =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h1 t⟩
  have horb_eq : ∀ t x, x ∈ orb t → orb x = orb t := fun t x hx => by
    rcases Finset.mem_image.mp hx with ⟨g₀, _, rfl⟩
    ext y
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g * g₀, hmul g g₀ t⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g * g₀⁻¹, by rw [← hmul, inv_mul_cancel_right]⟩
  have horb_card : ∀ t ∈ S, (orb t).card = Fintype.card G := fun t ht => by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro g₁ g₂ heq
      dsimp only at heq
      have hact : act (g₁⁻¹ * g₂) t = t := by
        rw [hmul, ← heq, ← hmul, inv_mul_cancel, h1]
      exact inv_mul_eq_one.mp (hfree t ht (g₁⁻¹ * g₂) hact)
  have horb_sum : ∀ t ∈ S, ∑ x ∈ orb t, w x = Fintype.card G * w t := fun t ht => by
    have hconst : ∀ x ∈ orb t, w x = w t := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      exact hw g t
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, horb_card t ht]
  have hpart : ∑ t ∈ S, w t = ∑ o ∈ S.image orb, ∑ x ∈ o, w x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, horb_mem_self x⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact horb_sub t ht hx
    · intro o₁ ho₁ o₂ ho₂ hne
      rcases Finset.mem_image.mp ho₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp ho₂ with ⟨t₂, _, rfl⟩
      change Disjoint (orb t₁) (orb t₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((horb_eq t₁ x hx₁).symm.trans (horb_eq t₂ x hx₂))
  rw [hpart]
  refine Finset.dvd_sum fun o ho => ?_
  rcases Finset.mem_image.mp ho with ⟨t, ht, rfl⟩
  rw [horb_sum t ht]
  exact mul_dvd_mul_left _ (hd t ht)

private lemma S_nat_add_modEq (f : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    S_nat f (n + k) ≡ S_nat f n * S_nat f k [MOD k] := by
  classical
  have : NeZero k := ⟨by omega⟩
  have e_k : Fin k ≃ ZMod k := (ZMod.finEquiv k).toEquiv
  have e_fin : Fin (n + k) ≃ Fin n ⊕ ZMod k :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr (Equiv.refl (Fin n)) e_k)
  have hS_nk : S_nat f (n + k) = S_type f (Fin n ⊕ ZMod k) := S_type_congr f e_fin
  have hS_k : S_nat f k = S_type f (ZMod k) := S_type_congr f e_k
  rw [hS_nk, hS_k]
  unfold S_nat S_type
  let pres (σ : Perm (Fin n ⊕ ZMod k)) : Prop := ∀ x : Fin n, (σ (Sum.inl x)).isLeft
  let Fixed := Finset.univ.filter pres
  let Mixed := Finset.univ.filter (fun σ => ¬ pres σ)
  have hsplit : ∑ σ : Perm (Fin n ⊕ ZMod k), permWeight f σ =
      (∑ σ ∈ Fixed, permWeight f σ) + ∑ σ ∈ Mixed, permWeight f σ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pres]
  rw [hsplit]
  have hFixed : ∑ σ ∈ Fixed, permWeight f σ =
      (∑ σ₁ : Perm (Fin n), permWeight f σ₁) * (∑ σ₂ : Perm (ZMod k), permWeight f σ₂) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun p _ => Perm.sumCongr p.1 p.2) ?_ ?_ ?_ ?_
    · intro p _; simp [Fixed, pres]
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · ext x
        have h := congrArg (fun σ => σ (Sum.inl x)) heq
        have h' : Sum.inl (α := Fin n) (β := ZMod k) (p₁.1 x) = Sum.inl (p₂.1 x) := by
          simpa using h
        exact congrArg Fin.val (Sum.inl.inj h')
      · ext y
        have h := congrArg (fun σ => σ (Sum.inr y)) heq
        have h' : Sum.inr (α := Fin n) (β := ZMod k) (p₁.2 y) = Sum.inr (p₂.2 y) := by
          simpa using h
        exact Sum.inr.inj h'
    · intro σ hσ
      have hL : ∀ x : Fin n, ∃ x' : Fin n, σ (Sum.inl x) = Sum.inl x' := fun x => by
        have hx := (Finset.mem_filter.mp hσ).2 x
        cases h : σ (Sum.inl x) with
        | inl x' => exact ⟨x', rfl⟩
        | inr y => rw [h] at hx; simp at hx
      let fL : Fin n → Fin n := fun x => Classical.choose (hL x)
      have hfL : ∀ x, σ (Sum.inl x) = Sum.inl (fL x) := fun x => Classical.choose_spec (hL x)
      have hfL_inj : Function.Injective fL := fun a b hab => by
        apply Sum.inl_injective; apply σ.injective; rw [hfL, hfL, hab]
      have hfL_bij : Function.Bijective fL := (Finite.injective_iff_bijective).mp hfL_inj
      let σ₁ : Perm (Fin n) := Equiv.ofBijective fL hfL_bij
      have hR : ∀ y : ZMod k, ∃ y' : ZMod k, σ (Sum.inr y) = Sum.inr y' := fun y => by
        cases h : σ (Sum.inr y) with
        | inr y' => exact ⟨y', rfl⟩
        | inl x' =>
          obtain ⟨x, hx⟩ := hfL_bij.2 x'
          have hcontra : σ (Sum.inl x) = σ (Sum.inr y) := by rw [hfL, hx, h]
          exact absurd (σ.injective hcontra) (by simp)
      let fR : ZMod k → ZMod k := fun y => Classical.choose (hR y)
      have hfR : ∀ y, σ (Sum.inr y) = Sum.inr (fR y) := fun y => Classical.choose_spec (hR y)
      have hfR_inj : Function.Injective fR := fun a b hab => by
        apply Sum.inr_injective; apply σ.injective; rw [hfR, hfR, hab]
      let σ₂ : Perm (ZMod k) := Equiv.ofBijective fR ((Finite.injective_iff_bijective).mp hfR_inj)
      refine ⟨(σ₁, σ₂), Finset.mem_univ _, ?_⟩
      ext z
      cases z with
      | inl x => exact (hfL x).symm
      | inr y => exact (hfR y).symm
    · intro p _; exact (permWeight_sumCongr f p.1 p.2).symm
  let gOf (u : Multiplicative (ZMod k)) : Perm (Fin n ⊕ ZMod k) :=
    Perm.sumCongr 1 (Equiv.addRight (Multiplicative.toAdd u))
  have hg1 : gOf 1 = 1 := by ext z; cases z <;> simp [gOf]
  have hgmul : ∀ u v, gOf (u * v) = gOf u * gOf v := fun u v => by
    ext z; cases z with
    | inl x => simp [gOf]
    | inr y => simp [gOf, add_comm]
  let act (u : Multiplicative (ZMod k)) (σ : Perm (Fin n ⊕ ZMod k)) : Perm (Fin n ⊕ ZMod k) :=
    gOf u * σ * (gOf u)⁻¹
  have hact1 : ∀ σ, act 1 σ = σ := fun σ => by simp [act, hg1]
  have hactmul : ∀ u v σ, act (u * v) σ = act u (act v σ) := fun u v σ => by
    simp only [act, hgmul, mul_inv_rev, mul_assoc]
  have hactw : ∀ u σ, permWeight f (act u σ) = permWeight f σ := fun u σ =>
    permWeight_conj f (gOf u) σ
  have hactM : ∀ u, ∀ σ ∈ Mixed, act u σ ∈ Mixed := fun u σ hσ => by
    simp only [Mixed, Finset.mem_filter, Finset.mem_univ, true_and, pres, not_forall] at hσ ⊢
    rcases hσ with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    cases h : σ (Sum.inl x) with
    | inl x' => rw [h] at hx; simp at hx
    | inr y =>
      have hval : act u σ (Sum.inl x) = Sum.inr (y + Multiplicative.toAdd u) := by
        simp [act, gOf, h]
      rw [hval]; simp
  have hfree : ∀ σ ∈ Mixed, ∀ u : Multiplicative (ZMod k), act u σ = σ → u = 1 := fun σ hσ u hu => by
    simp only [Mixed, Finset.mem_filter, Finset.mem_univ, true_and, pres, not_forall] at hσ
    rcases hσ with ⟨x, hx⟩
    cases h : σ (Sum.inl x) with
    | inl x' => rw [h] at hx; simp at hx
    | inr y =>
      have heq := congrArg (fun τ => τ (Sum.inl x)) hu
      have hval : act u σ (Sum.inl x) = Sum.inr (y + Multiplicative.toAdd u) := by
        simp [act, gOf, h]
      rw [hval, h] at heq
      have hy : y + Multiplicative.toAdd u = y := Sum.inr.inj heq
      have h0 : Multiplicative.toAdd u = 0 := by simpa using add_left_cancel (hy.trans (add_zero y).symm)
      exact Multiplicative.toAdd.injective (by simpa using h0)
  have hdvd : k ∣ ∑ σ ∈ Mixed, permWeight f σ := by
    have h := card_mul_dvd_sum_of_free_action act hact1 hactmul (permWeight f) hactw Mixed hactM hfree
      (d := 1) (fun _ _ => one_dvd _)
    simpa [Fintype.card_multiplicative, ZMod.card, mul_one] using h
  rw [hFixed]
  have hmod : (∑ σ₁ : Perm (Fin n), permWeight f σ₁) * (∑ σ₂ : Perm (ZMod k), permWeight f σ₂) +
      ∑ σ ∈ Mixed, permWeight f σ ≡
      (∑ σ₁ : Perm (Fin n), permWeight f σ₁) * (∑ σ₂ : Perm (ZMod k), permWeight f σ₂) + 0 [MOD k] :=
    Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hdvd)
  simpa using hmod

private lemma S_nat_add_mul_modEq (f : ℕ → ℕ) (n q m : ℕ) (hq : 1 ≤ q) :
    S_nat f (n + m * q) ≡ S_nat f n * S_nat f q ^ m [MOD q] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have h1 : n + (m + 1) * q = (n + m * q) + q := by ring
    rw [h1, pow_succ]
    exact (S_nat_add_modEq f (n + m * q) q hq).trans
      ((ih.mul_right (S_nat f q)).trans (by rw [mul_assoc]))

/-! ### Part 4: Wreath-product operator `T` and iterated collapse modulo `p^r` -/

private def T (p : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ :=
  p ^ (L - 1) * (f L ^ p + (p - 1) * f (p * L))

private def liftPerm {α : Type*} {p : ℕ} (π : Perm α) (b : α → ZMod p) : Perm (α × ZMod p) where
  toFun q := (π q.1, q.2 + b q.1)
  invFun q := (π.symm q.1, q.2 - b (π.symm q.1))
  left_inv q := by simp
  right_inv q := by simp

/-- `m` parallel copies of `rot L` on `Fin L × Fin m` have weight `(f L)^m`. -/
private def blockRot (L : ℕ) (hL : 1 ≤ L) (m : ℕ) : Perm (Fin L × Fin m) where
  toFun q := (rot L hL q.1, q.2)
  invFun q := ((rot L hL).symm q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

private lemma permWeight_blockRot (f : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L) (m : ℕ) :
    permWeight f (blockRot L hL m) = f L ^ m := by
  induction m with
  | zero =>
    have h1 : blockRot L hL 0 = 1 := by ext ⟨_, y⟩ <;> exact Fin.elim0 y
    rw [h1, permWeight_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_zero, pow_zero, pow_zero]
  | succ m ih =>
    let e2 : (Fin L × Fin m) ⊕ Fin L ≃ Fin L × Fin (m + 1) :=
      { toFun := fun s => match s with
          | Sum.inl (i, k) => (i, k.castSucc)
          | Sum.inr i => (i, Fin.last m)
        invFun := fun (i, k) =>
          Fin.lastCases (Sum.inr i) (fun k' => Sum.inl (i, k')) k
        left_inv := fun s => by
          cases s with
          | inl p => rcases p with ⟨i, k⟩; simp
          | inr i => simp
        right_inv := fun (i, k) => by
          refine Fin.lastCases ?_ (fun k' => ?_) k <;> simp }
    have hconj : e2.permCongr (Perm.sumCongr (blockRot L hL m) (rot L hL)) = blockRot L hL (m + 1) := by
      ext ⟨i, k⟩
      · refine Fin.lastCases ?_ (fun k' => ?_) k <;> simp [e2, blockRot]
      · refine Fin.lastCases ?_ (fun k' => ?_) k <;> simp [e2, blockRot]
    rw [← hconj, permWeight_permCongr, permWeight_sumCongr, ih, permWeight_rot, pow_succ]

private lemma sum_liftPerm_cycle {p : ℕ} [Fact p.Prime] (f : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L) :
    ∑ b : Fin L → ZMod p, permWeight f (liftPerm (rot L hL) b) = T p f L := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  let canon (s : ZMod p) : Perm (Fin L × ZMod p) :=
    liftPerm (rot L hL) (fun i => if i.val + 1 = L then s else 0)
  have hconj : ∀ b : Fin L → ZMod p,
      permWeight f (liftPerm (rot L hL) b) = permWeight f (canon (∑ i : Fin L, b i)) := by
    intro b
    let S : Fin L → ZMod p := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), b j
    let φ : Perm (Fin L × ZMod p) :=
      { toFun := fun q => (q.1, q.2 + S q.1)
        invFun := fun q => (q.1, q.2 - S q.1)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    have heq : φ⁻¹ * liftPerm (rot L hL) b * φ = canon (∑ i : Fin L, b i) := by
      ext ⟨i, x⟩
      · simp [φ, liftPerm, canon]
      · simp only [Perm.mul_apply, liftPerm, canon, φ, Equiv.coe_fn_mk]
        change x + S i + b i - S (rot L hL i) = x + if i.val + 1 = L then ∑ j : Fin L, b j else 0
        by_cases hi : i.val + 1 < L
        · have hne : ¬ (i.val + 1 = L) := by omega
          have hrot : rot L hL i = ⟨i.val + 1, hi⟩ := by
            ext; change (i.val + 1) % L = i.val + 1; exact Nat.mod_eq_of_lt hi
          rw [if_neg hne, hrot]
          have hS_step : S ⟨i.val + 1, hi⟩ = S i + b i := by
            dsimp only [S]
            have hfilt : Finset.univ.filter (fun j : Fin L => j.val < i.val + 1) =
                insert i (Finset.univ.filter (fun j : Fin L => j.val < i.val)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro hj
                by_cases hji : j.val = i.val
                · left; exact Fin.ext hji
                · right; omega
              · rintro (rfl | hj) <;> omega
            rw [hfilt, Finset.sum_insert (by simp), add_comm]
          rw [hS_step]
          ring
        · have hieq : i.val + 1 = L := by omega
          rw [if_pos hieq]
          have hrot : rot L hL i = ⟨0, by omega⟩ := by
            ext; change (i.val + 1) % L = 0; rw [hieq, Nat.mod_self]
          rw [hrot]
          have hS0 : S ⟨0, by omega⟩ = 0 := by
            dsimp only [S]
            have hemp : Finset.univ.filter (fun j : Fin L => j.val < 0) = ∅ := by
              ext j; simp
            rw [hemp, Finset.sum_empty]
          have hSlast : S i + b i = ∑ j : Fin L, b j := by
            dsimp only [S]
            have hfilt : Finset.univ =
                insert i (Finset.univ.filter (fun j : Fin L => j.val < i.val)) := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
              by_cases hji : j.val = i.val
              · left; exact Fin.ext hji
              · right; omega
            calc (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), b j) + b i
                = b i + ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), b j := add_comm _ _
              _ = ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin L => j.val < i.val)), b j :=
                  (Finset.sum_insert (by simp)).symm
              _ = ∑ j : Fin L, b j := by rw [← hfilt]
          rw [hS0]
          calc x + S i + b i - 0 = x + (S i + b i) := by ring
            _ = x + ∑ j : Fin L, b j := by rw [hSlast]
    have hpc := permWeight_conj f φ⁻¹ (liftPerm (rot L hL) b)
    rw [inv_inv, heq] at hpc
    exact hpc.symm
  have hcanon0 : permWeight f (canon 0) = f L ^ p := by
    let e0 : Fin L × Fin p ≃ Fin L × ZMod p :=
      Equiv.prodCongr (Equiv.refl (Fin L)) (ZMod.finEquiv p).toEquiv
    have hconj0 : e0.permCongr (blockRot L hL p) = canon 0 := by
      ext ⟨i, x⟩
      · simp [e0, blockRot, canon, liftPerm]
      · simp [e0, blockRot, canon, liftPerm]
    rw [← hconj0, permWeight_permCongr, permWeight_blockRot]
  have hcanon_ne : ∀ s : ZMod p, s ≠ 0 → permWeight f (canon s) = f (p * L) := by
    intro s hs
    have hpl : 1 ≤ p * L := Nat.mul_pos hp_pos (by omega)
    let e : Fin (p * L) ≃ Fin L × ZMod p :=
      { toFun := fun t => (⟨t.val % L, Nat.mod_lt _ (by omega)⟩, ((t.val / L : ℕ) : ZMod p) * s)
        invFun := fun q =>
          ⟨((q.2 * s⁻¹).val) * L + q.1.val, by
            have h1 : (q.2 * s⁻¹).val < p := ZMod.val_lt _
            have h2 : q.1.val < L := q.1.isLt
            nlinarith⟩
        left_inv := fun t => by
          ext
          dsimp only
          have hlt : t.val / L < p :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq t.isLt (mul_comm p L))
          have hmul : (((t.val / L : ℕ) : ZMod p) * s) * s⁻¹ = ((t.val / L : ℕ) : ZMod p) := by
            rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
          rw [hmul, ZMod.val_natCast_of_lt hlt, mul_comm, Nat.div_add_mod]
        right_inv := fun ⟨i, x⟩ => by
          have h1 : (x * s⁻¹).val < p := ZMod.val_lt _
          have h2 : i.val < L := i.isLt
          ext
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
          · dsimp only
            rw [mul_comm ((x * s⁻¹).val) L, Nat.mul_add_div (by omega : 0 < L),
                Nat.div_eq_of_lt h2, add_zero, ZMod.natCast_zmod_val,
                mul_assoc, inv_mul_cancel₀ hs, mul_one] }
    have hconj_e : e.permCongr (rot (p * L) hpl) = canon s := by
      ext ⟨i, x⟩
      · rw [Equiv.permCongr_apply]
        set k := (x * s⁻¹).val
        have hk : k < p := ZMod.val_lt _
        have hi : i.val < L := i.isLt
        dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, canon, liftPerm, rot]
        change ((k * L + i.val + 1) % (p * L)) % L = (i.val + 1) % L
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L p),
            show k * L + i.val + 1 = k * L + (i.val + 1) by omega,
            Nat.mul_add_mod_self_right]
      · rw [Equiv.permCongr_apply]
        set k := (x * s⁻¹).val
        have hk : k < p := ZMod.val_lt _
        have hi : i.val < L := i.isLt
        have hks : (k : ZMod p) * s = x := by
          dsimp only [k]
          rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hs, mul_one]
        dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, canon, liftPerm, rot]
        change ((((k * L + i.val + 1) % (p * L)) / L : ℕ) : ZMod p) * s =
          x + if i.val + 1 = L then s else 0
        by_cases htop : k * L + i.val + 1 < p * L
        · rw [Nat.mod_eq_of_lt htop]
          by_cases hil : i.val + 1 < L
          · rw [if_neg (by omega), add_zero,
                show k * L + i.val + 1 = L * k + (i.val + 1) by ring,
                Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt hil, add_zero, hks]
          · have hieq : i.val + 1 = L := by omega
            rw [if_pos hieq, show k * L + i.val + 1 = (k + 1) * L by nlinarith,
                Nat.mul_div_left _ (by omega : 0 < L), Nat.cast_add, Nat.cast_one,
                add_mul, one_mul, hks]
        · have heq_top : k * L + i.val + 1 = p * L := by nlinarith
          have hieq : i.val + 1 = L := by
            have hdvd : L ∣ i.val + 1 := by
              have : i.val + 1 = (p - k) * L := by
                have := Nat.mul_sub_right_distrib p k L
                omega
              exact ⟨p - k, by linarith⟩
            have hle : L ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
            omega
          have hkeq : k + 1 = p := by nlinarith
          rw [heq_top, Nat.mod_self, Nat.zero_div, Nat.cast_zero, zero_mul, if_pos hieq]
          have h0 : ((k + 1 : ℕ) : ZMod p) = 0 := by rw [hkeq, ZMod.natCast_self]
          calc (0 : ZMod p) = ((k + 1 : ℕ) : ZMod p) * s := by rw [h0, zero_mul]
            _ = (k : ZMod p) * s + s := by push_cast; ring
            _ = x + s := by rw [hks]
    rw [← hconj_e, permWeight_permCongr, permWeight_rot]
  simp_rw [hconj]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun b : Fin L → ZMod p => ∑ i, b i)
      (fun _ _ => Finset.mem_univ _)]
  have hfiber_card : ∀ s : ZMod p,
      (Finset.univ.filter (fun b : Fin L → ZMod p => ∑ i : Fin L, b i = s)).card = p ^ (L - 1) := by
    intro s
    cases L with
    | zero => omega
    | succ L' =>
      have heq : (Finset.univ.filter (fun b : Fin (L' + 1) → ZMod p => ∑ i, b i = s)).card =
          Fintype.card (Fin L' → ZMod p) := by
        symm
        refine Finset.card_bij
          (fun (c : Fin L' → ZMod p) _ => Fin.snoc c (s - ∑ i : Fin L', c i)) ?_ ?_ ?_
        · intro c _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last]
          ring
        · intro c₁ _ c₂ _ h
          ext i
          have := congrFun h i.castSucc
          simpa [Fin.snoc_castSucc] using this
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨fun i => b i.castSucc, Finset.mem_univ _, ?_⟩
          ext i
          refine Fin.lastCases ?_ (fun j => by simp [Fin.snoc_castSucc]) i
          simp only [Fin.snoc_last]
          rw [Fin.sum_univ_castSucc] at hb
          exact (eq_sub_of_add_eq' hb).symm
      simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using heq
  have hsum_val : ∀ s : ZMod p,
      ∑ b ∈ Finset.univ.filter (fun b : Fin L → ZMod p => ∑ i, b i = s),
        permWeight f (canon (∑ i, b i)) = p ^ (L - 1) * permWeight f (canon s) := fun s => by
    have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin L → ZMod p => ∑ i, b i = s),
        permWeight f (canon (∑ i, b i)) = permWeight f (canon s) := fun b hb => by
      rw [(Finset.mem_filter.mp hb).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfiber_card s]
  simp_rw [hsum_val, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun s : ZMod p => permWeight f (canon s)) (Finset.mem_univ (0 : ZMod p)),
      hcanon0]
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod p), permWeight f (canon s) = (p - 1) * f (p * L) := by
    have hc : ∀ s ∈ Finset.univ.erase (0 : ZMod p), permWeight f (canon s) = f (p * L) := fun s hs =>
      hcanon_ne s (Finset.mem_erase.mp hs).1
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hrest]
  rfl

/-- General wreath-product sum identity: for any finite type `α` and `π : Perm α`,
`∑ b : α → ZMod p, permWeight f (liftPerm π b) = permWeight (T p f) π`. -/
private lemma sum_liftPerm_eq {p : ℕ} [Fact p.Prime] (f : ℕ → ℕ) :
    ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∀ π : Perm α, ∑ b : α → ZMod p, permWeight f (liftPerm π b) = permWeight (T p f) π := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard π
    classical
    cases n with
    | zero =>
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have : Unique (α → ZMod p) := inferInstance
      have h1 : ∀ b : α → ZMod p, liftPerm π b = 1 := fun _ => by ext ⟨a, _⟩ <;> exact isEmptyElim a
      have hπ : π = 1 := by ext a; exact isEmptyElim a
      simp_rw [h1]
      rw [Fintype.sum_unique, hπ, permWeight_one, permWeight_one,
          Fintype.card_prod, hcard, zero_mul, pow_zero, pow_zero]
    | succ n' =>
      obtain ⟨x₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      set L := orbitLen π x₀
      have hs := orbitLen_spec π x₀
      have hL1 : 1 ≤ L := hs.1
      have hLle : L ≤ n' + 1 := by omega
      have hinj := orbit_inj π x₀
      let orbS : Finset α := Finset.univ.image (fun k : Fin L => (π ^ k.val) x₀)
      have horb_card : orbS.card = L := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hstab : ∀ y : α, y ∈ orbS ↔ π y ∈ orbS := fun y => by
        simp only [orbS, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk : k.val + 1 < L
          · exact ⟨⟨k.val + 1, hk⟩, by rw [pow_succ', Perm.mul_apply]⟩
          · have hkeq : k.val + 1 = L := by omega
            refine ⟨⟨0, by omega⟩, ?_⟩
            rw [pow_zero, Perm.coe_one, id_eq, ← Perm.mul_apply, ← pow_succ', hkeq]
            exact hs.2.2.1.symm
        · rintro ⟨k, hk⟩
          by_cases hk0 : k.val = 0
          · refine ⟨⟨L - 1, by omega⟩, ?_⟩
            apply π.injective
            rw [← Perm.mul_apply, ← pow_succ', show L - 1 + 1 = L by omega,
                hs.2.2.1, ← hk, hk0, pow_zero, Perm.coe_one, id_eq]
          · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
            apply π.injective
            rw [← Perm.mul_apply, ← pow_succ', show k.val - 1 + 1 = k.val by omega, hk]
      let β := {y : α // y ∉ orbS}
      have hcard_β : Fintype.card β = n' + 1 - L := by
        rw [Fintype.card_subtype_compl, hcard, Fintype.card_coe, horb_card]
      let eα : Fin L ⊕ β ≃ α :=
        Equiv.ofBijective
          (fun s => match s with | Sum.inl k => (π ^ k.val) x₀ | Sum.inr y => y.val)
          ⟨by
            intro s₁ s₂ h
            cases s₁ with
            | inl k₁ =>
              cases s₂ with
              | inl k₂ => exact congrArg Sum.inl (hinj h)
              | inr y₂ =>
                dsimp only at h
                have hm : (π ^ k₁.val) x₀ ∈ orbS := Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
                exact absurd (h ▸ hm) y₂.property
            | inr y₁ =>
              cases s₂ with
              | inl k₂ =>
                dsimp only at h
                have hm : (π ^ k₂.val) x₀ ∈ orbS := Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, rfl⟩
                exact absurd (h.symm ▸ hm) y₁.property
              | inr y₂ => exact congrArg Sum.inr (Subtype.ext h),
           by
            intro y
            by_cases hy : y ∈ orbS
            · rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
              exact ⟨Sum.inl k, rfl⟩
            · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩⟩
      let π' : Perm β :=
        { toFun := fun y => ⟨π y.val, fun h => y.property ((hstab y.val).mpr h)⟩
          invFun := fun y => ⟨π.symm y.val, fun h =>
            y.property ((hstab (π.symm y.val)).mp h |> fun h' => by simpa using h')⟩
          left_inv := fun y => Subtype.ext (π.symm_apply_apply y.val)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.val) }
      have hπ_conj : eα.permCongr (Perm.sumCongr (rot L hL1) π') = π := by
        ext y
        by_cases hy : y ∈ orbS
        · rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          rw [Equiv.permCongr_apply]
          have hsymm : eα.symm ((π ^ k.val) x₀) = Sum.inl k := eα.symm_apply_eq.mpr rfl
          rw [hsymm, Perm.sumCongr_apply, Sum.map_inl]
          change (π ^ (rot L hL1 k).val) x₀ = π ((π ^ k.val) x₀)
          by_cases hk : k.val + 1 < L
          · have hrot : (rot L hL1 k).val = k.val + 1 := by
              change (k.val + 1) % L = k.val + 1; exact Nat.mod_eq_of_lt hk
            rw [hrot, pow_succ', Perm.mul_apply]
          · have hkeq : k.val + 1 = L := by omega
            have hrot : (rot L hL1 k).val = 0 := by
              change (k.val + 1) % L = 0; rw [hkeq, Nat.mod_self]
            rw [hrot, pow_zero, Perm.coe_one, id_eq, ← Perm.mul_apply, ← pow_succ', hkeq]
            exact hs.2.2.1.symm
        · rw [Equiv.permCongr_apply]
          have hsymm : eα.symm y = Sum.inr ⟨y, hy⟩ := eα.symm_apply_eq.mpr rfl
          rw [hsymm, Perm.sumCongr_apply, Sum.map_inr]
          rfl
      -- Equivalence on `b : α → ZMod p` splitting into `(Fin L → ZMod p) × (β → ZMod p)`
      let eb : (Fin L → ZMod p) × (β → ZMod p) ≃ (α → ZMod p) :=
        (Equiv.sumArrowEquivProdArrow (Fin L) β (ZMod p)).symm.trans
          (Equiv.arrowCongr eα (Equiv.refl (ZMod p)))
      let eprod : (Fin L × ZMod p) ⊕ (β × ZMod p) ≃ α × ZMod p :=
        (Equiv.sumProdDistrib (Fin L) β (ZMod p)).symm.trans
          (Equiv.prodCongr eα (Equiv.refl (ZMod p)))
      have hterm : ∀ (b₁ : Fin L → ZMod p) (b₂ : β → ZMod p),
          permWeight f (liftPerm π (eb (b₁, b₂))) =
            permWeight f (liftPerm (rot L hL1) b₁) * permWeight f (liftPerm π' b₂) := by
        intro b₁ b₂
        have hconj_l : eprod.permCongr (Perm.sumCongr (liftPerm (rot L hL1) b₁) (liftPerm π' b₂)) =
            liftPerm π (eb (b₁, b₂)) := by
          have hπ_eα : ∀ s : Fin L ⊕ β, π (eα s) = eα (Perm.sumCongr (rot L hL1) π' s) := fun s => by
            have := congrArg (fun τ => τ (eα s)) hπ_conj
            simpa [Equiv.permCongr_apply] using this.symm
          ext ⟨y, x⟩
          · obtain ⟨s, rfl⟩ := eα.surjective y
            cases s with
            | inl k =>
              have hs1 : eprod.symm (eα (Sum.inl k), x) = Sum.inl (k, x) :=
                eprod.symm_apply_eq.mpr rfl
              rw [Equiv.permCongr_apply, hs1]
              change eα (Sum.inl (rot L hL1 k)) = π (eα (Sum.inl k))
              simpa using (hπ_eα (Sum.inl k)).symm
            | inr z =>
              have hs1 : eprod.symm (eα (Sum.inr z), x) = Sum.inr (z, x) :=
                eprod.symm_apply_eq.mpr rfl
              rw [Equiv.permCongr_apply, hs1]
              change eα (Sum.inr (π' z)) = π (eα (Sum.inr z))
              simpa using (hπ_eα (Sum.inr z)).symm
          · obtain ⟨s, rfl⟩ := eα.surjective y
            cases s with
            | inl k =>
              have hs1 : eprod.symm (eα (Sum.inl k), x) = Sum.inl (k, x) :=
                eprod.symm_apply_eq.mpr rfl
              rw [Equiv.permCongr_apply, hs1]
              change x + b₁ k = x + eb (b₁, b₂) (eα (Sum.inl k))
              simp [eb]
            | inr z =>
              have hs1 : eprod.symm (eα (Sum.inr z), x) = Sum.inr (z, x) :=
                eprod.symm_apply_eq.mpr rfl
              rw [Equiv.permCongr_apply, hs1]
              change x + b₂ z = x + eb (b₁, b₂) (eα (Sum.inr z))
              simp [eb]
        rw [← hconj_l, permWeight_permCongr, permWeight_sumCongr]
      rw [← Fintype.sum_equiv eb _ (fun b => permWeight f (liftPerm π b)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_liftPerm_cycle f L hL1,
          ih (n' + 1 - L) (by omega) β hcard_β π',
          ← permWeight_rot (T p f) L hL1, ← permWeight_sumCongr, ← permWeight_permCongr (T p f) eα,
          hπ_conj]

/-- One step of wreath-product collapse modulo `p^r`. -/
private lemma wreath_collapse_step {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r)
    (hd : ∀ L, 2 ≤ L → p ^ (r - m) ∣ f L) :
    S_nat f (p ^ m) ≡ S_nat (T p f) (p ^ (m - 1)) [MOD p ^ r] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ m
  set M := p ^ (m - 1)
  have hq_pos : 0 < q := pow_pos hp.pos m
  have hM_pos : 0 < M := pow_pos hp.pos (m - 1)
  have hq_eq : q = p * M := by
    dsimp only [q, M]
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have : NeZero q := ⟨by omega⟩
  have hS_q : S_nat f q = S_type f (ZMod q) := S_type_congr f (ZMod.finEquiv q).toEquiv
  rw [hS_q]
  unfold S_type
  let τ : Perm (ZMod q) := Equiv.addRight (M : ZMod q)
  let Cent := Finset.univ.filter (fun σ : Perm (ZMod q) => σ * τ = τ * σ)
  let NonCent := Finset.univ.filter (fun σ : Perm (ZMod q) => ¬ (σ * τ = τ * σ))
  have hsplit : ∑ σ : Perm (ZMod q), permWeight f σ =
      (∑ σ ∈ Cent, permWeight f σ) + ∑ σ ∈ NonCent, permWeight f σ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm (ZMod q) => σ * τ = τ * σ)]
  rw [hsplit]
  -- Step A: `p ^ r ∣ ∑ σ ∈ NonCent, permWeight f σ` via free conjugation action of `Multiplicative (ZMod q)`.
  let gOf (u : Multiplicative (ZMod q)) : Perm (ZMod q) := Equiv.addRight (Multiplicative.toAdd u)
  have hg1 : gOf 1 = 1 := by ext y; simp [gOf]
  have hgmul : ∀ u v, gOf (u * v) = gOf u * gOf v := fun u v => by
    ext y; change y + (Multiplicative.toAdd u + Multiplicative.toAdd v) =
      (y + Multiplicative.toAdd v) + Multiplicative.toAdd u; ring
  have hg_comm_τ : ∀ u, gOf u * τ = τ * gOf u := fun u => by
    ext y; change (y + (M : ZMod q)) + Multiplicative.toAdd u =
      (y + Multiplicative.toAdd u) + (M : ZMod q); ring
  let act (u : Multiplicative (ZMod q)) (σ : Perm (ZMod q)) : Perm (ZMod q) :=
    gOf u * σ * (gOf u)⁻¹
  have hact1 : ∀ σ, act 1 σ = σ := fun σ => by simp [act, hg1]
  have hactmul : ∀ u v σ, act (u * v) σ = act u (act v σ) := fun u v σ => by
    simp only [act, hgmul, mul_inv_rev, mul_assoc]
  have hactw : ∀ u σ, permWeight f (act u σ) = permWeight f σ := fun u σ =>
    permWeight_conj f (gOf u) σ
  have hactNC : ∀ u, ∀ σ ∈ NonCent, act u σ ∈ NonCent := fun u σ hσ => by
    simp only [NonCent, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro hcomm
    apply hσ
    have h1 : (gOf u)⁻¹ * (act u σ * τ) * gOf u = (gOf u)⁻¹ * (τ * act u σ) * gOf u := by
      rw [hcomm]
    have hinv_τ : (gOf u)⁻¹ * τ = τ * (gOf u)⁻¹ := by
      calc (gOf u)⁻¹ * τ = (gOf u)⁻¹ * (τ * gOf u) * (gOf u)⁻¹ := by group
        _ = (gOf u)⁻¹ * (gOf u * τ) * (gOf u)⁻¹ := by rw [hg_comm_τ]
        _ = τ * (gOf u)⁻¹ := by group
    have hlhs : (gOf u)⁻¹ * (act u σ * τ) * gOf u = σ * τ := by
      dsimp only [act]
      calc (gOf u)⁻¹ * (gOf u * σ * (gOf u)⁻¹ * τ) * gOf u
          = σ * ((gOf u)⁻¹ * τ) * gOf u := by group
        _ = σ * (τ * (gOf u)⁻¹) * gOf u := by rw [hinv_τ]
        _ = σ * τ := by group
    have hrhs : (gOf u)⁻¹ * (τ * act u σ) * gOf u = τ * σ := by
      dsimp only [act]
      calc (gOf u)⁻¹ * (τ * (gOf u * σ * (gOf u)⁻¹)) * gOf u
          = ((gOf u)⁻¹ * τ) * gOf u * σ := by group
        _ = (τ * (gOf u)⁻¹) * gOf u * σ := by rw [hinv_τ]
        _ = τ * σ := by group
    rw [hlhs, hrhs] at h1
    exact h1
  have hfree : ∀ σ ∈ NonCent, ∀ u : Multiplicative (ZMod q), act u σ = σ → u = 1 := by
    intro σ hσ u hu
    simp only [NonCent, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    by_contra hu1
    have hcomm_u : gOf u * σ = σ * gOf u := by
      have := congrArg (fun x => x * gOf u) hu
      simpa [act, mul_assoc] using this
    set j : ZMod q := Multiplicative.toAdd u
    have hj0 : j ≠ 0 := by
      intro h
      apply hu1
      exact Multiplicative.toAdd.injective (by simpa [j] using h)
    have hjv_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 ((ZMod.val_eq_zero j).mp h))
    have hjv_lt : j.val < p ^ m := ZMod.val_lt j
    set e := padicValNat p j.val
    have he_lt : e < m := by
      by_contra hge
      have hge' : m ≤ e := by omega
      have hdvd_pm : p ^ m ∣ j.val := dvd_trans (pow_dvd_pow p hge') (pow_padicValNat_dvd)
      exact absurd (Nat.le_of_dvd hjv_pos hdvd_pm) (by omega)
    set w := j.val / p ^ e
    have hjv_eq : j.val = p ^ e * w := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    have hnot_pw : ¬ p ∣ w := by
      intro hpw
      have hdvd1 : p ^ (e + 1) ∣ j.val := by
        rw [hjv_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hpw
      have hle : e + 1 ≤ padicValNat p j.val :=
        (padicValNat_dvd_iff_le (by omega)).mp hdvd1
      omega
    have hcop_wq : Nat.Coprime w q :=
      (hp.coprime_iff_not_dvd.mpr hnot_pw).symm.pow_right m
    -- Pick `c : ℕ` with `c * w ≡ 1 [MOD q]` via `Nat.gcd_eq_gcd_ab` or `ZMod.unitOfCoprime`
    let u_w : (ZMod q)ˣ := ZMod.unitOfCoprime w hcop_wq
    set c : ℕ := (u_w⁻¹ : (ZMod q)ˣ).val.val
    have hcw : (c : ZMod q) * (w : ZMod q) = 1 := by
      dsimp only [c]
      rw [ZMod.natCast_zmod_val]
      have hcoe : (w : ZMod q) = (u_w : ZMod q) := rfl
      rw [hcoe]
      exact Units.inv_mul u_w
    set t : ℕ := c * p ^ (m - 1 - e)
    have htj : (t : ZMod q) * j = (M : ZMod q) := by
      have hjcast : j = ((p ^ e * w : ℕ) : ZMod q) := by
        rw [← hjv_eq, ZMod.natCast_zmod_val]
      rw [hjcast]
      dsimp only [t, M]
      push_cast
      calc (c : ZMod q) * (p : ZMod q) ^ (m - 1 - e) * ((p : ZMod q) ^ e * (w : ZMod q))
          = ((c : ZMod q) * (w : ZMod q)) * ((p : ZMod q) ^ (m - 1 - e) * (p : ZMod q) ^ e) := by ring
        _ = 1 * (p : ZMod q) ^ (m - 1 - e + e) := by rw [hcw, pow_add]
        _ = (p : ZMod q) ^ (m - 1) := by rw [one_mul, Nat.sub_add_cancel (by omega)]
    have hg_pow : gOf u ^ t = τ := by
      have hgp : ∀ k : ℕ, gOf u ^ k = Equiv.addRight ((k : ZMod q) * j) := by
        intro k
        induction k with
        | zero => ext y; simp
        | succ k ihk =>
          rw [pow_succ, ihk]
          ext y
          change y + j + (k : ZMod q) * j = y + ((k + 1 : ℕ) : ZMod q) * j
          push_cast; ring
      rw [hgp t, htj]
    have hcomm_pow : ∀ k : ℕ, gOf u ^ k * σ = σ * gOf u ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        calc gOf u ^ (k + 1) * σ = gOf u ^ k * (gOf u * σ) := by rw [pow_succ, mul_assoc]
          _ = gOf u ^ k * (σ * gOf u) := by rw [hcomm_u]
          _ = (gOf u ^ k * σ) * gOf u := by rw [mul_assoc]
          _ = (σ * gOf u ^ k) * gOf u := by rw [ihk]
          _ = σ * gOf u ^ (k + 1) := by rw [pow_succ, mul_assoc]
    have hcomm_τ := hcomm_pow t
    rw [hg_pow] at hcomm_τ
    exact hσ hcomm_τ.symm
  have hdvd_nc : p ^ r ∣ ∑ σ ∈ NonCent, permWeight f σ := by
    have h1 := card_mul_dvd_sum_of_free_action act hact1 hactmul (permWeight f) hactw NonCent
      hactNC hfree (d := p ^ (r - m)) (fun σ hσ => by
        apply dvd_permWeight_of_ne_one hd
        intro h1
        simp only [NonCent, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exact hσ (by simp [h1]))
    have hcard_mul : Fintype.card (Multiplicative (ZMod q)) * p ^ (r - m) = p ^ r := by
      rw [Fintype.card_multiplicative, ZMod.card]
      dsimp only [q]
      rw [← pow_add, Nat.add_sub_of_le hmr]
    rwa [hcard_mul] at h1
  -- Step B: `∑ σ ∈ Cent, permWeight f σ = S_nat (T p f) M` via `e_split : Fin M × ZMod p ≃ ZMod q`.
  let e_split : Fin M × ZMod p ≃ ZMod q :=
    { toFun := fun pair => ((pair.1.val + pair.2.val * M : ℕ) : ZMod q)
      invFun := fun y => (⟨y.val % M, Nat.mod_lt _ hM_pos⟩, ((y.val / M : ℕ) : ZMod p))
      left_inv := fun ⟨i, x⟩ => by
        have hx : x.val < p := ZMod.val_lt x
        have hi : i.val < M := i.isLt
        have hlt : i.val + x.val * M < q := by nlinarith
        have hval : ((i.val + x.val * M : ℕ) : ZMod q).val = i.val + x.val * M :=
          ZMod.val_natCast_of_lt hlt
        ext
        · dsimp only
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        · dsimp only
          rw [hval, add_comm, mul_comm x.val M, Nat.mul_add_div hM_pos,
              Nat.div_eq_of_lt hi, add_zero, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        have hy : y.val < q := ZMod.val_lt y
        have hdiv : y.val / M < p := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hq_eq]; exact hy)
        dsimp only
        rw [ZMod.val_natCast_of_lt hdiv, mul_comm (y.val / M) M, add_comm,
            Nat.div_add_mod, ZMod.natCast_zmod_val] }
  let τ' : Perm (Fin M × ZMod p) := liftPerm 1 (fun _ => (1 : ZMod p))
  have hτ_conj : e_split.permCongr τ' = τ := by
    ext y
    obtain ⟨⟨i, x⟩, rfl⟩ := e_split.surjective y
    rw [Equiv.permCongr_apply, e_split.symm_apply_apply]
    change (((i.val + (x + 1).val * M : ℕ) : ZMod q)) =
      ((i.val + x.val * M : ℕ) : ZMod q) + (M : ZMod q)
    have hx : x.val < p := ZMod.val_lt x
    by_cases hxp : x.val + 1 < p
    · have hv : (x + 1).val = x.val + 1 := by
        have : (x + 1 : ZMod p) = ((x.val + 1 : ℕ) : ZMod p) := by push_cast; simp
        rw [this, ZMod.val_natCast_of_lt hxp]
      rw [hv]; push_cast; ring
    · have hxeq : x.val + 1 = p := by omega
      have hv : (x + 1).val = 0 := by
        have : (x + 1 : ZMod p) = 0 := by
          calc x + 1 = ((x.val + 1 : ℕ) : ZMod p) := by push_cast; simp
            _ = (p : ZMod p) := by rw [hxeq]
            _ = 0 := ZMod.natCast_self p
        rw [this, ZMod.val_zero]
      rw [hv]
      have hq0 : ((p * M : ℕ) : ZMod q) = 0 := by rw [← hq_eq, ZMod.natCast_self]
      have hxm : ((x.val * M : ℕ) : ZMod q) + (M : ZMod q) = 0 := by
        calc ((x.val * M : ℕ) : ZMod q) + (M : ZMod q)
            = (((x.val + 1) * M : ℕ) : ZMod q) := by push_cast; ring
          _ = ((p * M : ℕ) : ZMod q) := by rw [hxeq]
          _ = 0 := hq0
      push_cast at hxm ⊢
      linear_combination -hxm
  have hCent : ∑ σ ∈ Cent, permWeight f σ = S_nat (T p f) M := by
    unfold S_nat S_type
    have hsum_lift : ∑ π : Perm (Fin M), permWeight (T p f) π =
        ∑ pair : Perm (Fin M) × (Fin M → ZMod p), permWeight f (liftPerm pair.1 pair.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      exact (sum_liftPerm_eq f M (Fin M) (Fintype.card_fin M) π).symm
    rw [hsum_lift]
    symm
    refine Finset.sum_bij (fun pair _ => e_split.permCongr (liftPerm pair.1 pair.2)) ?_ ?_ ?_ ?_
    · intro pair _
      simp only [Cent, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hτ_conj, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul]
      congr 1
      ext ⟨i, x⟩
      · rfl
      · change (x + 1) + pair.2 i = (x + pair.2 i) + 1; ring
    · intro p₁ _ p₂ _ heq
      have h1 : liftPerm p₁.1 p₁.2 = liftPerm p₂.1 p₂.2 := e_split.permCongr.injective heq
      apply Prod.ext
      · ext i
        have := congrArg (fun σ => (σ (i, (0 : ZMod p))).1) h1
        simpa [liftPerm] using congrArg Fin.val this
      · ext i
        have := congrArg (fun σ => (σ (i, (0 : ZMod p))).2) h1
        simpa [liftPerm] using this
    · intro σ hσ
      simp only [Cent, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      set σ' : Perm (Fin M × ZMod p) := e_split.symm.permCongr σ
      have hσ'_eq : e_split.permCongr σ' = σ := by
        dsimp only [σ']
        ext y; simp [Equiv.permCongr_apply]
      have hcomm' : σ' * τ' = τ' * σ' := by
        apply e_split.permCongr.injective
        rw [Equiv.permCongr_mul, Equiv.permCongr_mul, hσ'_eq, hτ_conj, hσ]
      have hstep : ∀ (i : Fin M) (k : ℕ),
          σ' (i, (k : ZMod p)) = ((σ' (i, 0)).1, (σ' (i, 0)).2 + (k : ZMod p)) := by
        intro i k
        induction k with
        | zero => simp
        | succ k ihk =>
          have h1 : σ' (τ' (i, (k : ZMod p))) = τ' (σ' (i, (k : ZMod p))) := by
            have := congrArg (fun ρ => ρ (i, (k : ZMod p))) hcomm'
            simpa [Perm.mul_apply] using this
          have hτ_in : τ' (i, (k : ZMod p)) = (i, ((k + 1 : ℕ) : ZMod p)) := by
            ext
            · rfl
            · simp [τ', liftPerm]
          rw [hτ_in, ihk] at h1
          rw [h1]
          ext
          · rfl
          · simp [τ', liftPerm, add_assoc]
      have hform : ∀ (i : Fin M) (x : ZMod p),
          σ' (i, x) = ((σ' (i, 0)).1, x + (σ' (i, 0)).2) := fun i x => by
        have h1 := hstep i x.val
        rw [ZMod.natCast_zmod_val] at h1
        rw [h1, add_comm]
      let π_fun : Fin M → Fin M := fun i => (σ' (i, 0)).1
      let b : Fin M → ZMod p := fun i => (σ' (i, 0)).2
      have hπ_inj : Function.Injective π_fun := fun i₁ i₂ heq => by
        have h1 : σ' (i₁, b i₂ - b i₁) = σ' (i₂, 0) := by
          rw [hform, hform]
          apply Prod.ext
          · exact heq
          · dsimp only [b]; ring
        exact congrArg Prod.fst (σ'.injective h1)
      let π : Perm (Fin M) := Equiv.ofBijective π_fun ((Finite.injective_iff_bijective).mp hπ_inj)
      refine ⟨(π, b), Finset.mem_univ _, ?_⟩
      rw [← hσ'_eq]
      congr 1
      ext ⟨i, x⟩
      · exact congrArg Fin.val (congrArg Prod.fst (hform i x)).symm
      · exact (congrArg Prod.snd (hform i x)).symm
    · intro pair _
      exact (permWeight_permCongr f e_split _).symm
  rw [hCent]
  have hmod : S_nat (T p f) M + ∑ σ ∈ NonCent, permWeight f σ ≡ S_nat (T p f) M + 0 [MOD p ^ r] :=
    Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hdvd_nc)
  simpa using hmod

/-! ### Part 5: Iterated collapse and exact evaluation of `(T p)^[r] divCount 1 mod p^r` -/

private lemma T_iter_dvd_of_ge_two {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℕ) (k : ℕ) :
    ∀ L, 2 ≤ L → p ^ k ∣ (T p)^[k] f L := by
  induction k with
  | zero => intro L _; simp
  | succ k ih =>
    intro L hL
    rw [Function.iterate_succ_apply']
    dsimp only [T]
    have h1 : p ^ 1 ∣ p ^ (L - 1) := pow_dvd_pow p (by omega)
    have h2 : p ^ k ∣ ((T p)^[k] f L) ^ p + (p - 1) * (T p)^[k] f (p * L) := by
      apply dvd_add
      · exact dvd_trans (ih L hL) (dvd_pow_self _ (by omega))
      · exact dvd_mul_of_dvd_right (ih (p * L) (by nlinarith)) _
    have hmul := mul_dvd_mul h1 h2
    rwa [← pow_add, show 1 + k = k + 1 by omega] at hmul

private lemma S_nat_prime_pow_modEq {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (r : ℕ) :
    S_nat f (p ^ r) ≡ (T p)^[r] f 1 [MOD p ^ r] := by
  have hgen : ∀ k, k ≤ r → S_nat f (p ^ r) ≡ S_nat ((T p)^[k] f) (p ^ (r - k)) [MOD p ^ r] := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.ModEq]
    | succ k ih =>
      intro hkr
      have hstep := wreath_collapse_step hp ((T p)^[k] f) (m := r - k) (r := r) (by omega) (by omega)
        (fun L hL => by
          rw [show r - (r - k) = k by omega]
          exact T_iter_dvd_of_ge_two hp.one_le f k L hL)
      rw [show r - k - 1 = r - (k + 1) by omega, ← Function.iterate_succ_apply' (T p) k f] at hstep
      exact (ih (by omega)).trans hstep
  have hfinal := hgen r le_rfl
  rw [Nat.sub_self, pow_zero] at hfinal
  have hS1 : S_nat ((T p)^[r] f) 1 = (T p)^[r] f 1 := by
    have : S_nat ((T p)^[r] f) 1 = permWeight ((T p)^[r] f) (1 : Perm (Fin 1)) := by
      unfold S_nat S_type
      have huniq : (Finset.univ : Finset (Perm (Fin 1))) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [huniq, Finset.sum_singleton]
    rw [this, permWeight_one, Fintype.card_fin, pow_one]
  rwa [hS1] at hfinal

/-- Lifting lemma in `ℤ`: for prime `p`, `1 ≤ k`, `a ≡ b [ZMOD p^k]` implies `a^p ≡ b^p [ZMOD p^(k+1)]`. -/
private lemma int_pow_prime_lift {p : ℕ} (_hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {a b : ℤ}
    (h : a ≡ b [ZMOD (p ^ k : ℤ)]) :
    a ^ p ≡ b ^ p [ZMOD (p ^ (k + 1) : ℤ)] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  have ha : a = b + (p ^ k : ℤ) * t := by linarith
  have hexp : (b + (p ^ k : ℤ) * t) ^ p =
      b ^ p + ∑ m ∈ Finset.Icc 1 p, ((p ^ k : ℤ) * t) ^ m * b ^ (p - m) * (p.choose m : ℤ) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [show m - 1 + 1 = m by omega]
  have hdvd : ((p : ℤ) ^ (k + 1)) ∣ (b + (p ^ k : ℤ) * t) ^ p - b ^ p := by
    rw [hexp, add_sub_cancel_left]
    refine Finset.dvd_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    by_cases hm1 : m = 1
    · subst hm1
      simp only [pow_one, Nat.choose_one_right]
      refine ⟨t * b ^ (p - 1), ?_⟩
      rw [pow_succ]; ring
    · have hm2 : 2 ≤ m := by omega
      have hpow_dvd : ((p : ℤ) ^ (k + 1)) ∣ ((p : ℤ) ^ k) ^ m := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by nlinarith)
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow_dvd _) _) _
  rw [ha]
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

private lemma divCount_one : divCount 1 = 1 := by decide

private lemma divCount_prime {p : ℕ} (hp : p.Prime) : divCount p = 2 := by
  rw [divCount, hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma T_iter_odd_prime_pow_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ∀ e, 1 ≤ e → p ^ (2 * k) ∣ (T p)^[k] divCount (p ^ e) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction k with
  | zero => intro e _; simp
  | succ k ih =>
    intro e he
    rw [Function.iterate_succ_apply']
    dsimp only [T]
    have hpe : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have h1 : p ^ 2 ∣ p ^ (p ^ e - 1) := pow_dvd_pow p (by omega)
    have h2 : p ^ (2 * k) ∣ ((T p)^[k] divCount (p ^ e)) ^ p +
        (p - 1) * (T p)^[k] divCount (p * p ^ e) := by
      apply dvd_add
      · exact dvd_trans (ih e he) (dvd_pow_self _ hp.ne_zero)
      · rw [← pow_succ']
        exact dvd_mul_of_dvd_right (ih (e + 1) (by omega)) _
    have hmul := mul_dvd_mul h1 h2
    rwa [← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega] at hmul

private lemma T_iter_odd_prime_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r : ℕ} (hr : 1 ≤ r) :
    ((T p)^[r] divCount 1 : ℤ) ≡ -1 [ZMOD (p ^ r : ℤ)] := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      rw [Nat.zero_add]
      simp only [Function.iterate_one, T, Nat.sub_self, pow_zero, one_mul, mul_one,
        divCount_one, one_pow, divCount_prime hp, pow_one]
      have h1 : ((1 + (p - 1) * 2 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by
        have := hp.two_le; omega
      rw [h1]
      exact (Int.modEq_iff_dvd.mpr ⟨-2, by ring⟩)
    | succ r' =>
      have hr' : 1 ≤ r' + 1 := Nat.succ_pos r'
      have hih := ih hr'
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
      have hpow_lift : (((T p)^[r' + 1] divCount 1 : ℤ)) ^ p ≡ (-1 : ℤ) ^ p [ZMOD ((p : ℤ) ^ (r' + 2))] :=
        int_pow_prime_lift hp hr' hih
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have hneg1 : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow hodd
      rw [hneg1] at hpow_lift
      have hdvd_p : p ^ (r' + 2) ∣ (T p)^[r' + 1] divCount p := by
        have h2 := T_iter_odd_prime_pow_dvd hp hp2 (r' + 1) 1 le_rfl
        rw [pow_one] at h2
        exact dvd_trans (pow_dvd_pow p (by omega : r' + 2 ≤ 2 * (r' + 1))) h2
      have hdvd_z : ((p : ℤ) ^ (r' + 2)) ∣ ((p - 1 : ℕ) : ℤ) * ((T p)^[r' + 1] divCount p : ℤ) := by
        exact dvd_mul_of_dvd_right (by exact_mod_cast hdvd_p) _
      have hsum := hpow_lift.add (Int.modEq_zero_iff_dvd.mpr hdvd_z)
      rw [add_zero] at hsum
      exact hsum

private lemma T_iter_two_ge2_dvd (k : ℕ) :
    ∀ e, 2 ≤ e → 2 ^ (3 * k) ∣ (T 2)^[k] divCount (2 ^ e) := by
  induction k with
  | zero => intro e _; simp
  | succ k ih =>
    intro e he
    rw [Function.iterate_succ_apply']
    dsimp only [T]
    have h2e : 4 ≤ 2 ^ e := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)
    have h1 : 2 ^ 3 ∣ 2 ^ (2 ^ e - 1) := pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (3 * k) ∣ ((T 2)^[k] divCount (2 ^ e)) ^ 2 +
        (2 - 1) * (T 2)^[k] divCount (2 * 2 ^ e) := by
      apply dvd_add
      · exact dvd_trans (ih e he) (dvd_pow_self _ (by norm_num))
      · rw [← pow_succ']
        exact dvd_mul_of_dvd_right (ih (e + 1) (by omega)) _
    have hmul := mul_dvd_mul h1 h2
    rwa [← pow_add, show 3 + 3 * k = 3 * (k + 1) by omega] at hmul

private lemma T2_vals :
    (T 2)^[1] divCount 1 = 3 ∧
    (T 2)^[1] divCount 2 = 14 ∧
    (T 2)^[1] divCount 4 = 104 ∧
    (T 2)^[2] divCount 1 = 23 ∧
    (T 2)^[2] divCount 2 = 600 ∧
    (T 2)^[3] divCount 1 = 1129 := by
  have hd1 : divCount 1 = 1 := by decide
  have hd2 : divCount 2 = 2 := by decide
  have hd4 : divCount 4 = 3 := by decide
  have hd8 : divCount 8 = 4 := by decide
  have h11 : (T 2)^[1] divCount 1 = 3 := by
    simp only [Function.iterate_one, T, hd1, hd2]; norm_num
  have h12 : (T 2)^[1] divCount 2 = 14 := by
    simp only [Function.iterate_one, T, hd2, hd4]; norm_num
  have h14 : (T 2)^[1] divCount 4 = 104 := by
    simp only [Function.iterate_one, T, hd4, hd8]; norm_num
  have h21 : (T 2)^[2] divCount 1 = 23 := by
    rw [Function.iterate_succ_apply']; dsimp only [T]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, h11, h12]; norm_num
  have h22 : (T 2)^[2] divCount 2 = 600 := by
    rw [Function.iterate_succ_apply']; dsimp only [T]
    simp only [show 2 - 1 = 1 by rfl, pow_one, show 2 * 2 = 4 by rfl, h12, h14]; norm_num
  have h31 : (T 2)^[3] divCount 1 = 1129 := by
    rw [Function.iterate_succ_apply']; dsimp only [T]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, h21, h22]; norm_num
  exact ⟨h11, h12, h14, h21, h22, h31⟩

private lemma T_iter_two_at_two_dvd :
    ∀ k, 2 ≤ k → 2 ^ (k + 1) ∣ (T 2)^[k] divCount 2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [T2_vals.2.2.2.2.1]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      have h2_1 : 2 ^ 1 ∣ 2 ^ (2 - 1) := by norm_num
      have hsq : 2 ^ (k + 1) ∣ ((T 2)^[k] divCount 2) ^ 2 :=
        dvd_trans hih (dvd_pow_self _ (by norm_num))
      have h4 : 2 ^ (k + 1) ∣ (2 - 1) * (T 2)^[k] divCount (2 * 2) := by
        have h3k := T_iter_two_ge2_dvd k 2 le_rfl
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 (by omega : k + 1 ≤ 3 * k)) h3k) _
      have hmul := mul_dvd_mul h2_1 (dvd_add hsq h4)
      rwa [← pow_add, show 1 + (k + 1) = k + 1 + 1 by omega] at hmul

private lemma T_iter_two_modEq_ge3 :
    ∀ r, 3 ≤ r → ((T 2)^[r] divCount 1 : ℤ) ≡ 1 [ZMOD (2 ^ r : ℤ)] := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r = 2
    · subst hr2
      rw [T2_vals.2.2.2.2.2]
      exact Int.modEq_iff_dvd.mpr ⟨-141, by norm_num⟩
    · have hr3 : 3 ≤ r := by omega
      have hih := ih hr3
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
      have hpow_lift : (((T 2)^[r] divCount 1 : ℤ)) ^ 2 ≡ (1 : ℤ) ^ 2 [ZMOD ((2 : ℤ) ^ (r + 1))] :=
        int_pow_prime_lift Nat.prime_two (by omega) hih
      rw [one_pow] at hpow_lift
      have hdvd_2 : 2 ^ (r + 1) ∣ (T 2)^[r] divCount 2 := T_iter_two_at_two_dvd r (by omega)
      have hdvd_z : ((2 : ℤ) ^ (r + 1)) ∣ ((2 - 1 : ℕ) : ℤ) * ((T 2)^[r] divCount 2 : ℤ) :=
        dvd_mul_of_dvd_right (by exact_mod_cast hdvd_2) _
      have hsum := hpow_lift.add (Int.modEq_zero_iff_dvd.mpr hdvd_z)
      rw [add_zero] at hsum
      exact hsum

/-! ### Part 6: Prime-power CRT assembly and final theorem -/

private lemma int_dvd_of_prime_pow_dvd {k : ℕ} (hk : 1 ≤ k) {x : ℤ}
    (h : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ k → ¬ p ^ (r + 1) ∣ k → ((p ^ r : ℕ) : ℤ) ∣ x) :
    (k : ℤ) ∣ x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      set r := padicValNat p k
      have : Fact p.Prime := ⟨hp⟩
      have hr1 : 1 ≤ r := one_le_padicValNat_of_dvd (by omega) hpk
      have hpr_dvd : p ^ r ∣ k := pow_padicValNat_dvd
      have hpr1_ndvd : ¬ p ^ (r + 1) ∣ k := by
        intro hd
        have hle := (padicValNat_dvd_iff_le (by omega)).mp hd
        omega
      set m := k / p ^ r
      have hkm : p ^ r * m = k := Nat.mul_div_cancel' hpr_dvd
      have hm_pos : 1 ≤ m := by
        have hne : m ≠ 0 := by
          intro hm0
          rw [hm0, mul_zero] at hkm
          omega
        exact Nat.pos_of_ne_zero hne
      have hnot_pm : ¬ p ∣ m := by
        intro hpm
        apply hpr1_ndvd
        rw [← hkm, pow_succ]
        exact mul_dvd_mul_left (p ^ r) hpm
      have hcop : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hnot_pm).pow_left r
      have hm_lt : m < k := by
        have hpr2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have h1 : ((p ^ r : ℕ) : ℤ) ∣ x := h p r hp hr1 hpr_dvd hpr1_ndvd
      have h2 : (m : ℤ) ∣ x := ih m hm_lt hm_pos (fun q s hq hs hqs hqs1 => by
        have hqne : q ≠ p := by
          intro heq; subst heq
          exact hnot_pm (dvd_trans (dvd_pow_self p (by omega)) hqs)
        have hcop_qp : Nat.Coprime (q ^ (s + 1)) (p ^ r) :=
          ((Nat.coprime_primes hq hp).mpr hqne).pow (s + 1) r
        refine h q s hq hs (dvd_trans hqs ⟨p ^ r, by rw [mul_comm, hkm]⟩) ?_
        intro hd
        rw [← hkm] at hd
        exact hqs1 (hcop_qp.dvd_of_dvd_mul_left hd))
      have hcop_z : IsCoprime ((p ^ r : ℕ) : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hmul : ((p ^ r : ℕ) : ℤ) * (m : ℤ) ∣ x := hcop_z.mul_dvd h1 h2
      rwa [← Nat.cast_mul, hkm] at hmul

private lemma S_nat_modEq_at_prime_pow (n k p r : ℕ) (hp : p.Prime)
    (hdvd : p ^ r ∣ k) :
    (S_nat divCount (n + k) : ℤ) ≡
      (S_nat divCount n : ℤ) * ((T p)^[r] divCount 1 : ℤ) ^ (k / p ^ r) [ZMOD ((p ^ r : ℕ) : ℤ)] := by
  set m := k / p ^ r
  have hkm : k = m * p ^ r := by rw [mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
  have hq : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have h1 : S_nat divCount (n + k) ≡ S_nat divCount n * S_nat divCount (p ^ r) ^ m [MOD p ^ r] := by
    rw [hkm]
    exact S_nat_add_mul_modEq divCount n (p ^ r) m hq
  have h2 : S_nat divCount (p ^ r) ≡ (T p)^[r] divCount 1 [MOD p ^ r] :=
    S_nat_prime_pow_modEq hp divCount r
  have h3 : S_nat divCount (n + k) ≡ S_nat divCount n * ((T p)^[r] divCount 1) ^ m [MOD p ^ r] :=
    h1.trans ((h2.pow m).mul_left _)
  exact_mod_cast Int.natCast_modEq_iff.mpr h3

private lemma rat_dvd_of_int_dvd (k : ℕ) {x : ℤ} (h : (k : ℤ) ∣ x) :
    ∃ z : ℤ, (x : ℚ) = (k : ℚ) * (z : ℚ) := by
  rcases h with ⟨z, hz⟩
  exact ⟨z, by exact_mod_cast hz⟩

end OeisA028342Proof

open OeisA028342Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a028342.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: odd `k ≥ 1` → `k ∣ a (n + k) + a n`
    intro k hk hodd n
    rw [a_eq_S_nat, a_eq_S_nat]
    suffices hdvd : (k : ℤ) ∣ (S_nat divCount (n + k) : ℤ) + (S_nat divCount n : ℤ) by
      obtain ⟨z, hz⟩ := rat_dvd_of_int_dvd k hdvd
      exact ⟨z, by exact_mod_cast hz⟩
    refine int_dvd_of_prime_pow_dvd hk fun p r hp hr hpr _ => ?_
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega)) hpr
      omega
    have hm_odd : Odd (k / p ^ r) := by
      have hkm : p ^ r * (k / p ^ r) = k := Nat.mul_div_cancel' hpr
      have hkod : Odd k := Nat.odd_iff.mpr hodd
      rw [← hkm] at hkod
      exact (Nat.odd_mul.mp hkod).2
    have h1 := S_nat_modEq_at_prime_pow n k p r hp hpr
    have h2 : ((T p)^[r] divCount 1 : ℤ) ≡ -1 [ZMOD ((p ^ r : ℕ) : ℤ)] := by
      simpa using T_iter_odd_prime_modEq hp hp2 hr
    have h3 : (S_nat divCount (n + k) : ℤ) ≡ (S_nat divCount n : ℤ) * (-1 : ℤ) ^ (k / p ^ r)
        [ZMOD ((p ^ r : ℕ) : ℤ)] := h1.trans ((h2.pow _).mul_left _)
    rw [Odd.neg_one_pow hm_odd, mul_neg_one] at h3
    have h4 := h3.add_right (S_nat divCount n : ℤ)
    rw [neg_add_cancel] at h4
    exact Int.modEq_zero_iff_dvd.mp h4
  · -- Part 2: `k ≥ 1`, `k % 8 ∈ {0, 2, 6}` → `k ∣ a (n + k) - a n`
    intro k hk hmod8 n
    rw [a_eq_S_nat, a_eq_S_nat]
    suffices hdvd : (k : ℤ) ∣ (S_nat divCount (n + k) : ℤ) - (S_nat divCount n : ℤ) by
      obtain ⟨z, hz⟩ := rat_dvd_of_int_dvd k hdvd
      exact ⟨z, by exact_mod_cast hz⟩
    refine int_dvd_of_prime_pow_dvd hk fun p r hp hr hpr hpr1 => ?_
    have h1 := S_nat_modEq_at_prime_pow n k p r hp hpr
    by_cases hp2 : p = 2
    · subst hp2
      have h2r : ((T 2)^[r] divCount 1 : ℤ) ≡ 1 [ZMOD ((2 ^ r : ℕ) : ℤ)] := by
        by_cases hr1 : r = 1
        · subst hr1
          rw [T2_vals.1]
          exact Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩
        · by_cases hr2 : r = 2
          · subst hr2
            -- Impossible since `k % 8 ∈ {0, 2, 6}` cannot have `2^2 ∣ k` and `¬ 2^3 ∣ k`!
            exfalso
            have h4 : 4 ∣ k := by simpa using hpr
            have h8 : ¬ 8 ∣ k := by simpa using hpr1
            omega
          · simpa using T_iter_two_modEq_ge3 r (by omega)
      have h3 : (S_nat divCount (n + k) : ℤ) ≡ (S_nat divCount n : ℤ) * 1 ^ (k / 2 ^ r)
          [ZMOD ((2 ^ r : ℕ) : ℤ)] := h1.trans ((h2r.pow _).mul_left _)
      rw [one_pow, mul_one] at h3
      exact Int.modEq_iff_dvd.mp h3.symm
    · have hm_even : Even (k / p ^ r) := by
        have hkm : p ^ r * (k / p ^ r) = k := Nat.mul_div_cancel' hpr
        have hk_ev : Even k := Nat.even_iff.mpr (by omega)
        have hpr_odd : Odd (p ^ r) := (hp.odd_of_ne_two hp2).pow
        rw [← hkm] at hk_ev
        rcases Nat.even_mul.mp hk_ev with h | h
        · exact absurd h (Nat.not_even_iff_odd.mpr hpr_odd)
        · exact h
      have h2 : ((T p)^[r] divCount 1 : ℤ) ≡ -1 [ZMOD ((p ^ r : ℕ) : ℤ)] := by
        simpa using T_iter_odd_prime_modEq hp hp2 hr
      have h3 : (S_nat divCount (n + k) : ℤ) ≡ (S_nat divCount n : ℤ) * (-1 : ℤ) ^ (k / p ^ r)
          [ZMOD ((p ^ r : ℕ) : ℤ)] := h1.trans ((h2.pow _).mul_left _)
      rw [Even.neg_one_pow hm_even, mul_one] at h3
      exact Int.modEq_iff_dvd.mp h3.symm
  · -- Part 3: `k % 8 = 4` → `k ∣ 2 * (a (n + k) - a n)`
    intro k hmod8 n
    have hk : 1 ≤ k := by omega
    rw [a_eq_S_nat, a_eq_S_nat]
    suffices hdvd : (k : ℤ) ∣ 2 * ((S_nat divCount (n + k) : ℤ) - (S_nat divCount n : ℤ)) by
      obtain ⟨z, hz⟩ := rat_dvd_of_int_dvd k hdvd
      exact ⟨z, by exact_mod_cast hz⟩
    refine int_dvd_of_prime_pow_dvd hk fun p r hp hr hpr hpr1 => ?_
    have h1 := S_nat_modEq_at_prime_pow n k p r hp hpr
    by_cases hp2 : p = 2
    · subst hp2
      have hr2 : r = 2 := by
        have h4 : 4 ∣ k := by omega
        have h8 : ¬ 8 ∣ k := by omega
        by_contra hne
        by_cases hlt : r < 2
        · have hr1 : r = 1 := by omega
          subst hr1; exact hpr1 h4
        · have hge : 3 ≤ r := by omega
          exact h8 (dvd_trans (pow_dvd_pow 2 hge) hpr)
      subst hr2
      have h22 : ((T 2)^[2] divCount 1 : ℤ) ≡ -1 [ZMOD ((2 ^ 2 : ℕ) : ℤ)] := by
        rw [T2_vals.2.2.2.1]
        exact Int.modEq_iff_dvd.mpr ⟨-6, by norm_num⟩
      have h3 := h1.trans ((h22.pow _).mul_left _)
      rcases neg_one_pow_eq_or ℤ (k / 2 ^ 2) with hpos | hneg
      · rw [hpos, mul_one] at h3
        exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h3.symm) 2
      · rw [hneg, mul_neg_one] at h3
        have h4 : (S_nat divCount (n + k) : ℤ) - (S_nat divCount n : ℤ) ≡
            -2 * (S_nat divCount n : ℤ) [ZMOD ((2 ^ 2 : ℕ) : ℤ)] := by
          have := h3.sub_right (S_nat divCount n : ℤ)
          simpa [show -(S_nat divCount n : ℤ) - (S_nat divCount n : ℤ) =
            -2 * (S_nat divCount n : ℤ) by ring] using this
        have h5 := h4.mul_left 2
        have hzero : 2 * (-2 * (S_nat divCount n : ℤ)) ≡ 0 [ZMOD ((2 ^ 2 : ℕ) : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr ⟨-(S_nat divCount n : ℤ), by norm_num; ring⟩
        exact Int.modEq_zero_iff_dvd.mp (h5.trans hzero)
    · have hm_even : Even (k / p ^ r) := by
        have hkm : p ^ r * (k / p ^ r) = k := Nat.mul_div_cancel' hpr
        have hk_ev : Even k := Nat.even_iff.mpr (by omega)
        have hpr_odd : Odd (p ^ r) := (hp.odd_of_ne_two hp2).pow
        rw [← hkm] at hk_ev
        rcases Nat.even_mul.mp hk_ev with h | h
        · exact absurd h (Nat.not_even_iff_odd.mpr hpr_odd)
        · exact h
      have h2 : ((T p)^[r] divCount 1 : ℤ) ≡ -1 [ZMOD ((p ^ r : ℕ) : ℤ)] := by
        simpa using T_iter_odd_prime_modEq hp hp2 hr
      have h3 : (S_nat divCount (n + k) : ℤ) ≡ (S_nat divCount n : ℤ) * (-1 : ℤ) ^ (k / p ^ r)
          [ZMOD ((p ^ r : ℕ) : ℤ)] := h1.trans ((h2.pow _).mul_left _)
      rw [Even.neg_one_pow hm_even, mul_one] at h3
      exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h3.symm) 2
