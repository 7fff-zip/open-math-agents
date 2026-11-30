import OMAReductions.R_arxiv_2302_05784_R1
import Mathlib

/-!
# Nilpotent case of the edge-count conjecture for cyclic subgroup graphs

Proof of step H1 of reduction arxiv-2302.05784.R1: a finite nilpotent group `G` of order `n`
has at least as many edges in its cyclic subgroup graph as the cyclic group of order `n`
(Theorem 1.1 of arXiv:2302.05784; the parity hypothesis is not needed).

Outline (all proved below, nothing assumed):
* `edge_eq`: inside a cyclic subgroup, subgroups are determined by their order and exist for
  every divisor, so the edges `K < H` are the pairs (cyclic `H`, prime `p` dividing `|H|`).
  Write `cc G` for the number of cyclic subgroups and `ee G` for the number of such pairs.
* `cc_prod`, `ee_prod`: for finite groups of coprime orders every subgroup of `A × B` is a
  product, so `cc (A × B) = cc A * cc B` and `ee (A × B) = ee A * cc B + cc A * ee B`.
* `split`: a finite nilpotent group is `P × Q` with `P` its Sylow `p`-subgroup and `Q` normal
  of coprime order (the kernel of the projection from Mathlib's Sylow product decomposition).
* `ee_add_one_pgroup`, `cc_pgroup_ge`, `cc_cyclic_le`: for a `p`-group `ee = cc - 1`; a group of
  order `p^k` has at least `k + 1` cyclic subgroups (induction through the quotient by a
  central subgroup of order `p`), and a cyclic one has at most `k + 1`.
* `main_ineq`: strong induction on `n`, comparing `G` with any cyclic group of the same order.
-/

namespace Sol2302
open Subgroup

/-- In a finite cyclic group, a subgroup whose order divides that of another is contained in it. -/
theorem cyc_le_of_dvd {α : Type*} [Group α] [Finite α] [IsCyclic α] (L M : Subgroup α)
    (h : Nat.card L ∣ Nat.card M) : L ≤ M := by
  classical
  have := Fintype.ofFinite α
  intro x hx
  have hM0 : 0 < Nat.card M := Nat.card_pos
  have hxM : x ^ Nat.card M = 1 := by
    obtain ⟨k, hk⟩ := h
    have : x ^ Nat.card L = 1 := by
      have h1 := congrArg Subtype.val (pow_card_eq_one' (G := L) (x := ⟨x, hx⟩))
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using h1
    rw [hk, pow_mul, this, one_pow]
  -- the set of solutions of y ^ |M| = 1 has at most |M| elements and contains M
  set S : Finset α := Finset.univ.filter (fun y => y ^ Nat.card M = 1) with hS
  have hSle : S.card ≤ Nat.card M := IsCyclic.card_pow_eq_one_le hM0
  have hMS : (M : Set α).toFinset ⊆ S := by
    intro y hy
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hy
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := congrArg Subtype.val (pow_card_eq_one' (G := M) (x := ⟨y, hy⟩))
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using h1
  have hcardM : (M : Set α).toFinset.card = Nat.card M := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have heq : (M : Set α).toFinset = S :=
    Finset.eq_of_subset_of_card_le hMS (by rw [hcardM]; exact hSle)
  have hxS : x ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxM
  rw [← heq] at hxS
  simpa using hxS


section glev
variable {G : Type*} [Group G]

theorem card_subgroupOf_of_le {L H : Subgroup G} (h : L ≤ H) :
    Nat.card (L.subgroupOf H) = Nat.card L :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

theorem le_of_card_dvd {H L M : Subgroup G} [Finite H] (hH : IsCyclic H) (hL : L ≤ H) (hM : M ≤ H)
    (h : Nat.card L ∣ Nat.card M) : L ≤ M := by
  have := cyc_le_of_dvd (α := H) (L.subgroupOf H) (M.subgroupOf H)
    (by rw [card_subgroupOf_of_le hL, card_subgroupOf_of_le hM]; exact h)
  intro x hx
  have hx' : (⟨x, hL hx⟩ : H) ∈ L.subgroupOf H := by simpa [Subgroup.mem_subgroupOf] using hx
  have := this hx'
  simpa [Subgroup.mem_subgroupOf] using this

theorem eq_of_card_eq {H L M : Subgroup G} [Finite H] (hH : IsCyclic H) (hL : L ≤ H) (hM : M ≤ H)
    (h : Nat.card L = Nat.card M) : L = M :=
  le_antisymm (le_of_card_dvd hH hL hM (h ▸ dvd_rfl)) (le_of_card_dvd hH hM hL (h ▸ dvd_rfl))

theorem exists_le_card {H : Subgroup G} [Finite H] (hH : IsCyclic H) {d : ℕ}
    (hd : d ∣ Nat.card H) : ∃ L : Subgroup G, L ≤ H ∧ Nat.card L = d := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).mp hH
  rw [Nat.card_zpowers] at hd
  have hn : orderOf g ≠ 0 := by
    have : 0 < Nat.card (zpowers g) := Nat.card_pos
    rw [Nat.card_zpowers] at this; omega
  obtain ⟨e, he⟩ := hd
  have he0 : e ≠ 0 := by rintro rfl; apply hn; rw [he, mul_zero]
  refine ⟨zpowers (g ^ e), ?_, ?_⟩
  · rw [Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd he0 ⟨d, by rw [he]; ring⟩, he]
    have hd0 : 0 < e := Nat.pos_of_ne_zero he0
    exact Nat.mul_div_cancel _ hd0

theorem isCyclic_of_le' {H L : Subgroup G} (hH : IsCyclic H) (hL : L ≤ H) : IsCyclic L :=
  Subgroup.isCyclic_of_le hL

theorem card_lt_of_lt {L H : Subgroup G} [Finite H] (h : L < H) : Nat.card L < Nat.card H := by
  rcases lt_or_eq_of_le (Subgroup.card_le_of_le h.le) with h' | h'
  · exact h'
  · exact absurd (Subgroup.eq_of_le_of_card_ge h.le h'.ge) h.ne

end glev

noncomputable def cc (G : Type) [Group G] : ℕ := Set.ncard {H : Subgroup G | IsCyclic H}

noncomputable def ee (G : Type) [Group G] : ℕ :=
  Set.ncard {x : Subgroup G × ℕ | IsCyclic x.1 ∧ x.2.Prime ∧ x.2 ∣ Nat.card x.1}

theorem cc_congr {G G' : Type} [Group G] [Group G'] (e : G ≃* G') : cc G = cc G' := by
  unfold cc
  apply Set.ncard_congr (fun H _ => H.map (e : G →* G'))
  · intro H hH
    simp only [Set.mem_ofPred_eq] at *
    exact (MulEquiv.isCyclic (H.equivMapOfInjective _ e.injective)).mp hH
  · intro H K _ _ h
    exact Subgroup.map_injective e.injective h
  · intro K hK
    refine ⟨K.comap (e : G →* G'), ?_, Subgroup.map_comap_eq_self_of_surjective e.surjective K⟩
    simp only [Set.mem_ofPred_eq] at *
    have := Subgroup.map_comap_eq_self_of_surjective (f := (e : G →* G')) e.surjective K
    refine (MulEquiv.isCyclic ((K.comap (e : G →* G')).equivMapOfInjective (e : G →* G') e.injective)).mpr ?_
    rw [this]; exact hK

theorem ee_congr {G G' : Type} [Group G] [Group G'] (e : G ≃* G') : ee G = ee G' := by
  unfold ee
  apply Set.ncard_congr (fun x _ => (x.1.map (e : G →* G'), x.2))
  · rintro ⟨H, p⟩ ⟨hH, hp, hpH⟩
    refine ⟨(MulEquiv.isCyclic (H.equivMapOfInjective _ e.injective)).mp hH, hp, ?_⟩
    dsimp only
    rw [Subgroup.card_map_of_injective e.injective]; exact hpH
  · rintro ⟨H, p⟩ ⟨K, q⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    rw [Subgroup.map_injective e.injective h.1, h.2]
  · rintro ⟨K, p⟩ ⟨hK, hp, hpK⟩
    have hmc := Subgroup.map_comap_eq_self_of_surjective (f := (e : G →* G')) e.surjective K
    refine ⟨(K.comap (e : G →* G'), p), ⟨?_, hp, ?_⟩, ?_⟩
    · refine (MulEquiv.isCyclic ((K.comap (e : G →* G')).equivMapOfInjective (e : G →* G') e.injective)).mpr ?_
      rw [hmc]; exact hK
    · dsimp only
      rw [← Subgroup.card_map_of_injective (f := (e : G →* G')) e.injective, hmc]; exact hpK
    · simp only [hmc]

theorem ee_set_finite (G : Type) [Group G] [Finite G] :
    {x : Subgroup G × ℕ | IsCyclic x.1 ∧ x.2.Prime ∧ x.2 ∣ Nat.card x.1}.Finite := by
  apply Set.Finite.subset (Set.finite_univ.prod (Set.finite_Iic (Nat.card G)))
  rintro ⟨H, p⟩ ⟨_, _, hpH⟩
  refine ⟨Set.mem_univ _, ?_⟩
  exact Nat.le_of_dvd Nat.card_pos (dvd_trans hpH (Subgroup.card_subgroup_dvd_card H))

section prod

variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]

theorem exists_pow_fst (hc : (Nat.card A).Coprime (Nat.card B)) (y : A × B) :
    ∃ n : ℕ, y ^ n = (y.1, 1) := by
  refine ⟨Nat.card B ^ (Nat.card A).totient, ?_⟩
  have hs : 0 < Nat.card A := Nat.card_pos
  have hφ : 0 < (Nat.card A).totient := Nat.totient_pos.mpr hs
  ext
  · simp only [Prod.pow_fst]
    rw [← pow_mod_natCard, (Nat.ModEq.pow_totient hc.symm), pow_mod_natCard, pow_one]
  · simp only [Prod.pow_snd]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hφ.ne'
    rw [hk, pow_succ, mul_comm, pow_mul, pow_card_eq_one', one_pow]

theorem exists_pow_snd (hc : (Nat.card A).Coprime (Nat.card B)) (y : A × B) :
    ∃ n : ℕ, y ^ n = (1, y.2) := by
  refine ⟨Nat.card A ^ (Nat.card B).totient, ?_⟩
  have hs : 0 < Nat.card B := Nat.card_pos
  have hφ : 0 < (Nat.card B).totient := Nat.totient_pos.mpr hs
  ext
  · simp only [Prod.pow_fst]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hφ.ne'
    rw [hk, pow_succ, mul_comm, pow_mul, pow_card_eq_one', one_pow]
  · simp only [Prod.pow_snd]
    rw [← pow_mod_natCard, (Nat.ModEq.pow_totient hc), pow_mod_natCard, pow_one]

theorem eq_prod_map (hc : (Nat.card A).Coprime (Nat.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_prod]
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  · intro x hx
    rw [Subgroup.mem_prod] at hx
    obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := hx
    obtain ⟨n, hn⟩ := exists_pow_fst hc y
    obtain ⟨m, hm⟩ := exists_pow_snd hc z
    have h1 : ((y.1, 1) : A × B) ∈ H := hn ▸ H.pow_mem hy n
    have h2 : ((1, z.2) : A × B) ∈ H := hm ▸ H.pow_mem hz m
    have : x = (y.1, 1) * (1, z.2) := by
      ext
      · simp only [Prod.fst_mul, mul_one]; exact hy1.symm
      · simp only [Prod.snd_mul, one_mul]; exact hz2.symm
    rw [this]; exact H.mul_mem h1 h2

theorem card_prod' (H : Subgroup A) (K : Subgroup B) :
    Nat.card (H.prod K) = Nat.card H * Nat.card K := by
  rw [Nat.card_congr (Subgroup.prodEquiv H K).toEquiv, Nat.card_prod]

theorem isCyclic_prod_iff' (hc : (Nat.card A).Coprime (Nat.card B)) (H : Subgroup A)
    (K : Subgroup B) : IsCyclic (H.prod K) ↔ IsCyclic H ∧ IsCyclic K := by
  rw [MulEquiv.isCyclic (Subgroup.prodEquiv H K), Group.isCyclic_prod_iff]
  have : (Nat.card H).Coprime (Nat.card K) :=
    Nat.Coprime.coprime_dvd_right (Subgroup.card_subgroup_dvd_card K)
      (Nat.Coprime.coprime_dvd_left (Subgroup.card_subgroup_dvd_card H) hc)
  tauto

theorem prod_injective (H H' : Subgroup A) (K K' : Subgroup B) (h : H.prod K = H'.prod K') :
    H = H' ∧ K = K' := by
  constructor
  · ext a
    have := congrArg (fun J => ((a, 1) : A × B) ∈ J) h
    simpa [Subgroup.mem_prod] using this
  · ext b
    have := congrArg (fun J => ((1, b) : A × B) ∈ J) h
    simpa [Subgroup.mem_prod] using this

theorem cc_prod (hc : (Nat.card A).Coprime (Nat.card B)) : cc (A × B) = cc A * cc B := by
  unfold cc
  rw [← Set.ncard_prod]
  symm
  apply Set.ncard_congr (fun x _ => x.1.prod x.2)
  · rintro ⟨H, K⟩ ⟨hH, hK⟩
    exact (isCyclic_prod_iff' hc H K).mpr ⟨hH, hK⟩
  · rintro ⟨H, K⟩ ⟨H', K'⟩ _ _ h
    obtain ⟨h1, h2⟩ := prod_injective H H' K K' h
    rw [h1, h2]
  · intro J hJ
    refine ⟨(J.map (MonoidHom.fst A B), J.map (MonoidHom.snd A B)), ?_, (eq_prod_map hc J).symm⟩
    have : IsCyclic J := hJ
    rw [eq_prod_map hc J] at this
    exact (isCyclic_prod_iff' hc _ _).mp this

theorem ee_prod (hc : (Nat.card A).Coprime (Nat.card B)) :
    ee (A × B) = ee A * cc B + cc A * ee B := by
  unfold ee cc
  set S := {x : Subgroup (A × B) × ℕ | IsCyclic x.1 ∧ x.2.Prime ∧ x.2 ∣ Nat.card x.1}
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard S {x | x.2 ∣ Nat.card A} (ee_set_finite _)
  rw [← hsplit, ← Set.ncard_prod, ← Set.ncard_prod]
  congr 1
  · symm
    apply Set.ncard_congr (fun x _ => (x.1.1.prod x.2, x.1.2))
    · rintro ⟨⟨H, p⟩, K⟩ ⟨⟨hH, hp, hpH⟩, hK⟩
      refine ⟨⟨(isCyclic_prod_iff' hc H K).mpr ⟨hH, hK⟩, hp, ?_⟩, ?_⟩
      · dsimp only; rw [card_prod']; exact Dvd.dvd.mul_right hpH _
      · exact dvd_trans hpH (Subgroup.card_subgroup_dvd_card H)
    · rintro ⟨⟨H, p⟩, K⟩ ⟨⟨H', p'⟩, K'⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := prod_injective H H' K K' h.1
      rw [h1, h2, h.2]
    · rintro ⟨J, p⟩ ⟨⟨hJ, hp, hpJ⟩, hpA⟩
      dsimp only at hpA hpJ
      have hJ' : IsCyclic ((J.map (MonoidHom.fst A B)).prod (J.map (MonoidHom.snd A B))) := by
        rw [← eq_prod_map hc J]; exact hJ
      obtain ⟨h1, h2⟩ := (isCyclic_prod_iff' hc _ _).mp hJ'
      refine ⟨((J.map (MonoidHom.fst A B), p), J.map (MonoidHom.snd A B)), ⟨⟨h1, hp, ?_⟩, h2⟩, ?_⟩
      · dsimp only
        rw [eq_prod_map hc J, card_prod'] at hpJ
        have hpB : ¬ p ∣ Nat.card (J.map (MonoidHom.snd A B)) := by
          intro h
          have := Nat.dvd_gcd hpA (dvd_trans h (Subgroup.card_subgroup_dvd_card _))
          rw [hc] at this
          exact hp.one_lt.ne' (Nat.dvd_one.mp this)
        exact (Nat.Prime.dvd_mul hp).mp hpJ |>.resolve_right hpB
      · dsimp only
        rw [← eq_prod_map hc J]
  · symm
    apply Set.ncard_congr (fun x _ => (x.1.prod x.2.1, x.2.2))
    · rintro ⟨H, ⟨K, p⟩⟩ ⟨hH, ⟨hK, hp, hpK⟩⟩
      refine ⟨⟨(isCyclic_prod_iff' hc H K).mpr ⟨hH, hK⟩, hp, ?_⟩, ?_⟩
      · dsimp only; rw [card_prod']; exact Dvd.dvd.mul_left hpK _
      · intro hpA
        have := Nat.dvd_gcd hpA (dvd_trans hpK (Subgroup.card_subgroup_dvd_card K))
        rw [hc] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · rintro ⟨H, ⟨K, p⟩⟩ ⟨H', ⟨K', p'⟩⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := prod_injective H H' K K' h.1
      rw [h1, h2, h.2]
    · rintro ⟨J, p⟩ ⟨⟨hJ, hp, hpJ⟩, hpA⟩
      dsimp only at hpA hpJ
      have hJ' : IsCyclic ((J.map (MonoidHom.fst A B)).prod (J.map (MonoidHom.snd A B))) := by
        rw [← eq_prod_map hc J]; exact hJ
      obtain ⟨h1, h2⟩ := (isCyclic_prod_iff' hc _ _).mp hJ'
      refine ⟨(J.map (MonoidHom.fst A B), (J.map (MonoidHom.snd A B), p)), ⟨h1, ⟨h2, hp, ?_⟩⟩, ?_⟩
      · dsimp only
        rw [eq_prod_map hc J, card_prod'] at hpJ
        have hpH : ¬ p ∣ Nat.card (J.map (MonoidHom.fst A B)) := by
          intro h
          exact hpA (dvd_trans h (Subgroup.card_subgroup_dvd_card _))
        exact (Nat.Prime.dvd_mul hp).mp hpJ |>.resolve_left hpH
      · dsimp only
        rw [← eq_prod_map hc J]

end prod


theorem cc_set_finite (G : Type) [Group G] [Finite G] : {H : Subgroup G | IsCyclic H}.Finite :=
  Set.toFinite _

theorem bot_mem_cc (G : Type) [Group G] : (⊥ : Subgroup G) ∈ {H : Subgroup G | IsCyclic H} := by
  show IsCyclic (⊥ : Subgroup G); infer_instance

theorem one_le_cc (G : Type) [Group G] [Finite G] : 1 ≤ cc G :=
  (Set.ncard_pos (cc_set_finite G)).mpr ⟨⊥, bot_mem_cc G⟩

/-- In a p-group the prime is determined, so `ee = cc - 1`. -/
theorem ee_add_one_pgroup {p : ℕ} [hp : Fact p.Prime] (G : Type) [Group G] [Finite G]
    (hG : IsPGroup p G) : ee G + 1 = cc G := by
  unfold ee cc
  rw [← Set.ncard_sdiff_singleton_add_one (bot_mem_cc G) (cc_set_finite G)]
  congr 1
  apply Set.ncard_congr (fun x _ => x.1)
  · rintro ⟨H, q⟩ ⟨hH, hq, hqH⟩
    refine ⟨hH, ?_⟩
    rintro rfl
    simp only [Subgroup.card_bot] at hqH
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqH)
  · rintro ⟨H, q⟩ ⟨H', q'⟩ ⟨hH, hq, hqH⟩ ⟨hH', hq', hqH'⟩ h
    dsimp only at h hqH hqH'
    subst h
    have hpg : IsPGroup p H := hG.to_subgroup H
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hpg
    rw [hk] at hqH hqH'
    have e1 := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hqH)
    have e2 := (Nat.prime_dvd_prime_iff_eq hq' hp.out).mp (hq'.dvd_of_dvd_pow hqH')
    dsimp only at e1 e2
    rw [e1, e2]
  · rintro H ⟨hH, hne⟩
    refine ⟨(H, p), ⟨hH, hp.out, ?_⟩, rfl⟩
    have hpg : IsPGroup p H := hG.to_subgroup H
    rcases hpg.card_eq_or_dvd with h1 | h1
    · exfalso; apply hne
      simp only [Set.mem_singleton_iff]
      exact Subgroup.eq_bot_of_card_eq H h1
    · exact h1

/-- A p-group of order p^k has at least k+1 cyclic subgroups. -/
theorem cc_pgroup_ge {p : ℕ} [hp : Fact p.Prime] :
    ∀ (k : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = p ^ k → k + 1 ≤ cc G := by
  intro k
  induction k with
  | zero => intro G _ _ _; simpa using one_le_cc G
  | succ k ih =>
    intro G _ _ hcard
    have hG : IsPGroup p G := IsPGroup.of_card hcard
    have : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      exact Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt
    have hZnt := hG.center_nontrivial
    have hZp : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
    have hpZ : p ∣ Nat.card (Subgroup.center G) := by
      rcases hZp.card_eq_or_dvd with h | h
      · exfalso
        have := Finite.one_lt_card_iff_nontrivial.mpr hZnt
        omega
      · exact h
    have := Fintype.ofFinite (Subgroup.center G)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center G) p
      (by rw [← Nat.card_eq_fintype_card]; exact hpZ)
    set Z := Subgroup.zpowers (z : G) with hZdef
    have hzc : (z : G) ∈ Subgroup.center G := z.2
    have hZn : Z.Normal := by
      constructor
      intro n hn g
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have : g * (z : G) ^ m * g⁻¹ = (z : G) ^ m := by
        have hc : Commute g ((z : G) ^ m) :=
          (show Commute g (z : G) from Subgroup.mem_center_iff.mp hzc g).zpow_right m
        rw [hc.eq, mul_inv_cancel_right]
      rw [this]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m
    have hZcard : Nat.card Z = p := by
      rw [hZdef, Nat.card_zpowers, ← hz, Subgroup.orderOf_coe]
    have hQcard : Nat.card (G ⧸ Z) = p ^ k := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hcard, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.out.pos h).symm
    have ihQ := ih (G ⧸ Z) hQcard
    -- the map H ↦ H.map mk is onto the cyclic subgroups of the quotient and identifies ⊥ with Z
    let f : Subgroup G → Subgroup (G ⧸ Z) := fun H => H.map (QuotientGroup.mk' Z)
    have hZcyc : Z ∈ {H : Subgroup G | IsCyclic H} := by
      show IsCyclic (Subgroup.zpowers (z : G)); infer_instance
    have himg : f '' ({H : Subgroup G | IsCyclic H} \ {Z}) = {K : Subgroup (G ⧸ Z) | IsCyclic K} := by
      apply le_antisymm
      · rintro K ⟨H, ⟨hH, _⟩, rfl⟩
        show IsCyclic (H.map (QuotientGroup.mk' Z))
        have : IsCyclic H := hH
        exact isCyclic_of_surjective ((QuotientGroup.mk' Z).subgroupMap H)
          ((QuotientGroup.mk' Z).subgroupMap_surjective H)
      · intro K hK
        obtain ⟨y, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top K).mp hK
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
        by_cases hg : g ∈ Z
        · refine ⟨⊥, ⟨bot_mem_cc G, ?_⟩, ?_⟩
          · simp only [Set.mem_singleton_iff]
            intro h
            have : Nat.card Z = 1 := by rw [← h, Subgroup.card_bot]
            rw [hZcard] at this; exact hp.out.one_lt.ne' this
          · show (⊥ : Subgroup G).map (QuotientGroup.mk' Z) = _
            rw [Subgroup.map_bot]
            symm
            rw [Subgroup.zpowers_eq_bot]
            exact (QuotientGroup.eq_one_iff g).mpr hg
        · refine ⟨Subgroup.zpowers g, ⟨?_, ?_⟩, ?_⟩
          · show IsCyclic (Subgroup.zpowers g); infer_instance
          · simp only [Set.mem_singleton_iff]
            intro h; apply hg; rw [← h]; exact Subgroup.mem_zpowers g
          · exact MonoidHom.map_zpowers _ g
    have hle : cc (G ⧸ Z) ≤ ({H : Subgroup G | IsCyclic H} \ {Z}).ncard := by
      unfold cc; rw [← himg]; exact Set.ncard_image_le ((cc_set_finite G).subset Set.sdiff_subset)
    have := Set.ncard_sdiff_singleton_add_one hZcyc (cc_set_finite G)
    unfold cc at this ⊢
    unfold cc at hle ihQ
    omega

/-- A cyclic group of order p^k has at most k+1 subgroups. -/
theorem cc_cyclic_le {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (C : Type) [Group C] [Finite C]
    [IsCyclic C] (hC : Nat.card C = p ^ k) : cc C ≤ k + 1 := by
  unfold cc
  have h := Set.ncard_le_ncard_of_injOn (s := {H : Subgroup C | IsCyclic H})
    (t := ((Nat.divisors (p ^ k) : Finset ℕ) : Set ℕ)) (fun H => Nat.card H)
    (by
      intro H _
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, pow_ne_zero _ hp.out.ne_zero⟩
      rw [← hC]; exact Subgroup.card_subgroup_dvd_card H)
    (by
      intro H _ K _ hHK
      have hHK : Nat.card H = Nat.card K := hHK
      exact le_antisymm (cyc_le_of_dvd H K (hHK ▸ dvd_rfl)) (cyc_le_of_dvd K H (hHK ▸ dvd_rfl)))
    (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.divisors_prime_pow hp.out, Finset.card_map, Finset.card_range] at h
  exact h


theorem edge_eq (G : Type) [Group G] [Finite G] : OMA.S_arxiv_2302_05784.edgeCount G = ee G := by
  unfold OMA.S_arxiv_2302_05784.edgeCount ee
  apply Set.ncard_congr (fun pr _ => (pr.2, Nat.card pr.2 / Nat.card pr.1))
  · rintro ⟨K, H⟩ ⟨hK, hH, hlt, hno⟩
    dsimp only at *
    have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hlt.le
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have hclt : Nat.card K < Nat.card H := card_lt_of_lt hlt
    obtain ⟨d, hd⟩ := hdvd
    have hd1 : d ≠ 1 := by rintro rfl; omega
    have hdiv : Nat.card H / Nat.card K = d := by rw [hd]; exact Nat.mul_div_cancel_left d hKpos
    rw [hdiv]
    set q := d.minFac with hq
    have hqp : q.Prime := Nat.minFac_prime hd1
    obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
    rw [← hq] at hd'
    have hqH : Nat.card H / q ∣ Nat.card H := Nat.div_dvd_of_dvd (by rw [hd, hd']; exact ⟨Nat.card K * d', by ring⟩)
    obtain ⟨L, hLH, hLc⟩ := exists_le_card hH hqH
    have hHc : Nat.card H / q = Nat.card K * d' := by
      rw [hd, hd']
      rw [show Nat.card K * (q * d') = q * (Nat.card K * d') by ring]
      exact Nat.mul_div_cancel_left _ hqp.pos
    have hKL : K ≤ L := le_of_card_dvd hH hlt.le hLH (by rw [hLc, hHc]; exact ⟨d', rfl⟩)
    have hLlt : L < H := by
      refine lt_of_le_of_ne hLH ?_
      intro hEq
      rw [hEq] at hLc
      have : Nat.card H / q < Nat.card H := Nat.div_lt_self Nat.card_pos hqp.one_lt
      omega
    have hKeqL : K = L := by
      by_contra hne
      exact hno ⟨L, isCyclic_of_le' hH hLH, lt_of_le_of_ne hKL hne, hLlt⟩
    subst hKeqL
    have : d' = 1 := by
      have := hLc.trans hHc
      have h2 : Nat.card K * d' = Nat.card K * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hKpos h2
    subst this
    refine ⟨hH, ?_, ?_⟩
    · rw [hd', mul_one]; exact hqp
    · rw [hd]; exact Dvd.intro_left _ rfl
  · rintro ⟨K, H⟩ ⟨K', H'⟩ ⟨hK, hH, hlt, hno⟩ ⟨hK', hH', hlt', hno'⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, hc⟩ := heq
    dsimp only at *
    have h1 := Nat.div_div_self (Subgroup.card_dvd_of_le hlt.le) Nat.card_pos.ne'
    have h2 := Nat.div_div_self (Subgroup.card_dvd_of_le hlt'.le) Nat.card_pos.ne'
    have : Nat.card K = Nat.card K' := by rw [← h1, ← h2, hc]
    rw [eq_of_card_eq hH hlt.le hlt'.le this]
  · rintro ⟨H, p⟩ ⟨hH, hp, hpH⟩
    dsimp only at *
    have hHpos : 0 < Nat.card H := Nat.card_pos
    obtain ⟨m, hm⟩ := hpH
    have hmdvd : m ∣ Nat.card H := ⟨p, by rw [hm]; ring⟩
    obtain ⟨K, hKH, hKc⟩ := exists_le_card hH hmdvd
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; omega)
    have hmlt : m < Nat.card H := by rw [hm]; exact lt_mul_left hm0 hp.one_lt
    have hKlt : K < H := by
      refine lt_of_le_of_ne hKH ?_
      intro hEq; rw [hEq] at hKc; omega
    have hnoM : ¬∃ M : Subgroup G, IsCyclic M ∧ K < M ∧ M < H := by
      rintro ⟨M, hM, hKM, hMH⟩
      have h1 : Nat.card K ∣ Nat.card M := Subgroup.card_dvd_of_le hKM.le
      have h2 : Nat.card M ∣ Nat.card H := Subgroup.card_dvd_of_le hMH.le
      have h3 := card_lt_of_lt hKM
      have h4 := card_lt_of_lt hMH
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      rw [hKc] at ha h3
      have hab : a * b = p := by
        have : m * p = m * (a * b) := by rw [mul_comm m p, ← hm, hb, ha]; ring
        exact (Nat.eq_of_mul_eq_mul_left hm0 this).symm
      rcases (Nat.prime_mul_iff.mp (hab ▸ hp)) with ⟨_, hb1⟩ | ⟨_, ha1⟩
      · subst hb1; rw [mul_one] at hb; omega
      · subst ha1; rw [mul_one] at ha; omega
    refine ⟨(K, H), ⟨isCyclic_of_le' hH hKH, hH, hKlt, hnoM⟩, ?_⟩
    simp only [Prod.mk.injEq, true_and, hKc, hm]
    exact Nat.mul_div_cancel p hm0


theorem split (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (p : ℕ) [hp : Fact p.Prime]
    (hpG : p ∣ Nat.card G) :
    ∃ P Q : Subgroup G, Nat.card P = p ^ (Nat.card G).factorization p ∧
      Nat.card P * Nat.card Q = Nat.card G ∧ (Nat.card P).Coprime (Nat.card Q) ∧
      Nonempty (G ≃* P × Q) := by
  classical
  let S : Sylow p G := default
  let P : Subgroup G := S
  have hPn : P.Normal := inferInstance
  have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpmem : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr ⟨hp.out, hpG, hn0⟩
  let e := Sylow.directProductOfNormal (G := G) (fun {q} _ T => inferInstance)
  let i : (Nat.card G).primeFactors := ⟨p, hpmem⟩
  let φ : G →* (∀ T : Sylow p G, (T : Subgroup G)) :=
    (Pi.evalMonoidHom (fun q : (Nat.card G).primeFactors => ∀ T : Sylow (q : ℕ) G, (T : Subgroup G))
      i).comp e.symm.toMonoidHom
  have hφ : Function.Surjective φ := by
    intro y
    refine ⟨e (Pi.mulSingle i y), ?_⟩
    simp [φ, i]
  let Q : Subgroup G := φ.ker
  have hQn : Q.Normal := inferInstance
  have hUnique : Unique (Sylow p G) := Sylow.unique_of_normal S hPn
  have hcardT : Nat.card (∀ T : Sylow p G, (T : Subgroup G)) = Nat.card P := by
    rw [Nat.card_congr (MulEquiv.piUnique (fun T : Sylow p G => (T : Subgroup G))).toEquiv]
    exact congrArg (fun T : Sylow p G => Nat.card (T : Subgroup G)) (Subsingleton.elim _ _)
  have hcard : Nat.card P * Nat.card Q = Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Q,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv, hcardT]
  have hPcard : Nat.card P = p ^ (Nat.card G).factorization p := Sylow.card_eq_multiplicity S
  have hcop : (Nat.card P).Coprime (Nat.card Q) := by
    have hQ : Nat.card Q = Nat.card G / p ^ (Nat.card G).factorization p := by
      refine (Nat.div_eq_of_eq_mul_left (pow_pos hp.out.pos _) ?_).symm
      rw [← hPcard, mul_comm]; exact hcard.symm
    rw [hPcard, hQ]
    exact Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp.out hn0)
  have hdisj : Disjoint P Q := Subgroup.disjoint_of_coprime_natCard hcop
  let ψ : P × Q →* G := MonoidHom.noncommCoprod P.subtype Q.subtype
    (fun x y => Subgroup.commute_of_normal_of_disjoint P Q hPn hQn hdisj x y x.2 y.2)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y⟩ hxy
    have hxy' : (x : G) * y = 1 := hxy
    have hx : (x : G) = (y : G)⁻¹ := eq_inv_of_mul_eq_one_left hxy'
    have hxQ : (x : G) ∈ Q := by rw [hx]; exact Q.inv_mem y.2
    have hx1 : (x : G) = 1 := by
      have := Subgroup.disjoint_def.mp hdisj x.2 hxQ
      exact this
    have hy1 : (y : G) = 1 := by rw [hx1, one_mul] at hxy'; exact hxy'
    ext <;> simp [hx1, hy1]
  have hbij : Function.Bijective ψ := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Nat.card_prod, hcard]⟩
  exact ⟨P, Q, hPcard, hcard, hcop, ⟨(MulEquiv.ofBijective ψ hbij).symm⟩⟩


theorem main_ineq : ∀ (n : ℕ) (G C : Type) [Group G] [Group C] [Finite G] [Finite C]
    [Group.IsNilpotent G] [IsCyclic C], Nat.card G = n → Nat.card C = n →
    cc C ≤ cc G ∧ ee C ≤ ee G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G C _ _ _ _ _ _ hG hC
  by_cases hpow : ∃ p k : ℕ, p.Prime ∧ n = p ^ k
  · obtain ⟨p, k, hp, rfl⟩ := hpow
    have : Fact p.Prime := ⟨hp⟩
    have h1 := cc_cyclic_le k C hC
    have h2 := cc_pgroup_ge k G hG
    have h3 := ee_add_one_pgroup C (IsPGroup.of_card hC)
    have h4 := ee_add_one_pgroup G (IsPGroup.of_card hG)
    constructor <;> omega
  · have hn0 : n ≠ 0 := by rw [← hG]; exact Nat.card_pos.ne'
    have hn1 : n ≠ 1 := by rintro rfl; exact hpow ⟨2, 0, Nat.prime_two, rfl⟩
    set p := n.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime hn1
    have : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := Nat.minFac_dvd n
    obtain ⟨P, Q, hPc, hPQ, hcop, ⟨eG⟩⟩ := split G p (hG ▸ hpn)
    have hCnil : Group.IsNilpotent C :=
      ⟨⟨1, (Subgroup.upperCentralSeries_one_eq_top_iff).mpr inferInstance⟩⟩
    obtain ⟨P', Q', hPc', hPQ', hcop', ⟨eC⟩⟩ := split C p (hC ▸ hpn)
    rw [hG] at hPc hPQ
    rw [hC] at hPc' hPQ'
    have hQ1 : Nat.card Q ≠ 1 := by
      intro h; rw [h, mul_one] at hPQ; exact hpow ⟨p, _, hp, (hPQ.symm.trans hPc)⟩
    have hQpos : 0 < Nat.card Q := Nat.card_pos
    have hPpos : 1 < Nat.card P := by
      rw [hPc]
      apply Nat.one_lt_pow
      · exact (Nat.pos_of_ne_zero (by
          rw [← Nat.one_le_iff_ne_zero]
          exact (hp.dvd_iff_one_le_factorization hn0).mp hpn |>.trans_eq rfl)).ne'
      · exact hp.one_lt
    have hPlt : Nat.card P < n := by
      rw [← hPQ]; exact lt_mul_of_one_lt_right (by omega) (by omega)
    have hQlt : Nat.card Q < n := by
      rw [← hPQ]; exact lt_mul_of_one_lt_left hQpos hPpos
    have hPP' : Nat.card P' = Nat.card P := by rw [hPc, hPc']
    have hQQ' : Nat.card Q' = Nat.card Q := by
      have h := hPQ'.trans hPQ.symm
      rw [hPP'] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    obtain ⟨a1, a2⟩ := ih _ hPlt P P' rfl hPP'
    obtain ⟨b1, b2⟩ := ih _ hQlt Q Q' rfl hQQ'
    rw [cc_congr eG, cc_prod hcop, ee_congr eG, ee_prod hcop, cc_congr eC, cc_prod hcop',
      ee_congr eC, ee_prod hcop']
    refine ⟨Nat.mul_le_mul a1 b1, Nat.add_le_add (Nat.mul_le_mul a2 b1) (Nat.mul_le_mul a1 b2)⟩

end Sol2302

theorem OMA.solution : OMA.R_arxiv_2302_05784_R1.H1 := by
  intro G _ _ hnil _
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hC : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [Sol2302.edge_eq, Sol2302.edge_eq]
  exact (Sol2302.main_ineq (Nat.card G) G (Multiplicative (ZMod (Nat.card G))) rfl hC).2
