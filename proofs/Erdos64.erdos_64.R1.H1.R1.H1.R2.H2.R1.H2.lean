import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1

namespace E64v
open SimpleGraph

theorem altne {Γ : Type*} [Group Γ] (a b : Γ) (ha : a*a = 1) (hb : b*b = 1)
    (a1 : a ≠ 1) (b1 : b ≠ 1) (i j : ℕ) : (a*b)^i * a ≠ (a*b)^j := by
  intro e
  have c : Commute (a*b) (((a*b)^i)⁻¹ * (a*b)^j) :=
    ((Commute.refl _).pow_right i).inv_right.mul_right ((Commute.refl _).pow_right j)
  rw [← e, inv_mul_cancel_left] at c
  have h : a*b*a = b := by rw [c.eq, ← mul_assoc, ha, one_mul]
  have s : (a*b)*(a*b) = 1 := by rw [← mul_assoc, h, hb]
  have p : ∀ n : ℕ, (a*b)^n = 1 ∨ (a*b)^n = a*b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; rcases ih with q | q <;> rw [q] <;> simp [s]
  rcases p i with x | x <;> rcases p j with y | y <;> rw [x, y] at e <;> simp_all

theorem three {Γ : Type*} [Group Γ] [Finite Γ] (a b c : Γ) (ha : a*a = 1) (hb : b*b = 1)
    (h : ℕ) (hh : 2 ≤ h) (hc : Nat.card Γ = 2*(2*h)) (oab : orderOf (a*b) = 2*h)
    (oac : orderOf (a*c) = 2*h) (obc : orderOf (b*c) = 2*h) : False := by
  have m := (Subgroup.zpowers (a*b)).index_mul_card
  rw [Nat.card_zpowers, oab, hc] at m
  set H := Subgroup.zpowers (a*b)
  have hi : H.index = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2*h) m
  have s : SemiconjBy a (a*b) (a*b)⁻¹ := by
    show a * (a*b) = (a*b)⁻¹ * a
    rw [← mul_assoc, ha, one_mul, mul_inv_rev, inv_mul_cancel_right, inv_eq_of_mul_eq_one_right hb]
  have hp : ∀ g ∈ H, ∃ k : ℕ, (a*b)^k = g := fun g hg =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hg)
  have sm : ∀ g : Γ, orderOf g = 2*h → g*g ≠ 1 := fun g og e => by
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one ((sq g).trans e)); omega
  have hf : ∀ (g : Γ) (k : ℕ), orderOf g = 2*h → g ≠ (a*b)^(2*k) := fun g k og e => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (show g^h = 1 by
      rw [e, ← pow_mul, mul_right_comm, ← oab, pow_mul, pow_orderOf_eq_one, one_pow]))
    omega
  have nH : ∀ g : Γ, g * (a*b) = (a*b)⁻¹ * g → g ∉ H := by
    intro g e m
    obtain ⟨k, rfl⟩ := hp g m
    rw [← pow_succ, pow_succ'] at e
    exact sm _ oab (eq_inv_iff_mul_eq_one.1 (mul_right_cancel e))
  have bH : b ∉ H := fun q =>
    nH a s.eq (((Subgroup.mul_mem_iff_of_index_two hi).1 (Subgroup.mem_zpowers _)).2 q)
  by_cases cH : c ∈ H
  · obtain ⟨k, rfl⟩ := hp c cH
    exact sm _ oac (by
      rw [← mul_assoc, (s.pow_right k).eq, mul_assoc _ a a, ha, mul_one, inv_pow, inv_mul_cancel])
  · obtain ⟨k, hk⟩ := hp _ ((Subgroup.mul_mem_iff_of_index_two hi).2 (iff_of_false bH cH))
    rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
    · exact hf _ u obc hk.symm
    · exact hf _ (u+1) oac (by
        rw [show 2*(u+1) = 2*u+1+1 by omega, pow_succ', hk, mul_assoc, ← mul_assoc b, hb, one_mul])

theorem cc {V : Type*} (G : SimpleGraph V) (n : ℕ) (hn : 3 ≤ n) (f : ℕ → V)
    (adj : ∀ i, i < n → G.Adj (f i) (f (i+1))) (per : f n = f 0)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : cycleGraph n ⊑ G := by
  let : NeZero n := ⟨by omega⟩
  have pos : 1 < n := by omega
  have nx (i : Fin n) : G.Adj (f i) (f (i+1 : Fin n)) := by
    have h := adj i i.isLt
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases q : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt q]
    · rw [show i.val+1 = n by omega, per] at h
      rwa [show i.val+1 = n by omega, Nat.mod_self]
  exact ⟨⟨⟨fun i => f i, fun {i j} h => by
    rcases (by simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using
      cycleGraph_adj'.mp h : i-j=1 ∨ j-i=1) with e | e <;> obtain rfl := sub_eq_iff_eq_add'.1 e
    exacts [(nx j).symm, nx i]⟩, fun i j h => Fin.ext (inj _ _ i.isLt j.isLt h)⟩⟩

theorem ac {V : Type*} [Fintype V] (G : SimpleGraph V) (Q : Subgroup (Equiv.Perm V))
    (aut : ∀ σ ∈ Q, ∀ i j, G.Adj i j → G.Adj (σ i) (σ j))
    (v : V) (reg : ∀ σ ∈ Q, σ v = v → σ = 1)
    (a b : Equiv.Perm V) (ha : a ∈ Q) (hb : b ∈ Q) (aa : a*a = 1) (bb : b*b = 1)
    (va : G.Adj v (a v)) (vb : G.Adj v (b v)) (ne : a v ≠ b v) :
    cycleGraph (2 * orderOf (a*b)) ⊑ G ∧ 2 * orderOf (a*b) ≤ Fintype.card V ∧
      2 ≤ orderOf (a*b) := by
  have a1 : a ≠ 1 := fun e => va.ne (by rw [e]; rfl)
  have b1 : b ≠ 1 := fun e => vb.ne (by rw [e]; rfl)
  have o2 : 2 ≤ orderOf (a*b) := by
    have : orderOf (a*b) ≠ 1 := fun e => ne (by
      rw [mul_eq_one_iff_eq_inv.1 (orderOf_eq_one_iff.1 e), inv_eq_of_mul_eq_one_right bb])
    have := orderOf_pos (a*b)
    omega
  set o := orderOf (a*b) with ho
  have xQ : ∀ k : ℕ, (a*b)^k ∈ Q := fun k => Q.pow_mem (Q.mul_mem ha hb) k
  let g : ℕ → Equiv.Perm V := fun i => (a*b)^(i/2) * a^(i%2)
  let f : ℕ → V := fun i => g i v
  have ev : ∀ k, g (2*k) = (a*b)^k := fun k => by
    simp only [g]; rw [show 2*k/2 = k by omega, show 2*k%2 = 0 by omega, pow_zero, mul_one]
  have od : ∀ k, g (2*k+1) = (a*b)^k * a := fun k => by
    simp only [g]; rw [show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega, pow_one]
  have adj : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · simp only [f, ev, od, Equiv.Perm.mul_apply]
      exact aut _ (xQ k) _ _ va
    · rw [show 2*k+1+1 = 2*(k+1) by ring]
      simp only [f, od, ev, pow_succ, Equiv.Perm.mul_apply]
      exact aut _ (Q.mul_mem (xQ k) ha) _ _ vb
  have per : f (2*o) = f 0 := by
    simp only [f]
    rw [ev, ho, pow_orderOf_eq_one]
    simp [g]
  have md : ∀ k l, k < o → l < o → (a*b)^k = (a*b)^l → k = l := fun _ _ p q =>
    pow_injOn_Iio_orderOf p q
  have inj : ∀ i j, i < 2*o → j < 2*o → f i = f j → i = j := by
    intro i j hi hj e
    have q : g i = g j := inv_mul_eq_one.1 (reg _ (Q.mul_mem (Q.inv_mem (Q.mul_mem (xQ _)
      (Q.pow_mem ha _))) (Q.mul_mem (xQ _) (Q.pow_mem ha _))) (by
        simp only [f] at e
        rw [Equiv.Perm.mul_apply, ← e]; simp))
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
    · rw [ev, ev] at q; have := md _ _ (by omega) (by omega) q; omega
    · rw [ev, od] at q; exact absurd q.symm (altne a b aa bb a1 b1 _ _)
    · rw [od, ev] at q; exact absurd q (altne a b aa bb a1 b1 _ _)
    · rw [od, od] at q; have := md _ _ (by omega) (by omega) (mul_right_cancel q); omega
  refine ⟨cc G (2*o) (by omega) f (fun i _ => adj i) per inj, ?_, o2⟩
  simpa using Fintype.card_le_of_injective (fun i : Fin (2*o) => f i)
    fun i j h => Fin.ext (inj _ _ i.isLt j.isLt h)

theorem oc {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V)
    (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) (k : ℕ) (hk : σ ^ (2^k) = 1)
    (v : V) (hv : G.Adj v (σ v)) :
    ∃ m, 1 ≤ m ∧ Function.minimalPeriod σ v = 2^m ∧ (2 ≤ m → cycleGraph (2^m) ⊑ G) := by
  have pp : Function.IsPeriodicPt σ (2^k) v := by
    show (⇑σ)^[2^k] v = v
    rw [Equiv.Perm.iterate_eq_pow, hk]; rfl
  obtain ⟨m, -, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 pp.minimalPeriod_dvd
  have adj : ∀ i, G.Adj ((⇑σ)^[i] v) ((⇑σ)^[i+1] v) := by
    intro i
    induction i with
    | zero => exact hv
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hσ _ _ ih
  refine ⟨m, Nat.pos_of_ne_zero fun h0 => hv.ne ?_, hp, fun hm => ?_⟩
  · rw [h0, pow_zero] at hp
    exact (Function.minimalPeriod_eq_one_iff_isFixedPt.1 hp).symm
  · have := Nat.pow_le_pow_right two_pos hm
    have cl := Function.iterate_minimalPeriod (f := ⇑σ) (x := v)
    rw [hp] at cl
    exact cc G (2^m) (by omega) (fun i => (⇑σ)^[i] v) (fun i _ => adj i) cl fun i j hi hj =>
      Function.iterate_injOn_Iio_minimalPeriod (show i ∈ Set.Iio _ by rwa [hp])
        (show j ∈ Set.Iio _ by rwa [hp])

theorem c4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Equiv.Perm V) (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j))
    (v : V) (hv : G.Adj v (σ v)) (deg : G.degree v = 3)
    (tr : ∀ w, ∃ i : ℕ, (⇑σ)^[i] v = w) : cycleGraph 4 ⊑ G := by
  obtain ⟨w, hw, w1, w2⟩ : ∃ w, G.Adj v w ∧ w ≠ σ v ∧ w ≠ σ.symm v := by
    by_contra hc
    push_neg at hc
    have := Finset.card_le_card (show G.neighborFinset v ⊆ {σ v, σ.symm v} by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases e : w = σ v; simp [e]; simp [hc w hw e])
    rw [G.card_neighborFinset_eq_degree, deg] at this
    have := Finset.card_le_two (a := σ v) (b := σ.symm v)
    omega
  obtain ⟨i, rfl⟩ := tr w
  have hc (x) : σ ((⇑σ)^[i] x) = (⇑σ)^[i] (σ x) :=
    (Function.iterate_succ_apply' σ i x).symm.trans (Function.iterate_succ_apply σ i x)
  have ha : ∀ a b, G.Adj a b → G.Adj ((⇑σ)^[i] a) ((⇑σ)^[i] b) := by
    clear hc w1 w2 hw
    induction i with
    | zero => exact fun a b h => h
    | succ n ih => exact fun a b h => by simpa only [Function.iterate_succ_apply] using ih _ _ (hσ _ _ h)
  have n1 : v ≠ σ v := G.ne_of_adj hv
  have n3 : v ≠ (⇑σ)^[i] v := G.ne_of_adj hw
  have n2 : v ≠ (⇑σ)^[i] (σ v) := fun e => w2 (by rw [Equiv.eq_symm_apply, hc, ← e])
  have n4 : σ v ≠ (⇑σ)^[i] (σ v) := fun e => n3 (σ.injective (e.trans (hc v).symm))
  have n6 : (⇑σ)^[i] (σ v) ≠ (⇑σ)^[i] v := fun e => n1 ((σ.injective.iterate i) e).symm
  refine cc G 4 (by norm_num) (fun n => match n with
    | 0 => v | 1 => σ v | 2 => (⇑σ)^[i] (σ v) | 3 => (⇑σ)^[i] v | _ => v) ?_ rfl ?_
  · intro j hj
    interval_cases j
    exacts [hv, by rw [← hc]; exact hσ _ _ hw, ha _ _ hv.symm, hw.symm]
  · intro j k hj hk
    interval_cases j <;> interval_cases k <;> intro e <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›

theorem syl {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (hV : Nat.card V = 2^t) (tr : ∀ i j, ∃ f : G ≃g G, f i = j) (v : V) :
    ∃ Q : Subgroup (Equiv.Perm V), (∀ σ ∈ Q, ∃ k : ℕ, σ ^ (2^k) = 1) ∧
      (∀ σ ∈ Q, ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) ∧ (∀ w, ∃ σ ∈ Q, σ v = w) := by
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j}
      mul_mem' := fun {a b} ha hb i j => (ha (b i) (b j)).trans (hb i j)
      one_mem' := fun i j => Iff.rfl
      inv_mem' := fun {a} ha i j => (ha (a⁻¹ i) (a⁻¹ j)).symm.trans (by simp) }
  have trA : MulAction.orbit A v = Set.univ := by
    ext w
    obtain ⟨f, hf⟩ := tr v w
    exact iff_of_true ⟨⟨f.toEquiv, fun i j => f.map_adj_iff⟩, hf⟩ trivial
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 A))
  let S : Subgroup A := MulAction.stabilizer A v
  have hS : S.index = 2^t := by
    rw [MulAction.index_stabilizer, trA, Set.ncard_univ, hV]
  have e1 := Subgroup.relIndex_mul_index (inf_le_left : P.1 ⊓ S ≤ P.1)
  have e2 := Subgroup.relIndex_mul_index (inf_le_right : P.1 ⊓ S ≤ S)
  have hO : 2^t ∣ (MulAction.orbit P.1 v).ncard := by
    rw [← MulAction.index_stabilizer, show MulAction.stabilizer P.1 v = (P.1 ⊓ S).subgroupOf P.1 by
      ext p
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      exact ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩]
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 P.not_dvd_index))
      (by rw [e1, ← e2, hS]; exact dvd_mul_left _ _ : 2^t ∣ (P.1 ⊓ S).relIndex P.1 * P.1.index)
  have hOu : MulAction.orbit P.1 v = Set.univ := by
    by_contra hne
    have hlt := Set.ncard_lt_card hne
    rw [hV] at hlt
    have h0 := Nat.eq_zero_of_dvd_of_lt hO hlt
    rw [Set.ncard_eq_zero] at h0
    exact (h0 ▸ MulAction.mem_orbit_self (M := P.1) v : v ∈ (∅ : Set V))
  refine ⟨P.1.map A.subtype, ?_, ?_, fun w => ?_⟩
  · rintro σ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
    exact ⟨k, by simpa using congrArg (fun y : P.1 => ((y : A) : Equiv.Perm V)) hk⟩
  · rintro σ ⟨x, hx, rfl⟩ i j hij
    exact (x.2 i j).2 hij
  · obtain ⟨p, hp⟩ := hOu ▸ Set.mem_univ w
    exact ⟨A.subtype p.1, Subgroup.mem_map_of_mem _ p.2, hp⟩

theorem sA {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 3 ≤ t) (hV : Fintype.card V = 2^t) (deg : ∀ v, G.degree v = 3)
    (ns : ∀ j : ℕ, 2 ≤ j → j < t → ¬ cycleGraph (2^j) ⊑ G)
    (σ : Equiv.Perm V) (hσ : ∀ i j, G.Adj i j → G.Adj (σ i) (σ j)) (k : ℕ) (hk : σ ^ (2^k) = 1)
    (u : V) (hu : G.Adj u (σ u)) : σ (σ u) = u := by
  obtain ⟨m, hm1, hp, hcyc⟩ := oc G σ hσ k hk u hu
  have hi : Function.Injective (fun i : Fin (Function.minimalPeriod σ u) => (⇑σ)^[i.val] u) :=
    fun i j h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 i.isLt)
      (Set.mem_Iio.2 j.isLt) h)
  have hle := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, hp, hV] at hle
  have hmt : m ≤ t := (Nat.pow_le_pow_iff_right (by norm_num)).1 hle
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · have hcl := Function.iterate_minimalPeriod (f := ⇑σ) (x := u)
    rw [hp, show m = 1 by omega] at hcl
    simpa using hcl
  · rcases Nat.lt_or_ge m t with h3 | h3
    · exact absurd (hcyc h2) (ns m h2 h3)
    · have hb : Function.Bijective
          (fun i : Fin (Function.minimalPeriod σ u) => (⇑σ)^[i.val] u) := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hi, ?_⟩
        rw [Fintype.card_fin, hp, hV, show m = t by omega]
      have := c4 G σ hσ u hu (deg u) fun w => by obtain ⟨i, hi⟩ := hb.2 w; exact ⟨i.val, hi⟩
      exact (ns 2 le_rfl (by omega) (by simpa using this)).elim

theorem core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 3 ≤ t) (hV : Fintype.card V = 2^t) (deg : ∀ v, G.degree v = 3)
    (conn : G.Preconnected) (tr : ∀ i j, ∃ f : G ≃g G, f i = j)
    (ns : ∀ j : ℕ, 2 ≤ j → j < t → ¬ cycleGraph (2^j) ⊑ G) : False := by
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, hV]; positivity
  obtain ⟨v⟩ := hne
  obtain ⟨Q, hQ2, aut, tQ⟩ := syl G t (by rw [Nat.card_eq_fintype_card, hV]) tr v
  have A : ∀ σ ∈ Q, ∀ u, G.Adj u (σ u) → σ (σ u) = u := by
    intro σ hσ u hu
    obtain ⟨k, hk⟩ := hQ2 σ hσ
    exact sA G t ht hV deg ns σ (aut σ hσ) k hk u hu
  have trQ : ∀ u w, ∃ s ∈ Q, s u = w := by
    intro u w
    obtain ⟨σ, hσ, rfl⟩ := tQ u
    obtain ⟨τ, hτ, rfl⟩ := tQ w
    exact ⟨τ * σ⁻¹, Q.mul_mem hτ (Q.inv_mem hσ), by simp⟩
  have fix : ∀ g ∈ Q, ∀ u w, g u = u → G.Adj u w → g w = w := by
    intro g hg u w hgu huw
    obtain ⟨s, hs, hsu⟩ := trQ u w
    have A1 := A s hs u (by rw [hsu]; exact huw)
    have A2 := A (s*g) (Q.mul_mem hs hg) u
      (by simp only [Equiv.Perm.mul_apply, hgu, hsu]; exact huw)
    simp only [Equiv.Perm.mul_apply, hgu, hsu] at A1 A2
    exact s.injective (A2.trans A1.symm)
  have reg : ∀ g ∈ Q, g v = v → g = 1 := by
    intro g hg hgv
    have prop : ∀ {x y : V} (p : G.Walk x y), g x = x → g y = y := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hx => ih (fix g hg _ _ hx h)
    ext w
    obtain ⟨p⟩ := conn v w
    simpa using prop p hgv
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := Finset.card_eq_three.1
    ((G.card_neighborFinset_eq_degree v).trans (deg v))
  have adj : ∀ w ∈ ({x, y, z} : Finset V), G.Adj v w := fun w hw => by
    rwa [← hN, mem_neighborFinset] at hw
  obtain ⟨a, ha, rfl⟩ := tQ x
  obtain ⟨b, hb, rfl⟩ := tQ y
  obtain ⟨c, hc, rfl⟩ := tQ z
  have inv : ∀ s ∈ Q, G.Adj v (s v) → s * s = 1 := fun s hs h =>
    reg _ (Q.mul_mem hs hs) (A s hs v h)
  have va := adj (a v) (by simp)
  have vb := adj (b v) (by simp)
  have vc := adj (c v) (by simp)
  have aa := inv a ha va
  have bb := inv b hb vb
  have cc := inv c hc vc
  have ord : ∀ p q : Equiv.Perm V, p ∈ Q → q ∈ Q → p * p = 1 → q * q = 1 →
      G.Adj v (p v) → G.Adj v (q v) → p v ≠ q v → orderOf (p*q) = 2^(t-1) := by
    intro p q hp hq hpp hqq hpv hqv hpq
    obtain ⟨cyc, le, o2⟩ := ac G Q aut v reg p q hp hq hpp hqq hpv hqv hpq
    obtain ⟨k, hk⟩ := hQ2 _ (Q.mul_mem hp hq)
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hk)
    rw [he] at cyc le o2 ⊢
    rw [hV, ← pow_succ'] at le
    have l1 := (Nat.pow_le_pow_iff_right (by norm_num)).1 le
    have : e ≠ 0 := by rintro rfl; norm_num at o2
    have l2 : ¬ e + 1 < t := fun hlt => ns (e+1) (by omega) hlt (by rw [pow_succ']; exact cyc)
    congr 1
    omega
  have oab := ord a b ha hb aa bb va vb hxy
  have oac := ord a c ha hc aa cc va vc hxz
  have obc := ord b c hb hc bb cc vb vc hyz
  have cardQ : Nat.card Q = 2^t := by
    rw [← hV, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (fun s : Q => (s : Equiv.Perm V) v) ⟨fun s s' h => ?_, fun w => ?_⟩
    · exact Subtype.ext (inv_mul_eq_one.1 (reg _ (Q.mul_mem (Q.inv_mem s.2) s'.2) (by
          simp only at h
          rw [Equiv.Perm.mul_apply, ← h]; simp)))
    · obtain ⟨s, hs, rfl⟩ := tQ w
      exact ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t-3, by omega⟩
  have o' : ∀ p q : Equiv.Perm V, ∀ hp : p ∈ Q, ∀ hq : q ∈ Q, orderOf (p*q) = 2^(s+3-1) →
      orderOf ((⟨p, hp⟩ : Q) * ⟨q, hq⟩) = 2 * 2^(s+1) := fun p q hp hq h => by
    rw [← orderOf_injective Q.subtype Subtype.coe_injective]
    exact h.trans (by rw [show s+3-1 = s+2 by omega]; ring)
  exact three (⟨a, ha⟩ : Q) ⟨b, hb⟩ ⟨c, hc⟩ (Subtype.ext aa) (Subtype.ext bb) (2^(s+1))
    (by rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega)
    (by rw [cardQ]; ring) (o' a b ha hb oab) (o' a c ha hc oac) (o' b c hb hc obc)

end E64v

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro t ht D _ deg mate inv chord edges trans _ _ _ noshort
  exfalso
  have conn : D.Preconnected := by
    refine SimpleGraph.cycleGraph_preconnected.mono ?_
    intro i j h
    exact (edges i j).2 (Or.inl h)
  exact E64v.core D t (by omega) (by simp) deg conn trans noshort
