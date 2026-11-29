import OMAStatements.S_mo_176510
import Mathlib

namespace MO176510

open OMA.S_mo_176510 Module

universe u v

variable {k : Type u} [Field k]

lemma mem_invLimit {W : ℕ → Type v} [∀ n, AddCommGroup (W n)] [∀ n, Module k (W n)]
    (g : ∀ n, W (n + 1) →ₗ[k] W n) (x : ∀ n, W n) :
    x ∈ invLimit k W g ↔ ∀ n, g n (x (n + 1)) = x n := by
  simp [invLimit, Submodule.mem_iInf, sub_eq_zero]

lemma factor {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : M →ₗ[k] N) (ψ : M →ₗ[k] k) (h : LinearMap.ker g ≤ LinearMap.ker ψ) :
    ∃ χ : N →ₗ[k] k, χ ∘ₗ g = ψ := by
  set g' := (LinearMap.ker g).liftQ g le_rfl
  have hinj : LinearMap.ker g' = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective g' hinj
  refine ⟨(LinearMap.ker g).liftQ ψ h ∘ₗ l, ?_⟩
  ext x
  have : l (g x) = Submodule.Quotient.mk x := by
    have := congrArg (fun F => F (Submodule.Quotient.mk (p := LinearMap.ker g) x)) hl
    simpa [g'] using this
  simp [this]

lemma eval_of_vanish {M : Type*} [AddCommGroup M] [Module k M] (S : Submodule k M)
    [FiniteDimensional k S] (φ : Dual k (Dual k M))
    (h : ∀ ξ ∈ S.dualAnnihilator, φ ξ = 0) : ∃ x : M, ∀ ξ, φ ξ = ξ x := by
  have hk : LinearMap.ker S.dualRestrict ≤ LinearMap.ker φ := by
    intro ξ hξ
    rw [Submodule.dualRestrict_ker_eq_dualAnnihilator] at hξ
    exact h ξ hξ
  obtain ⟨χ, hχ⟩ := factor _ φ hk
  obtain ⟨s, hs⟩ := (Module.evalEquiv k S).surjective χ
  refine ⟨(s : M), fun ξ => ?_⟩
  rw [← hχ, ← hs]
  simp [Submodule.dualRestrict_apply]

lemma indep_chain {W : Type*} [AddCommGroup W] [Module k W] (I : ℕ → Submodule k W)
    (hI : Antitone I) (js : ℕ → ℕ) (hjs : StrictMono js) (w : ℕ → W)
    (hw1 : ∀ i, w i ∈ I (js i)) (hw2 : ∀ i, w i ∉ I (js (i + 1))) : LinearIndependent k w := by
  rw [linearIndependent_iff']
  intro s
  refine Finset.induction_on_min s (by simp) ?_
  intro a s hmin ih
  · intro g hg i hi
    have ha : a ∉ s := fun h => lt_irrefl a (hmin a h)
    rw [Finset.sum_insert ha] at hg
    have hmem : ∑ x ∈ s, g x • w x ∈ I (js (a + 1)) := by
      refine Submodule.sum_mem _ (fun x hx => Submodule.smul_mem _ _ ?_)
      exact hI (hjs.monotone (hmin x hx)) (hw1 x)
    have hga : g a = 0 := by
      by_contra hne
      have h1 : g a • w a ∈ I (js (a + 1)) := by
        have : g a • w a = -(∑ x ∈ s, g x • w x) := eq_neg_of_add_eq_zero_left hg
        rw [this]; exact Submodule.neg_mem _ hmem
      exact hw2 a ((Submodule.smul_mem_iff _ hne).mp h1)
    rw [hga, zero_smul, zero_add] at hg
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h]; exact hga
    · exact ih g hg i h

lemma stabilizes {W : Type*} [AddCommGroup W] [Module k W] (I : ℕ → Submodule k W)
    (hI : Antitone I) (A : Submodule k (Dual k W)) (hA : ∀ ξ ∈ A, ∃ j, ∀ x ∈ I j, ξ x = 0)
    [FiniteDimensional k (Dual k W ⧸ A)] : ∃ J, ∀ j, J ≤ j → I j = I J := by
  by_contra hne
  push Not at hne
  choose nx hnx1 hnx2 using hne
  have hlt : ∀ J, I (nx J) < I J := fun J => lt_of_le_of_ne (hI (hnx1 J)) (hnx2 J)
  have hgt : ∀ J, J < nx J := fun J =>
    lt_of_le_of_ne (hnx1 J) (fun h => (hnx2 J) (by rw [← h]))
  let js : ℕ → ℕ := fun i => Nat.rec 0 (fun _ j => nx j) i
  have hjs_succ : ∀ i, js (i + 1) = nx (js i) := fun i => rfl
  have hjs : StrictMono js := strictMono_nat_of_lt_succ (fun i => by rw [hjs_succ]; exact hgt _)
  have hex : ∀ i, ∃ x ∈ I (js i), x ∉ I (js (i + 1)) := fun i => by
    rw [hjs_succ]; exact SetLike.exists_of_lt (hlt _)
  choose w hw1 hw2 using hex
  have hli := indep_chain I hI js hjs w hw1 hw2
  set N := Module.finrank k (Dual k W ⧸ A) + 1
  let b := Basis.span hli
  have hβ : ∀ r : Fin N, ∃ β : Dual k W, ∀ i, β (w i) = if i % N = r.1 then 1 else 0 := by
    intro r
    obtain ⟨β, hβ⟩ := LinearMap.exists_extend (b.constr k (fun i => if i % N = r.1 then (1 : k) else 0))
    refine ⟨β, fun i => ?_⟩
    have h1 := congrArg (fun F => F (b i)) hβ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.constr_basis] at h1
    rw [← h1, Basis.span_apply]
  choose β hβ using hβ
  have hind : LinearIndependent k (fun r : Fin N => Submodule.Quotient.mk (p := A) (β r)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hsum : ∑ r, g r • β r ∈ A := by
      have h0 : A.mkQ (∑ r, g r • β r) = 0 := by
        rw [map_sum]; simpa using hg
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨j, hj⟩ := hA _ hsum
    have hi : w (N * j + r.1) ∈ I j :=
      hI (le_trans (by nlinarith [r.2]) (hjs.le_apply)) (hw1 _)
    have := hj _ hi
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, hβ, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    have hmod : (N * j + r.1) % N = r.1 := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt r.2
    rw [Finset.sum_eq_single r] at this
    · simpa [hmod] using this
    · intro r' _ hr'
      rw [hmod, if_neg (fun h => hr' (Fin.ext h.symm))]
    · simp
  have := hind.fintype_card_le_finrank
  simp [N] at this

section tower

variable {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
  (f : ∀ n, V (n + 1) →ₗ[k] V n)

def G (n m : ℕ) (h : n ≤ m) : V m →ₗ[k] V n :=
  Nat.leRecOn (C := fun m => V m →ₗ[k] V n) h (fun {j} g => g ∘ₗ f j) LinearMap.id

lemma G_self (n : ℕ) (h : n ≤ n) : G f n n h = LinearMap.id := Nat.leRecOn_self _

lemma G_succ (n m : ℕ) (h : n ≤ m) (h2 : n ≤ m + 1) : G f n (m + 1) h2 = G f n m h ∘ₗ f m :=
  Nat.leRecOn_succ h _

lemma G_trans (n m p : ℕ) (h1 : n ≤ m) (h2 : m ≤ p) (h3 : n ≤ p) :
    G f n p h3 = G f n m h1 ∘ₗ G f m p h2 := by
  induction p, h2 using Nat.le_induction with
  | base => rw [G_self]; rfl
  | succ p hmp ih =>
    rw [G_succ f n p (h1.trans hmp), G_succ f m p hmp, ih (h1.trans hmp)]
    rfl

lemma G_one (n : ℕ) (h : n ≤ n + 1) : G f n (n + 1) h = f n := by
  rw [G_succ f n n le_rfl, G_self]; rfl

lemma G_left (n m : ℕ) (h1 : n + 1 ≤ m) (h : n ≤ m) : G f n m h = f n ∘ₗ G f (n + 1) m h1 := by
  rw [G_trans f n (n + 1) m (Nat.le_succ n) h1, G_one]

lemma vanish_mono (n p p' : ℕ) (h : n ≤ p) (h' : p ≤ p') (ξ : Dual k (V n))
    (hξ : ξ ∘ₗ G f n p h = 0) : ξ ∘ₗ G f n p' (h.trans h') = 0 := by
  rw [G_trans f n p p' h h', ← LinearMap.comp_assoc, hξ, LinearMap.zero_comp]

def A (n : ℕ) : Submodule k (Dual k (V n)) where
  carrier := {ξ | ∃ p, ∃ h : n ≤ p, ξ ∘ₗ G f n p h = 0}
  zero_mem' := ⟨n, le_rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨max p q, hp.trans (le_max_left _ _), ?_⟩
    rw [LinearMap.add_comp, vanish_mono f n p _ hp (le_max_left _ _) a ha,
      vanish_mono f n q _ hq (le_max_right _ _) b hb, add_zero]
  smul_mem' := by
    rintro c a ⟨p, hp, ha⟩
    exact ⟨p, hp, by rw [LinearMap.smul_comp, ha, smul_zero]⟩

lemma compat_iter (Φ : ∀ n, Dual k (Dual k (V n)))
    (hΦ : ∀ n (ξ : Dual k (V n)), Φ (n + 1) (ξ ∘ₗ f n) = Φ n ξ) (n p : ℕ) (h : n ≤ p)
    (ξ : Dual k (V n)) : Φ p (ξ ∘ₗ G f n p h) = Φ n ξ := by
  induction p, h using Nat.le_induction with
  | base => rw [G_self]; rfl
  | succ p hnp ih =>
    rw [G_succ f n p hnp, ← LinearMap.comp_assoc, hΦ, ih]

lemma vanish_A (Φ : ∀ n, Dual k (Dual k (V n)))
    (hΦ : ∀ n (ξ : Dual k (V n)), Φ (n + 1) (ξ ∘ₗ f n) = Φ n ξ) (n : ℕ) :
    ∀ ξ ∈ A f n, Φ n ξ = 0 := by
  rintro ξ ⟨p, hp, hξ⟩
  rw [← compat_iter f Φ hΦ n p hp, hξ, map_zero]

lemma step (m : ℕ) (ψ : Dual k (Dual k (V m))) (hψ : ∀ ξ ∈ A f m, ψ ξ = 0) :
    ∃ ψ' : Dual k (Dual k (V (m + 1))), (∀ ξ ∈ A f (m + 1), ψ' ξ = 0) ∧
      ∀ ξ : Dual k (V m), ψ' (ξ ∘ₗ f m) = ψ ξ := by
  set g := (A f (m + 1)).mkQ ∘ₗ (f m).dualMap
  have hk : LinearMap.ker g ≤ LinearMap.ker ψ := by
    intro ξ hξ
    simp only [LinearMap.mem_ker, g, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hξ
    obtain ⟨p, hp, hp0⟩ := hξ
    apply hψ
    refine ⟨p, (Nat.le_succ m).trans hp, ?_⟩
    rw [G_left f m p hp]
    exact hp0
  obtain ⟨χ, hχ⟩ := factor g ψ hk
  refine ⟨χ ∘ₗ (A f (m + 1)).mkQ, fun ξ hξ => ?_, fun ξ => ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero _).mpr hξ]
  · rw [← hχ]; rfl

lemma ext_exists (n : ℕ) (ψ : Dual k (Dual k (V n))) (hψ : ∀ ξ ∈ A f n, ψ ξ = 0) :
    ∃ Φ : ∀ m, Dual k (Dual k (V m)),
      (∀ m (ξ : Dual k (V m)), Φ (m + 1) (ξ ∘ₗ f m) = Φ m ξ) ∧ Φ n = ψ := by
  choose stepf hstep1 hstep2 using step f
  let up : ∀ m, n ≤ m → {φ : Dual k (Dual k (V m)) // ∀ ξ ∈ A f m, φ ξ = 0} :=
    fun m h => Nat.leRecOn (C := fun m => {φ : Dual k (Dual k (V m)) // ∀ ξ ∈ A f m, φ ξ = 0})
      h (fun {j} s => ⟨stepf j s.1 s.2, hstep1 j s.1 s.2⟩) ⟨ψ, hψ⟩
  have up_self : (up n le_rfl).1 = ψ := by
    simp only [up]; rw [Nat.leRecOn_self]
  have up_succ : ∀ m (h : n ≤ m) (h2 : n ≤ m + 1),
      (up (m + 1) h2).1 = stepf m (up m h).1 (up m h).2 := by
    intro m h h2
    simp only [up]; rw [Nat.leRecOn_succ h]
  let Φ : ∀ m, Dual k (Dual k (V m)) := fun m =>
    if h : n ≤ m then (up m h).1 else (G f m n (by omega)).dualMap.dualMap ψ
  refine ⟨Φ, fun m ξ => ?_, ?_⟩
  · by_cases hm : n ≤ m
    · have h2 : n ≤ m + 1 := hm.trans (Nat.le_succ m)
      simp only [Φ, dif_pos hm, dif_pos h2]
      rw [up_succ m hm h2, hstep2]
    · by_cases hm1 : n = m + 1
      · subst hm1
        simp only [Φ, dif_pos le_rfl, dif_neg hm, up_self]
        rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply', G_one]
      · have h3 : ¬ n ≤ m + 1 := by omega
        simp only [Φ, dif_neg hm, dif_neg h3]
        rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply',
          LinearMap.dualMap_apply', G_left f m n (by omega), LinearMap.comp_assoc]
  · simp only [Φ, dif_pos le_rfl, up_self]

end tower

theorem solution' : type_of% @OMA.S_mo_176510.main := by
  intro k _ V _ _ f hfin
  set LL := invLimit k (fun n => Dual k (Dual k (V n))) (fun n => (f n).dualMap.dualMap)
  have hLL : ∀ Φ : ∀ n, Dual k (Dual k (V n)), Φ ∈ LL ↔
      ∀ n (ξ : Dual k (V n)), Φ (n + 1) (ξ ∘ₗ f n) = Φ n ξ := by
    intro Φ
    rw [mem_invLimit]
    refine ⟨fun h n ξ => ?_, fun h n => ?_⟩
    · rw [← h n]; rfl
    · ext ξ; exact h n ξ
  let ι : invLimit k V f →ₗ[k] LL :=
    { toFun := fun x => ⟨fun n => Dual.eval k (V n) (x.1 n), by
        rw [hLL]
        intro n ξ
        have := (mem_invLimit f x.1).mp x.2 n
        simp [← this]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hinj : Function.Injective ι := by
    intro x y hxy
    apply Subtype.ext; funext n
    have := congrArg (fun Φ : LL => Φ.1 n) hxy
    exact Module.eval_apply_injective k this
  have hsurj : Function.Surjective ι := by
    rintro ⟨Φ, hΦ⟩
    have hΦ' := (hLL Φ).mp hΦ
    have key : ∀ n, ∃ x : V n, ∀ ξ : Dual k (V n), Φ n ξ = ξ x := by
      intro n
      let pr : LL →ₗ[k] Dual k (Dual k (V n)) := (LinearMap.proj n) ∘ₗ LL.subtype
      have hQ : (A f n).dualAnnihilator ≤ LinearMap.range pr := by
        intro ψ hψ
        rw [Submodule.mem_dualAnnihilator] at hψ
        obtain ⟨Ψ, hΨ1, hΨ2⟩ := ext_exists f n ψ hψ
        exact ⟨⟨Ψ, (hLL Ψ).mpr hΨ1⟩, hΨ2⟩
      have : FiniteDimensional k (A f n).dualAnnihilator :=
        Submodule.finiteDimensional_of_le hQ
      have : FiniteDimensional k (Dual k (V n) ⧸ A f n) :=
        Submodule.finite_dualAnnihilator_iff.mp inferInstance
      let I : ℕ → Submodule k (V n) := fun j =>
        LinearMap.range (G f n (n + j) (Nat.le_add_right n j))
      have hI : Antitone I := by
        apply antitone_nat_of_succ_le
        intro j
        rintro _ ⟨y, rfl⟩
        refine ⟨f (n + j) y, ?_⟩
        change _ = G f n (n + j + 1) _ y
        rw [G_succ f n (n + j) (Nat.le_add_right n j)]
        rfl
      have hA : ∀ ξ ∈ A f n, ∃ j, ∀ x ∈ I j, ξ x = 0 := by
        rintro ξ ⟨p, hp, hξ⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
        refine ⟨j, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact congrArg (fun F => F y) hξ
      obtain ⟨J, hJ⟩ := stabilizes I hI (A f n) hA
      have hS : ∀ x ∈ I J, ∀ ξ ∈ A f n, ξ x = 0 := by
        rintro x hx ξ ⟨p, hp, hξ⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
        have hx' : x ∈ I (max j J) := by rw [hJ _ (le_max_right _ _)]; exact hx
        obtain ⟨y, rfl⟩ := hx'
        have := vanish_mono f n (n + j) (n + max j J) hp (by omega) ξ hξ
        exact congrArg (fun F => F y) this
      let ev : I J →ₗ[k] (A f n).dualAnnihilator :=
        { toFun := fun x => ⟨Dual.eval k (V n) x.1, by
            rw [Submodule.mem_dualAnnihilator]
            intro ξ hξ
            exact hS x.1 x.2 ξ hξ⟩
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp }
      have hev : Function.Injective ev := by
        intro x y hxy
        apply Subtype.ext
        have := congrArg Subtype.val hxy
        exact Module.eval_apply_injective k this
      have : FiniteDimensional k (I J) := by
        exact FiniteDimensional.of_injective (V₂ := (A f n).dualAnnihilator) ev hev
      refine eval_of_vanish (I J) (Φ n) (fun ξ hξ => ?_)
      rw [Submodule.mem_dualAnnihilator] at hξ
      apply vanish_A f Φ hΦ' n
      refine ⟨n + J, Nat.le_add_right n J, ?_⟩
      ext y
      exact hξ _ ⟨y, rfl⟩
    choose x hx using key
    have hxc : x ∈ invLimit k V f := by
      rw [mem_invLimit]
      intro n
      apply Module.eval_apply_injective k
      ext ξ
      simp only [Dual.eval_apply]
      rw [← hx n, ← hΦ' n, hx (n + 1)]
      rfl
    refine ⟨⟨x, hxc⟩, ?_⟩
    apply Subtype.ext
    funext n
    ext ξ
    simp [ι, hx n]
  exact ⟨LinearEquiv.ofBijective ι ⟨hinj, hsurj⟩⟩

end MO176510

theorem OMA.solution : type_of% @OMA.S_mo_176510.main := MO176510.solution'
