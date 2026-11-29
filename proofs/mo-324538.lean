import OMAStatements.S_mo_324538
import Mathlib

/-!
For trivial `G` take `H = G`. Otherwise take the restricted wreath product
`H = (finitely supported maps ℤ → G) ⋊ ℤ`, with `ℤ` acting by shifts, and embed `G` as the
maps supported at `0`.
* Center: if `(n, k)` is central and `k ≠ 0`, commuting with the map `x` at `0` (`x ≠ 1`) gives
  `n(k) = n(k) x`. So `k = 0`; commuting with the shift gives `n(i - 1) = n(i)`, so `n` is
  constant, and finite support forces `n = 1`.
* Prime orders: an element of prime order `p` has trivial `ℤ`-part (`ℤ` is torsion-free), so it
  is a finitely supported map `n ≠ 1` with `n^p = 1`; any coordinate `n(i) ≠ 1` has order `p`.
-/

open OMA.S_mo_324538

namespace OMA.MO324538

variable (G : Type*) [Group G]

/-- Finitely supported maps `ℤ → G`. -/
def N : Subgroup (ℤ → G) where
  carrier := {f | (Function.mulSupport f).Finite}
  one_mem' := by
    show (Function.mulSupport (1 : ℤ → G)).Finite
    simp
  mul_mem' := by
    intro a b ha hb
    exact (Set.Finite.union ha hb).subset (Function.mulSupport_mul a b)
  inv_mem' := by
    intro a ha
    show (Function.mulSupport a⁻¹).Finite
    rw [Function.mulSupport_inv]
    exact ha

theorem shift_mem (k : ℤ) (f : ℤ → G) (hf : f ∈ N G) : (fun i => f (i - k)) ∈ N G := by
  show (Function.mulSupport fun i => f (i - k)).Finite
  have : (Function.mulSupport fun i => f (i - k)) =
      (fun i => i - k) ⁻¹' Function.mulSupport f := rfl
  rw [this]
  exact Set.Finite.preimage (fun a _ b _ h => sub_left_injective h) hf

/-- The shift by `k`. -/
def shift (k : ℤ) : N G ≃* N G where
  toFun f := ⟨fun i => f.1 (i - k), shift_mem G k f.1 f.2⟩
  invFun f := ⟨fun i => f.1 (i - -k), shift_mem G (-k) f.1 f.2⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_mul' f g := by ext i; rfl

/-- The shift action of `ℤ`. -/
def shiftHom : Multiplicative ℤ →* MulAut (N G) where
  toFun k := shift G (Multiplicative.toAdd k)
  map_one' := by ext f i; simp [shift]
  map_mul' a b := by ext f i; simp [shift, sub_sub]

/-- The embedding of `G` as the maps supported at `0`. -/
def δ : G →* N G :=
  (MonoidHom.mulSingle (fun _ : ℤ => G) 0).codRestrict (N G) (fun g => by
    show (Function.mulSupport (Pi.mulSingle (0 : ℤ) g)).Finite
    exact (Set.finite_singleton 0).subset Pi.mulSupport_mulSingle_subset)

theorem δ_apply (g : G) (i : ℤ) : ((δ G g : N G) : ℤ → G) i = (Pi.mulSingle (0 : ℤ) g : ℤ → G) i := rfl

theorem δ_injective : Function.Injective (δ G) := by
  intro a b h
  have := congrArg (fun m : N G => (m : ℤ → G) 0) h
  simpa [δ_apply] using this

abbrev W := N G ⋊[shiftHom G] Multiplicative ℤ

theorem left_mul (a b : W G) :
    (((a * b).left : N G) : ℤ → G) =
      (a.left : ℤ → G) * (((shiftHom G a.right) b.left : N G) : ℤ → G) := rfl

theorem shiftHom_apply (k : Multiplicative ℤ) (f : N G) (i : ℤ) :
    (((shiftHom G k) f : N G) : ℤ → G) i = (f : ℤ → G) (i - Multiplicative.toAdd k) := rfl

theorem center_trivial [Nontrivial G] : Subgroup.center (W G) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  rw [Subgroup.mem_bot]
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hk : z.right = 1 := by
    by_contra hk
    have hk0 : Multiplicative.toAdd z.right ≠ 0 := by
      intro h0; apply hk
      rw [← ofAdd_toAdd z.right, h0]; rfl
    have h := hz (SemidirectProduct.inl (δ G x))
    have h1 : (((SemidirectProduct.inl (δ G x) * z).left : N G) : ℤ → G)
        (Multiplicative.toAdd z.right) =
        (((z * SemidirectProduct.inl (δ G x)).left : N G) : ℤ → G) (Multiplicative.toAdd z.right) := by
      rw [h]
    have e1 : (((SemidirectProduct.inl (δ G x) * z).left : N G) : ℤ → G)
        (Multiplicative.toAdd z.right) = (Pi.mulSingle (0 : ℤ) x : ℤ → G) (Multiplicative.toAdd z.right) *
        ((z.left : N G) : ℤ → G) (Multiplicative.toAdd z.right - 0) := rfl
    have e2 : (((z * SemidirectProduct.inl (δ G x)).left : N G) : ℤ → G)
        (Multiplicative.toAdd z.right) = ((z.left : N G) : ℤ → G) (Multiplicative.toAdd z.right) *
        (Pi.mulSingle (0 : ℤ) x : ℤ → G) (Multiplicative.toAdd z.right - Multiplicative.toAdd z.right) := rfl
    rw [e1, e2, sub_zero, sub_self, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hk0, one_mul] at h1
    have h2 : ((z.left : N G) : ℤ → G) (Multiplicative.toAdd z.right) * 1 =
        ((z.left : N G) : ℤ → G) (Multiplicative.toAdd z.right) * x := by
      rw [mul_one]; exact h1
    exact hx (mul_left_cancel h2).symm
  have hshift : ∀ i, ((z.left : N G) : ℤ → G) (i - 1) = ((z.left : N G) : ℤ → G) i := by
    intro i
    have h := hz (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
    have h1 : (((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) * z).left : N G) : ℤ → G) i =
        (((z * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))).left : N G) : ℤ → G) i := by
      rw [h]
    have e1 : (((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) * z).left : N G) : ℤ → G) i
        = 1 * ((z.left : N G) : ℤ → G) (i - 1) := rfl
    have e2 : (((z * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))).left : N G) : ℤ → G) i
        = ((z.left : N G) : ℤ → G) i * 1 := rfl
    rw [e1, e2, one_mul, mul_one] at h1
    exact h1
  have hc : ∀ i : ℤ, ((z.left : N G) : ℤ → G) i = ((z.left : N G) : ℤ → G) 0 := by
    intro i
    refine Int.induction_on i rfl ?_ ?_
    · intro j ih
      rw [← hshift ((j : ℤ) + 1), add_sub_cancel_right, ih]
    · intro j ih
      rw [hshift (-(j : ℤ)), ih]
  have h0 : ((z.left : N G) : ℤ → G) 0 = 1 := by
    by_contra h0
    have hfin : (Function.mulSupport ((z.left : N G) : ℤ → G)).Finite := z.left.2
    have huniv : Function.mulSupport ((z.left : N G) : ℤ → G) = Set.univ := by
      ext i
      simp only [Function.mem_mulSupport, Set.mem_univ, iff_true]
      rw [hc i]; exact h0
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hleft : z.left = 1 := by
    ext i
    rw [hc i, h0]
    rfl
  exact SemidirectProduct.ext (by rw [hleft]; rfl) (by rw [hk]; rfl)

theorem orders (p : ℕ) (h : W G) (hp : p.Prime) (ho : orderOf h = p) :
    ∃ g : G, orderOf g = p := by
  have := Fact.mk hp
  have hpow : h ^ p = 1 := ho ▸ pow_orderOf_eq_one h
  have hne : h ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ho
    exact hp.one_lt.ne ho
  have hr : h.right = 1 := by
    have e := map_pow (SemidirectProduct.rightHom : W G →* Multiplicative ℤ) h p
    rw [hpow, map_one] at e
    change 1 = h.right ^ p at e
    have e2 : Multiplicative.toAdd (h.right ^ p) = 0 := by rw [← e]; rfl
    rw [toAdd_pow, nsmul_eq_mul] at e2
    have e3 : Multiplicative.toAdd h.right = 0 := by
      rcases mul_eq_zero.mp e2 with h0 | h0
      · exact absurd (by exact_mod_cast h0 : p = 0) hp.ne_zero
      · exact h0
    rw [← ofAdd_toAdd h.right, e3]; rfl
  have hh : h = SemidirectProduct.inl h.left :=
    SemidirectProduct.ext rfl (by rw [hr]; rfl)
  have hn1 : h.left ^ p = 1 := by
    apply SemidirectProduct.inl_injective (φ := shiftHom G)
    rw [map_pow, ← hh, hpow, map_one]
  have hnne : h.left ≠ 1 := by
    intro h1; apply hne; rw [hh, h1, map_one]
  have hex : ∃ i, ((h.left : N G) : ℤ → G) i ≠ 1 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply hnne
    ext i
    exact hc i
  obtain ⟨i, hi⟩ := hex
  refine ⟨((h.left : N G) : ℤ → G) i, orderOf_eq_prime ?_ hi⟩
  have := congrArg (fun m : N G => (m : ℤ → G) i) hn1
  simpa using this

end OMA.MO324538

open OMA.MO324538 in
theorem OMA.solution : type_of% @OMA.S_mo_324538.main := by
  intro G _
  by_cases hG : Nontrivial G
  · refine ⟨W G, inferInstance, (SemidirectProduct.inl).comp (δ G), ?_, center_trivial G, ?_⟩
    · exact SemidirectProduct.inl_injective.comp (δ_injective G)
    · intro p h hp ho
      exact orders G p h hp ho
  · rw [not_nontrivial_iff_subsingleton] at hG
    refine ⟨G, inferInstance, MonoidHom.id G, Function.injective_id, ?_, ?_⟩
    · exact eq_bot_iff.mpr (fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim x 1))
    · intro p h _ ho
      exact ⟨h, ho⟩
