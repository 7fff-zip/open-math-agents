import FormalConjectures.ErdosProblems.«70»

-- Problem: The relation at $\omega_1$
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/70.lean:178 (declaration Erdos70.erdos_70.variants.omega_one)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

/-!
# Disproof of `Erdos70.erdos_70.variants.omega_one`

The variant asks for `𝔠.ord → (ω₁, n)³₂` for every `n ≥ 2`, where `𝔠.ord` is the initial ordinal
of the continuum. This fails in ZFC already for `n = 4`:

Fix an injection `f : 𝔠.ord.ToType → ℝ`. Colour a triple `x < y < z` blue iff it is a *peak*,
`f x < f y > f z`, and red otherwise.
* No blue 4-set: for `y₀ < y₁ < y₂ < y₃`, the peak `y₀ y₁ y₂` gives `f y₂ < f y₁` and the peak
  `y₁ y₂ y₃` gives `f y₁ < f y₂`.
* No red set of type `ω₁`: on a peak-free set `H`, every point is either below all earlier values or
  below all later values, so `H = A ∪ B` with `f` strictly antitone on `A` and strictly monotone on
  `B`. A well-ordered set on which a real function is strictly monotone is countable (each point is
  separated from the values at later points by the value at its successor), so `H` is countable,
  while a set of order type `ω₁` has cardinality `ℵ₁`.
-/

open Cardinal Ordinal Set
open scoped Cardinal

namespace OMA.Erdos70OmegaOne

universe u

/-- A real-valued function that is strictly monotone on a subset of a well-order is
supported on a countable set. -/
theorem countable_of_strictMonoOn {W : Type u} [LinearOrder W] [WellFoundedLT W] (g : W → ℝ)
    (S : Set W) (hg : StrictMonoOn g S) : S.Countable := by
  refine (countable_image_lt_image_Ioi_within S g).mono fun x hx => ?_
  refine ⟨hx, ?_⟩
  by_cases h : ∃ y ∈ S, x < y
  · obtain ⟨m, ⟨hm, hxm⟩, hmin⟩ := wellFounded_lt.has_min {y | y ∈ S ∧ x < y} h
    exact ⟨g m, hg hx hm hxm, fun y hy hxy => hg.monotoneOn hm hy (not_lt.1 (hmin y ⟨hy, hxy⟩))⟩
  · exact ⟨g x + 1, by linarith, fun y hy hxy => (h ⟨y, hy, hxy⟩).elim⟩

section colouring

variable {T : Type u} [LinearOrder T] (f : T → ℝ)

/-- `y` is a peak of the increasing triple `x < y < z`. -/
def pk (x y z : T) : Prop := x < y ∧ y < z ∧ f x < f y ∧ f z < f y

/-- Blue: the three points, in increasing order, form a peak. -/
def blue (a b c : T) : Prop :=
  pk f a b c ∨ pk f a c b ∨ pk f b a c ∨ pk f b c a ∨ pk f c a b ∨ pk f c b a

lemma blue_sorted {a b c : T} (hab : a < b) (hbc : b < c) (h : ¬¬blue f a b c) :
    f a < f b ∧ f c < f b := by
  unfold blue pk at h
  rcases not_not.1 h with ⟨_, _, h3, h4⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ |
      ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
  · exact ⟨h3, h4⟩
  all_goals exfalso; order

/-- No 4-element set is blue. -/
lemma no_blue_four (s : Set T) (hs : #s = (4 : ℕ))
    (hblue : s.Triplewise (fun x y z => ¬ ¬ blue f x y z)) : False := by
  obtain ⟨t, rfl, ht⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 hs
  let e := t.orderEmbOfFin ht
  have m : ∀ i, e i ∈ (t : Set T) := t.orderEmbOfFin_mem ht
  have a : e 0 < e 1 := e.strictMono (by decide)
  have b : e 1 < e 2 := e.strictMono (by decide)
  have c : e 2 < e 3 := e.strictMono (by decide)
  linarith [(blue_sorted f a b (hblue (m 0) (m 1) (m 2) a.ne b.ne (a.trans b).ne)).2,
    (blue_sorted f b c (hblue (m 1) (m 2) (m 3) b.ne c.ne (b.trans c).ne)).1]

/-- A peak-free set for an injective `f` is countable when `T` is well-ordered. -/
lemma countable_of_red [WellFoundedLT T] (hf : Function.Injective f) (s : Set T)
    (hred : s.Triplewise (fun x y z => ¬ blue f x y z)) : s.Countable := by
  refine ((countable_of_strictMonoOn (-f ·) {y | y ∈ s ∧ ∀ x ∈ s, x < y → f y < f x}
    fun a ha b hb hab => neg_lt_neg (hb.2 a ha.1 hab)).union (countable_of_strictMonoOn f
    {y | y ∈ s ∧ ∀ z ∈ s, y < z → f y < f z} fun a ha b hb hab => ha.2 b hb.1 hab)).mono
    fun y hy => by_contra fun hc => ?_
  simp only [mem_union, mem_ofPred_eq, hy, true_and, not_or, not_forall, not_lt] at hc
  obtain ⟨⟨x, hx, hxy, hfx⟩, z, hz, hyz, hfz⟩ := hc
  exact hred hx hy hz hxy.ne hyz.ne (hxy.trans hyz).ne
    (Or.inl ⟨hxy, hyz, hfx.lt_of_ne (hf.ne hxy.ne), hfz.lt_of_ne (hf.ne hyz.ne')⟩)

end colouring

/-- `𝔠.ord ↛ (ω₁, 4)³₂`. -/
theorem not_ramsey_four :
    ¬ Erdos70.OrdinalCardinalRamsey3 (Cardinal.continuum.{u}).ord (Cardinal.aleph.{u} 1).ord (4 : ℕ) := by
  intro h
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1
    (show lift.{0} #((Cardinal.continuum.{u}).ord.ToType) ≤ lift.{u} #ℝ by simp)
  rcases h (fun x y z => ¬ blue f x y z) (fun x y z _ _ _ => by
      simp only [blue]; constructor <;> constructor <;> intro h h' <;> apply h <;> tauto) with
    ⟨s, hs, hred⟩ | ⟨s, hs, hblue⟩
  · have := Ordinal.card_type (α := s) (· < ·)
    rw [hs, card_ord] at this
    exact not_le.2 aleph0_lt_aleph_one (this ▸ (countable_of_red f f.injective s hred).le_aleph0)
  · exact no_blue_four f s hs hblue

end OMA.Erdos70OmegaOne

theorem OMA.disproof : ¬ (type_of% @Erdos70.erdos_70.variants.omega_one) := by
  intro h
  exact OMA.Erdos70OmegaOne.not_ramsey_four (h 4 (by norm_num))
