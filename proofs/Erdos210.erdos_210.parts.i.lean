import FormalConjectures.ErdosProblems.«210»

/-
The core of this file (namespace E210P) is adapted from the formalization of the linear ep
bound n <= 10 f(n) for Erdős Problem 210 in https://github.com/plby/lean-proofs
(src/latest/ErdosProblems/Erdos210.lean), credited there to its formal authors.
Informal results: T. S. Motzkin; L. M. Kelly and W. O. J. Moser. The upper bound comes from the
formal-conjectures near-pencil construction. The bridge between the coordinate model of the plane
and EuclideanSpace with affine-span lines (namespace OMA210Bridge) is new.
-/


open scoped Topology

noncomputable section

namespace E210P

/-- The concrete real affine plane used in Problem 210. -/
abbrev eo := ℝ × ℝ

/-- The signed twice-area determinant of the ordered triple `a,b,c`. -/
def en (a b c : eo) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Concrete collinearity of three planar points. -/
def ec (a b c : eo) : Prop := en a b c = 0

lemma bz (a b : eo) : ec a a b := by
  simp [ec, en]

lemma br (a b : eo) : ec a b b := by
  simp only [ec, en]
  ring

lemma ca {a b c : eo} : ec a b c ↔ ec b a c := by
  simp only [ec, en]
  constructor <;> intro h <;> nlinarith

/-- A two-element finset is an ordinary pair when its joining line contains no
other point of `P`.  Counting these finsets counts geometric ordinary lines:
an ordinary line has exactly one two-element intersection with `P`. -/
def dn (P e : Finset eo) : Prop :=
  e.card = 2 ∧ e ⊆ P ∧
    ∀ ⦃a⦄, a ∈ e → ∀ ⦃b⦄, b ∈ e → a ≠ b →
      ∀ ⦃c⦄, c ∈ P → ec a b c → c ∈ e

/-- The finset of ordinary lines, represented by their two incident points. -/
def dv (P : Finset eo) : Finset (Finset eo) :=
  by
    classical
    exact P.powersetCard 2 |>.filter (dn P)

/-- The number of ordinary lines determined by `P`. -/
def du (P : Finset eo) : ℕ := (dv P).card

@[simp] lemma cw {P e : Finset eo} :
    e ∈ dv P ↔ dn P e := by
  classical
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2
  · intro he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨he.2.1, he.1⟩, he⟩

lemma cx {P e : Finset eo} (he : e ∈ dv P) : e.card = 2 :=
  (cw.mp he).1

/-- Ordinary partners of a point; its cardinality is the usual eq of the point. -/
def de (P : Finset eo) (p : eo) : Finset eo :=
  P.filter fun q ↦ q ≠ p ∧ {p, q} ∈ dv P

/-- The number of ordinary lines through a point. -/
def eq (P : Finset eo) (p : eo) : ℕ := (de P p).card

@[simp] lemma cf {P : Finset eo} {p q : eo} :
    q ∈ de P p ↔ q ∈ P ∧ q ≠ p ∧ {p, q} ∈ dv P := by
  simp [de]

/-- Squared Euclidean length of the vector from `a` to `b`. -/
def el (a b : eo) : ℝ :=
  (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

lemma dz {a b : eo} (hab : a ≠ b) : 0 < el a b := by
  rw [el]
  have hcoord : b.1 ≠ a.1 ∨ b.2 ≠ a.2 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hab (Prod.ext h.1.symm h.2.symm)
  rcases hcoord with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

lemma cb {a b : eo} : el a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : b.1 - a.1 = 0 := by
      simp only [el] at h
      nlinarith [sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by
      simp only [el] at h
      nlinarith [sq_nonneg (b.1 - a.1)]
    exact Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm
  · rintro rfl
    simp [el]

/-- Squared distance from `p` to the affine line through distinct `a,b`.
The definition is algebraic, avoiding square roots in all comparisons. -/
def ee (p a b : eo) : ℝ := en a b p ^ 2 / el a b

/-- The direct similarity sending `a` to `(0,0)` and `b` to `(1,0)`. -/
def ek (a b p : eo) : eo :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let d := el a b
  (((p.1 - a.1) * dx + (p.2 - a.2) * dy) / d,
    en a b p / d)

lemma dr {a b : eo} (_ : a ≠ b) : ek a b a = (0, 0) := by
  simp [ek, en]

lemma dk {a b : eo} (hab : a ≠ b) : ek a b b = (1, 0) := by
  have hd : el a b ≠ 0 := (dz hab).ne'
  simp only [ek, en]
  apply Prod.ext
  · rw [div_eq_one_iff_eq hd]
    simp only [el]
    ring
  · rw [div_eq_zero_iff]
    exact Or.inl (by ring)

lemma bd {a b p : eo} (hab : a ≠ b) :
    (ek a b p).2 ≠ 0 ↔ ¬ ec a b p := by
  have hd : el a b ≠ 0 := (dz hab).ne'
  simp [ek, ec, hd]

lemma df {a b : eo} (hab : a ≠ b) (p q r : eo) :
    en (ek a b p) (ek a b q) (ek a b r) =
      en p q r / el a b := by
  have hd : el a b ≠ 0 := (dz hab).ne'
  simp only [ek, en]
  field_simp [hd]
  simp only [el]
  ring

lemma cq {a b : eo} (hab : a ≠ b) (p q : eo) :
    el (ek a b p) (ek a b q) =
      el p q / el a b := by
  have hd : el a b ≠ 0 := (dz hab).ne'
  rw [show el (ek a b p) (ek a b q) =
      ((ek a b q).1 - (ek a b p).1) ^ 2 +
      ((ek a b q).2 - (ek a b p).2) ^ 2 by rfl]
  simp only [ek, en]
  field_simp [hd]
  simp only [el]
  ring

lemma cn {a b : eo} (hab : a ≠ b) :
    Function.Injective (ek a b) := by
  intro p q hpq
  have hzero : el (ek a b p) (ek a b q) = 0 := by
    rw [hpq]
    simp [el]
  rw [cq hab] at hzero
  have : el p q = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (dz hab).ne'
  exact cb.mp this

lemma ce {a b : eo} (hab : a ≠ b) (p q r : eo) (hqr : q ≠ r) :
    ee (ek a b p) (ek a b q) (ek a b r) =
      ee p q r / el a b := by
  have hnorm : ek a b q ≠ ek a b r := by
    intro h
    have hzero : el (ek a b q) (ek a b r) = 0 := by
      rw [h]
      simp [el]
    rw [cq hab] at hzero
    have hlen : el q r = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (dz hab).ne'
    exact hqr (cb.mp hlen)
  rw [ee, df hab, cq hab]
  simp only [ee]
  field_simp [(dz hab).ne', (dz hqr).ne',
    (dz hnorm).ne']

/-- Slope from the normalized left endpoint `(0,0)`. -/
def ej (p : eo) : ℝ := p.1 / p.2

/-- Slope from the normalized right endpoint `(1,0)`. -/
def eg (p : eo) : ℝ := (p.1 - 1) / p.2

lemma di (p : eo) :
    ee p (0, 0) (1, 0) = p.2 ^ 2 := by
  simp [ee, en, el]

lemma cc (p q : eo) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) :
    ee p (0, 0) q =
      p.2 ^ 2 * (ej p - ej q) ^ 2 /
        (ej q ^ 2 + 1) := by
  simp only [ee, en, el, ej, sub_zero]
  field_simp [hp, hq]
  ring

lemma bs (p q : eo) (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) :
    ee p (1, 0) q =
      p.2 ^ 2 * (eg p - eg q) ^ 2 /
        (eg q ^ 2 + 1) := by
  simp only [ee, en, el, eg, sub_zero]
  field_simp [hp, hq]
  ring

/-- The numerical separation forced by two closest-line comparisons. -/
def dg (x y : ℝ) : Prop :=
  x ^ 2 + 1 ≤ (x - y) ^ 2 ∧ y ^ 2 + 1 ≤ (x - y) ^ 2

lemma ci {x y : ℝ} : dg x y ↔ dg y x := by
  simp only [dg]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

lemma ae {p q : eo}
    (hp : p.2 ≠ 0) (hq : q.2 ≠ 0)
    (hpq : ee p (0, 0) (1, 0) ≤ ee p (0, 0) q)
    (hqp : ee q (0, 0) (1, 0) ≤ ee q (0, 0) p) :
    dg (ej p) (ej q) := by
  rw [di, cc p q hp hq] at hpq
  rw [di, cc q p hq hp] at hqp
  have hdenp : 0 < ej p ^ 2 + 1 := by nlinarith [sq_nonneg (ej p)]
  have hdenq : 0 < ej q ^ 2 + 1 := by nlinarith [sq_nonneg (ej q)]
  rw [le_div_iff₀ hdenq] at hpq
  rw [le_div_iff₀ hdenp] at hqp
  have hpsq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp
  have hqsq : 0 < q.2 ^ 2 := sq_pos_of_ne_zero hq
  constructor
  · exact (mul_le_mul_iff_of_pos_left hqsq).mp (by nlinarith [hqp])
  · exact (mul_le_mul_iff_of_pos_left hpsq).mp (by nlinarith [hpq])

lemma ad {p q : eo}
    (hp : p.2 ≠ 0) (hq : q.2 ≠ 0)
    (hpq : ee p (0, 0) (1, 0) ≤ ee p (1, 0) q)
    (hqp : ee q (0, 0) (1, 0) ≤ ee q (1, 0) p) :
    dg (eg p) (eg q) := by
  rw [di, bs p q hp hq] at hpq
  rw [di, bs q p hq hp] at hqp
  have hdenp : 0 < eg p ^ 2 + 1 := by nlinarith [sq_nonneg (eg p)]
  have hdenq : 0 < eg q ^ 2 + 1 := by nlinarith [sq_nonneg (eg q)]
  rw [le_div_iff₀ hdenq] at hpq
  rw [le_div_iff₀ hdenp] at hqp
  have hpsq : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp
  have hqsq : 0 < q.2 ^ 2 := sq_pos_of_ne_zero hq
  constructor
  · exact (mul_le_mul_iff_of_pos_left hqsq).mp (by nlinarith [hqp])
  · exact (mul_le_mul_iff_of_pos_left hpsq).mp (by nlinarith [hpq])

lemma aj {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (h₁ : dg x y) (h₂ : dg y z) : False := by
  by_cases hy : y ≤ 0
  · have hprod : 0 ≤ y * (2 * x - y) :=
      mul_nonneg_of_nonpos_of_nonpos hy (by linarith)
    nlinarith [h₁.1]
  · have hy' : 0 < y := lt_of_not_ge hy
    have hprod : 0 < y * (2 * z - y) :=
      mul_pos hy' (by linarith)
    nlinarith [h₂.2]

lemma ah {x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ u v, u ∈ ({x, y, z} : Finset ℝ) →
      v ∈ ({x, y, z} : Finset ℝ) → u ≠ v → dg u v) : False := by
  have hXY := h x y (by simp) (by simp) hxy
  have hXZ := h x z (by simp) (by simp) hxz
  have hYZ := h y z (by simp) (by simp) hyz
  rcases lt_or_gt_of_ne hxy with hxy' | hyx'
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · exact aj hxy' hyz' hXY hYZ
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
      · exact aj hxz' hzy'
          hXZ (ci.mp hYZ)
      · exact aj hzx' hxy'
          (ci.mp hXZ) hXY
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
    · exact aj hyx' hxz'
        (ci.mp hXY) hXZ
    · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
      · exact aj hyz' hzx'
          hYZ (ci.mp hXZ)
      · exact aj hzy' hyx'
          (ci.mp hYZ) (ci.mp hXY)

lemma aa (S : Finset ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dg x y) : S.card ≤ 2 := by
  by_contra hn
  have hlt : 2 < S.card := Nat.lt_of_not_ge hn
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
  exact ah hxy hxz hyz (by
    intro u v hu hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | exact h _ hx _ hy huv |
      exact h _ hx _ hz huv | exact h _ hy _ hx huv | exact h _ hy _ hz huv |
      exact h _ hz _ hx huv | exact h _ hz _ hy huv)

lemma ch {p q : eo} (hp : p.2 ≠ 0) (hq : q.2 ≠ 0)
    (hleft : ej p = ej q)
    (hright : eg p = eg q) : p = q := by
  have hsnd : p.2 = q.2 := by
    simp only [ej, eg] at hleft hright
    have hsub := congrArg₂ (fun x y : ℝ ↦ x - y) hleft hright
    field_simp [hp, hq] at hsub
    linarith
  apply Prod.ext
  · simp only [ej] at hleft
    rw [hsnd] at hleft
    exact (div_left_inj' hq).mp hleft
  · exact hsnd

/-- A concrete witness that a finite point set is not contained in one affine line. -/
def bp (P : Finset eo) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ ec a b c

lemma ck (P : Finset eo) (hP : bp P)
    {p : eo} (_ : p ∈ P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ¬ ec a b p := by
  obtain ⟨u, hu, v, hv, w, hw, huv⟩ := hP
  by_cases h₁ : ec u v p
  · by_cases h₂ : ec u w p
    · have h₃ : ¬ ec v w p := by
        intro h₃
        apply huv
        simp only [ec, en] at h₁ h₂ h₃ ⊢
        nlinarith
      refine ⟨v, hv, w, hw, ?_, h₃⟩
      intro h
      subst w
      exact h₃ (bz v p)
    · refine ⟨u, hu, w, hw, ?_, h₂⟩
      intro h
      subst w
      exact h₂ (bz u p)
  · refine ⟨u, hu, v, hv, ?_, h₁⟩
    intro h
    subst v
    exact h₁ (bz u p)

/-- Ordered pairs which determine a line not passing through `p`. -/
def eb (P : Finset eo) (p : eo) : Finset (eo × eo) :=
  by
    classical
    exact (P ×ˢ P).filter fun ab ↦ ab.1 ≠ ab.2 ∧ ¬ ec ab.1 ab.2 p

@[simp] lemma dc {P : Finset eo} {p a b : eo} :
    (a, b) ∈ eb P p ↔
      a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ ¬ ec a b p := by
  classical
  simp [eb, and_assoc]

/-- The line `ab` is a closest connecting line to `p` among those not through `p`. -/
def ds (P : Finset eo) (p a b : eo) : Prop :=
  (a, b) ∈ eb P p ∧
    ∀ ⦃c d : eo⦄, (c, d) ∈ eb P p →
      ee p a b ≤ ee p c d

lemma cp (P : Finset eo) (hP : bp P)
    {p : eo} (hp : p ∈ P) : ∃ a b, ds P p a b := by
  classical
  have hne : (eb P p).Nonempty := by
    obtain ⟨a, ha, b, hb, hab, hoff⟩ := ck P hP hp
    exact ⟨(a, b), dc.mpr ⟨ha, hb, hab, hoff⟩⟩
  obtain ⟨ab, hab, hmin⟩ :=
    Set.exists_min_image (eb P p : Set (eo × eo))
      (fun cd ↦ ee p cd.1 cd.2) (eb P p).finite_toSet
      (by simpa [Set.nonempty_coe_sort] using hne)
  exact ⟨ab.1, ab.2, hab, fun _ _ hcd ↦ hmin _ hcd⟩

lemma bx {P : Finset eo} {p a b : eo}
    (h : ds P p a b) : a ∈ P :=
  (dc.mp h.1).1

lemma bq {P : Finset eo} {p a b : eo}
    (h : ds P p a b) : b ∈ P :=
  (dc.mp h.1).2.1

lemma dq {P : Finset eo} {p a b : eo}
    (h : ds P p a b) : a ≠ b :=
  (dc.mp h.1).2.2.1

lemma cj {P : Finset eo} {p a b : eo}
    (h : ds P p a b) : ¬ ec a b p :=
  (dc.mp h.1).2.2.2

lemma cy {P : Finset eo} {a b : eo}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    {a, b} ∈ dv P ↔
      ∀ ⦃c⦄, c ∈ P → ec a b c → c = a ∨ c = b := by
  classical
  rw [cw]
  constructor
  · intro h c hc hcol
    have hmem := h.2.2 (by simp) (by simp) hab hc hcol
    simpa [eq_comm] using hmem
  · intro h
    refine ⟨by simp [hab], ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    intro x hx y hy hxy c hc hcol
    have hxy_pair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [eq_comm] using h hc hcol
    · have hcol' := ca.mp hcol
      simpa [eq_comm] using h hc hcol'

lemma ar {P : Finset eo} {a b : eo}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (h : {a, b} ∉ dv P) :
    ∃ c ∈ P, ec a b c ∧ c ≠ a ∧ c ≠ b := by
  rw [cy ha hb hab] at h
  push Not at h
  obtain ⟨c, hc, hcol, hca, hcb⟩ := h
  exact ⟨c, hc, hcol, hca, hcb⟩

/-- Points of `P` for which the ordered line `ab` realizes the closest
connecting-line distance. -/
def dp (P : Finset eo) (a b : eo) : Finset eo := by
  classical
  exact P.filter fun p ↦ ds P p a b

@[simp] lemma cr {P : Finset eo} {p a b : eo} :
    p ∈ dp P a b ↔ p ∈ P ∧ ds P p a b := by
  simp [dp]

lemma ba {P : Finset eo} {p a b : eo}
    (hp : p ∈ dp P a b) : (ek a b p).2 ≠ 0 := by
  have hclose := (cr.mp hp).2
  exact (bd (dq hclose)).mpr
    (cj hclose)

lemma ap {p q : eo} (hp : p.2 ≠ 0) (hq : q.2 ≠ 0)
    (h : ej p ≠ ej q) : ¬ ec (0, 0) q p := by
  intro hcol
  apply h
  rw [ej, ej, div_eq_div_iff hp hq]
  simp only [ec, en, sub_zero] at hcol
  nlinarith

lemma am {p q : eo} (hp : p.2 ≠ 0) (hq : q.2 ≠ 0)
    (h : eg p ≠ eg q) : ¬ ec (1, 0) q p := by
  intro hcol
  apply h
  rw [eg, eg, div_eq_div_iff hp hq]
  simp only [ec, en, sub_zero] at hcol
  nlinarith

lemma bf {P : Finset eo} {p q a b : eo}
    (hp : p ∈ dp P a b) (hq : q ∈ dp P a b)
    (hslope : ej (ek a b p) ≠ ej (ek a b q)) :
    ee (ek a b p) (0, 0) (1, 0) ≤
      ee (ek a b p) (0, 0) (ek a b q) := by
  have hpclose := (cr.mp hp).2
  have hqclose := (cr.mp hq).2
  have hab : a ≠ b := dq hpclose
  have hqn : (ek a b q).2 ≠ 0 := ba hq
  have hpn : (ek a b p).2 ≠ 0 := ba hp
  have haq : a ≠ q := by
    intro haq
    subst q
    rw [dr hab] at hqn
    exact hqn rfl
  have hoff : ¬ ec a q p := by
    intro hcol
    have hnormcol : ec (ek a b a) (ek a b q) (ek a b p) := by
      rw [ec, df hab]
      simp [ec] at hcol
      simp [hcol]
    rw [dr hab] at hnormcol
    exact (ap hpn hqn hslope) hnormcol
  have hcand : (a, q) ∈ eb P p := dc.mpr ⟨
    bx hpclose, (cr.mp hq).1, haq, hoff⟩
  have hmin := hpclose.2 hcand
  calc
    ee (ek a b p) (0, 0) (1, 0) =
        ee p a b / el a b := by
          rw [← dr hab, ← dk hab]
          exact ce hab p a b hab
    _ ≤ ee p a q / el a b :=
      (div_le_div_iff_of_pos_right (dz hab)).mpr hmin
    _ = ee (ek a b p) (0, 0) (ek a b q) := by
      rw [← ce hab p a q haq, dr hab]

lemma bb {P : Finset eo} {p q a b : eo}
    (hp : p ∈ dp P a b) (hq : q ∈ dp P a b)
    (hslope : eg (ek a b p) ≠ eg (ek a b q)) :
    ee (ek a b p) (0, 0) (1, 0) ≤
      ee (ek a b p) (1, 0) (ek a b q) := by
  have hpclose := (cr.mp hp).2
  have hqclose := (cr.mp hq).2
  have hab : a ≠ b := dq hpclose
  have hqn : (ek a b q).2 ≠ 0 := ba hq
  have hpn : (ek a b p).2 ≠ 0 := ba hp
  have hbq : b ≠ q := by
    intro hbq
    subst q
    rw [dk hab] at hqn
    exact hqn rfl
  have hoff : ¬ ec b q p := by
    intro hcol
    have hnormcol : ec (ek a b b) (ek a b q) (ek a b p) := by
      rw [ec, df hab]
      simp [ec] at hcol
      simp [hcol]
    rw [dk hab] at hnormcol
    exact (am hpn hqn hslope) hnormcol
  have hcand : (b, q) ∈ eb P p := dc.mpr ⟨
    bq hpclose, (cr.mp hq).1, hbq, hoff⟩
  have hmin := hpclose.2 hcand
  calc
    ee (ek a b p) (0, 0) (1, 0) =
        ee p a b / el a b := by
          rw [← dr hab, ← dk hab]
          exact ce hab p a b hab
    _ ≤ ee p b q / el a b :=
      (div_le_div_iff_of_pos_right (dz hab)).mpr hmin
    _ = ee (ek a b p) (1, 0) (ek a b q) := by
      rw [← ce hab p b q hbq, dk hab]

lemma ak (P : Finset eo) (a b : eo) :
    ((dp P a b).image fun p ↦ ej (ek a b p)).card ≤ 2 := by
  apply aa
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hy
  subst y
  exact ae
    (ba hp) (ba hq)
    (bf hp hq hxy)
    (bf hq hp (Ne.symm hxy))

lemma ai (P : Finset eo) (a b : eo) :
    ((dp P a b).image fun p ↦ eg (ek a b p)).card ≤ 2 := by
  apply aa
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hy
  subst y
  exact ad
    (ba hp) (ba hq)
    (bb hp hq hxy)
    (bb hq hp (Ne.symm hxy))

/-- A fixed closest connecting line can be selected by at most four points.
This is the finite normalized-slope form of Kelly--Moser's four-neighbour
lemma. -/
lemma av (P : Finset eo) (a b : eo) :
    (dp P a b).card ≤ 4 := by
  classical
  let L : Finset ℝ :=
    (dp P a b).image fun p ↦ ej (ek a b p)
  let R : Finset ℝ :=
    (dp P a b).image fun p ↦ eg (ek a b p)
  let F : eo → ℝ × ℝ := fun p ↦
    (ej (ek a b p), eg (ek a b p))
  have hinj : Set.InjOn F (dp P a b) := by
    intro p hp q hq hpq
    apply cn (dq (cr.mp hp).2)
    apply ch (ba hp)
      (ba hq)
    · exact congrArg Prod.fst hpq
    · exact congrArg Prod.snd hpq
  have himage : (dp P a b).image F ⊆ L ×ˢ R := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  calc
    (dp P a b).card = ((dp P a b).image F).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (L ×ˢ R).card := Finset.card_le_card himage
    _ = L.card * R.card := Finset.card_product L R
    _ ≤ 2 * 2 := Nat.mul_le_mul (ak P a b)
      (ai P a b)
    _ = 4 := by norm_num

/-! ### The closest-line crossing calculation -/

/-- After a closest line has been made horizontal, this second similarity
sends the chosen point to `(0,1)` and its perpendicular foot to `(0,0)`. -/
def cz (p z : eo) : eo :=
  ((z.1 - p.1) / p.2, z.2 / p.2)

lemma bn {p : eo} (hp : p.2 ≠ 0) :
    cz p p = (0, 1) := by
  simp [cz, hp]

lemma aw {p : eo} (hp : p.2 ≠ 0) :
    Function.Injective (cz p) := by
  intro x y h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    simp only [cz] at h₁
    have := (div_left_inj' hp).mp h₁
    linarith
  · have h₂ := congrArg Prod.snd h
    simp only [cz] at h₂
    exact (div_left_inj' hp).mp h₂

lemma bg {p x y z : eo} (hp : p.2 ≠ 0) :
    en (cz p x) (cz p y) (cz p z) =
      en x y z / p.2 ^ 2 := by
  simp only [cz, en]
  field_simp [hp]
  ring

lemma au {p x a b : eo} (hp : p.2 ≠ 0) (hab : a ≠ b) :
    ee (cz p x) (cz p a) (cz p b) =
      ee x a b / p.2 ^ 2 := by
  have hnab : cz p a ≠ cz p b :=
    (aw hp).ne hab
  simp only [ee, cz, en, el]
  field_simp [hp, (dz hab).ne', (dz hnab).ne']
  ring

lemma az {p v : eo} (hv : v.2 = 0) :
    (cz p v).2 = 0 := by
  simp [cz, hv]

/-- The normalized third point on the line from `(0,1)` to `(v,0)`. -/
def eh (v t : ℝ) : eo := (t * v, 1 - t)

lemma ao {p v w : eo} (hp : p.2 ≠ 0)
    (hv : v.2 = 0) (hcol : ec p v w) :
    cz p w =
      eh (cz p v).1 (1 - (cz p w).2) := by
  have hcol' : ec (cz p p) (cz p v)
      (cz p w) := by
    rw [ec, bg hp]
    simp [ec] at hcol
    simp [hcol]
  rw [bn hp] at hcol'
  have hv' := az (p := p) hv
  apply Prod.ext
  · simp only [eh]
    simp only [ec, en] at hcol'
    rw [hv'] at hcol'
    nlinarith
  · simp [eh]

/-- `em u v t` says that the line from `(u,0)` to the third point
`eh v t` is closer to `(0,1)` than the horizontal base line. -/
def em (u v t : ℝ) : Prop :=
  ee (0, 1) (u, 0) (eh v t) < 1

lemma ax {u v : ℝ} (huv : 0 ≤ u * v)
    (hsq : u ^ 2 ≤ v ^ 2) : u ^ 2 ≤ u * v := by
  rcases (mul_nonneg_iff.mp huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have huv' : u ≤ v := by
      rw [← sq_le_sq₀ hu hv]
      exact hsq
    nlinarith [mul_nonneg hu (sub_nonneg.mpr huv')]
  · have hvu : v ≤ u := by
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonpos hu, abs_of_nonpos hv] at habs
      linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr hvu)]

lemma db {u v t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hposition : v ^ 2 ≤ u ^ 2 ∨ u * v ≤ 0) : em u v t := by
  have hne : ((u, 0) : eo) ≠ eh v t := by
    intro h
    have hy := congrArg Prod.snd h
    simp [eh] at hy
    linarith
  rw [em, show (1 : ℝ) = ee (0, 1) (0, 0) (1, 0) by
    simp [di]]
  rw [di]
  simp only [ee, eh, en, el, sub_zero]
  norm_num only [one_pow, mul_one]
  have hden : 0 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
    simpa [eh, el] using dz hne
  rw [div_lt_one hden]
  have hnum : t * v - u - (1 - t) * (0 - u) = t * (v - u) := by ring
  rw [hnum]
  rcases hposition with hfar | hopp
  · have haux : 0 ≤ u * (u - v) := by
      nlinarith [sq_nonneg (u - v)]
    have hfirst : 0 < (1 - t) * (u ^ 2 + 1) :=
      mul_pos (by linarith) (by nlinarith [sq_nonneg u])
    have hsecond : 0 ≤ 2 * t * (u * (u - v)) := by positivity
    have hG : 0 < (1 + t) * u ^ 2 - 2 * t * u * v + 1 - t := by
      nlinarith [hfirst, hsecond]
    have hprod : 0 < (1 - t) * ((1 + t) * u ^ 2 - 2 * t * u * v + 1 - t) :=
      mul_pos (by linarith) hG
    have hdiff : (t * (v - u)) ^ 2 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
      nlinarith [hprod]
    exact hdiff
  · have hG : 0 < (1 + t) * u ^ 2 - 2 * t * u * v + 1 - t := by
      nlinarith [sq_nonneg u]
    have hprod : 0 < (1 - t) * ((1 + t) * u ^ 2 - 2 * t * u * v + 1 - t) :=
      mul_pos (by linarith) hG
    have hdiff : (t * (v - u)) ^ 2 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
      nlinarith [hprod]
    exact hdiff

lemma cv {u v t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) (ht₁ : t ≠ 1)
    (hsign : 0 ≤ u * v) (hnear : u ^ 2 ≤ v ^ 2) : em u v t := by
  have huv : u ^ 2 ≤ u * v := ax hsign hnear
  have hne : ((u, 0) : eo) ≠ eh v t := by
    intro h
    have hy := congrArg Prod.snd h
    simp [eh] at hy
    exact ht₁ (by linarith)
  rw [em]
  simp only [ee, eh, en, el, sub_zero]
  norm_num only [one_pow, mul_one]
  have hden : 0 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
    simpa [eh, el] using dz hne
  rw [div_lt_one hden]
  have hnum : t * v - u - (1 - t) * (0 - u) = t * (v - u) := by ring
  rw [hnum]
  have hcoef : u ^ 2 - 2 * u * v - 1 < 0 := by
    nlinarith [sq_nonneg u]
  rcases ht with ht | ht
  · have htprod : 0 ≤ t * (u ^ 2 - 2 * u * v - 1) :=
      mul_nonneg_of_nonpos_of_nonpos ht hcoef.le
    have hG : 0 < (1 + t) * u ^ 2 - 2 * t * u * v + 1 - t := by
      nlinarith [sq_nonneg u]
    have hprod : 0 < (1 - t) * ((1 + t) * u ^ 2 - 2 * t * u * v + 1 - t) :=
      mul_pos (by linarith) hG
    have hdiff : (t * (v - u)) ^ 2 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
      nlinarith [hprod]
    exact hdiff
  · have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm ht₁)
    have hfirst : 2 * u * (u - v) ≤ 0 := by nlinarith
    have hsecond : (t - 1) * (u ^ 2 - 2 * u * v - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hcoef
    have hG : (1 + t) * u ^ 2 - 2 * t * u * v + 1 - t < 0 := by
      nlinarith [hfirst, hsecond]
    have hprod : 0 < (1 - t) * ((1 + t) * u ^ 2 - 2 * t * u * v + 1 - t) :=
      mul_pos_of_neg_of_neg (by linarith) hG
    have hdiff : (t * (v - u)) ^ 2 < (t * v - u) ^ 2 + (1 - t) ^ 2 := by
      nlinarith [hprod]
    exact hdiff

lemma ac (x y z : ℝ) :
    0 ≤ x * y ∨ 0 ≤ x * z ∨ 0 ≤ y * z := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · exact Or.inl (mul_nonneg hx hy)
    · rcases le_total 0 z with hz | hz
      · exact Or.inr (Or.inl (mul_nonneg hx hz))
      · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hy hz))
  · rcases le_total 0 y with hy | hy
    · rcases le_total 0 z with hz | hz
      · exact Or.inr (Or.inr (mul_nonneg hy hz))
      · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hy)

lemma bu {t : ℝ} (h : ¬ (0 < t ∧ t < 1)) : t ≤ 0 ∨ 1 ≤ t := by
  by_cases ht : t ≤ 0
  · exact Or.inl ht
  · exact Or.inr (by
      have : 0 < t := lt_of_not_ge ht
      by_contra h1
      exact h ⟨this, lt_of_not_ge h1⟩)

/-- With three distinct points on the base line and a genuine third point on
each spoke from `(0,1)`, one of the six cross-lines is closer than the base.
This is the finite ordered-field heart of the zero-eq Kelly--Moser lemma. -/
lemma co {x y z tx ty tz : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (_ : y ≠ z)
    (htx₁ : tx ≠ 1) (hty₁ : ty ≠ 1) (htz₁ : tz ≠ 1) :
    em y x tx ∨ em z x tx ∨ em x y ty ∨
      em z y ty ∨ em x z tz ∨ em y z tz := by
  by_contra hn
  simp only [not_or] at hn
  rcases hn with ⟨h_yx, h_zx, h_xy, h_zy, h_xz, h_yz⟩
  by_cases htx : 0 < tx ∧ tx < 1
  · have hxypos : 0 < y * x := by
      by_contra h
      exact h_yx (db htx.1 htx.2 (Or.inr (le_of_not_gt h)))
    have hxzpos : 0 < z * x := by
      by_contra h
      exact h_zx (db htx.1 htx.2 (Or.inr (le_of_not_gt h)))
    have hylt : y ^ 2 < x ^ 2 := by
      by_contra h
      exact h_yx (db htx.1 htx.2 (Or.inl (le_of_not_gt h)))
    have hzlt : z ^ 2 < x ^ 2 := by
      by_contra h
      exact h_zx (db htx.1 htx.2 (Or.inl (le_of_not_gt h)))
    have hty : ¬ (0 < ty ∧ ty < 1) := by
      intro htin
      exact h_xy (db htin.1 htin.2 (Or.inl hylt.le))
    have htz : ¬ (0 < tz ∧ tz < 1) := by
      intro htin
      exact h_xz (db htin.1 htin.2 (Or.inl hzlt.le))
    have hyzsign : 0 ≤ y * z := by
      have hxx : 0 < x ^ 2 := by
        apply sq_pos_of_ne_zero
        intro hxzero
        subst x
        norm_num at hxypos
      have hprod : 0 < (y * x) * (z * x) := mul_pos hxypos hxzpos
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (y * z))]
    rcases le_total (y ^ 2) (z ^ 2) with hyzsq | hzysq
    · exact h_yz (cv (bu htz) htz₁
        hyzsign hyzsq)
    · exact h_zy (cv (bu hty) hty₁
        (by simpa [mul_comm] using hyzsign) hzysq)
  · by_cases hty : 0 < ty ∧ ty < 1
    · have hyxpos : 0 < x * y := by
        by_contra h
        exact h_xy (db hty.1 hty.2 (Or.inr (le_of_not_gt h)))
      have hyzpos : 0 < z * y := by
        by_contra h
        exact h_zy (db hty.1 hty.2 (Or.inr (le_of_not_gt h)))
      have hxlt : x ^ 2 < y ^ 2 := by
        by_contra h
        exact h_xy (db hty.1 hty.2 (Or.inl (le_of_not_gt h)))
      have hzlt : z ^ 2 < y ^ 2 := by
        by_contra h
        exact h_zy (db hty.1 hty.2 (Or.inl (le_of_not_gt h)))
      have htz : ¬ (0 < tz ∧ tz < 1) := by
        intro htin
        exact h_yz (db htin.1 htin.2 (Or.inl hzlt.le))
      have hxzsign : 0 ≤ x * z := by
        have hprod : 0 < (x * y) * (z * y) := mul_pos hyxpos hyzpos
        by_contra h
        have : x * z < 0 := lt_of_not_ge h
        nlinarith [sq_nonneg y]
      rcases le_total (x ^ 2) (z ^ 2) with hxzsq | hzxsq
      · exact h_xz (cv (bu htz) htz₁
          hxzsign hxzsq)
      · exact h_zx (cv (bu htx) htx₁
          (by simpa [mul_comm] using hxzsign) hzxsq)
    · by_cases htz : 0 < tz ∧ tz < 1
      · have hzxpos : 0 < x * z := by
          by_contra h
          exact h_xz (db htz.1 htz.2 (Or.inr (le_of_not_gt h)))
        have hzypos : 0 < y * z := by
          by_contra h
          exact h_yz (db htz.1 htz.2 (Or.inr (le_of_not_gt h)))
        have hxlt : x ^ 2 < z ^ 2 := by
          by_contra h
          exact h_xz (db htz.1 htz.2 (Or.inl (le_of_not_gt h)))
        have hylt : y ^ 2 < z ^ 2 := by
          by_contra h
          exact h_yz (db htz.1 htz.2 (Or.inl (le_of_not_gt h)))
        have hxySign : 0 ≤ x * y := by
          have hprod : 0 < (x * z) * (y * z) := mul_pos hzxpos hzypos
          by_contra h
          have : x * y < 0 := lt_of_not_ge h
          nlinarith [sq_nonneg z]
        rcases le_total (x ^ 2) (y ^ 2) with hxysq | hyxsq
        · exact h_xy (cv (bu hty) hty₁
            hxySign hxysq)
        · exact h_yx (cv (bu htx) htx₁
            (by simpa [mul_comm] using hxySign) hyxsq)
      · rcases ac x y z with hxy0 | hxz0 | hyz0
        · rcases le_total (x ^ 2) (y ^ 2) with hsq | hsq
          · exact h_xy (cv (bu hty) hty₁
              hxy0 hsq)
          · exact h_yx (cv (bu htx) htx₁
              (by simpa [mul_comm] using hxy0) hsq)
        · rcases le_total (x ^ 2) (z ^ 2) with hsq | hsq
          · exact h_xz (cv (bu htz) htz₁
              hxz0 hsq)
          · exact h_zx (cv (bu htx) htx₁
              (by simpa [mul_comm] using hxz0) hsq)
        · rcases le_total (y ^ 2) (z ^ 2) with hsq | hsq
          · exact h_yz (cv (bu htz) htz₁
              hyz0 hsq)
          · exact h_zy (cv (bu hty) hty₁
              (by simpa [mul_comm] using hyz0) hsq)

lemma ag {P : Finset eo} {p v : eo}
    (_ : p ∈ P) (hv : v ∈ P) (hpv : p ≠ v) (hzero : eq P p = 0) :
    {p, v} ∉ dv P := by
  intro hord
  have hmem : v ∈ de P p :=
    cf.mpr ⟨hv, Ne.symm hpv, hord⟩
  have hempty : de P p = ∅ := Finset.card_eq_zero.mp hzero
  rw [hempty] at hmem
  simp at hmem

/-- The closest connecting line to a point of eq zero is ordinary.  The
proof is the normalized six-cross-line argument above. -/
lemma af (P : Finset eo)
    {p a b : eo} (hp : p ∈ P) (hzero : eq P p = 0)
    (hclose : ds P p a b) : {a, b} ∈ dv P := by
  classical
  have ha : a ∈ P := bx hclose
  have hb : b ∈ P := bq hclose
  have hab : a ≠ b := dq hclose
  have hpoff : ¬ ec a b p := cj hclose
  by_contra hnord
  obtain ⟨c, hc, habc, hca, hcb⟩ :=
    ar ha hb hab hnord
  have hpa : p ≠ a := by
    intro h
    subst p
    exact hpoff (by simp [ec, en])
  have hpb : p ≠ b := by
    intro h
    subst p
    exact hpoff (br a b)
  have hpc : p ≠ c := by
    intro h
    subst p
    exact hpoff habc
  have hpa_not := ag hp ha hpa hzero
  have hpb_not := ag hp hb hpb hzero
  have hpc_not := ag hp hc hpc hzero
  obtain ⟨wa, hwa, hpawa, hwap, hwaa⟩ :=
    ar hp ha hpa hpa_not
  obtain ⟨wb, hwb, hpbwb, hwbp, hwbb⟩ :=
    ar hp hb hpb hpb_not
  obtain ⟨wc, hwc, hpcwc, hwcp, hwcc⟩ :=
    ar hp hc hpc hpc_not
  let np := ek a b p
  let T : eo → eo := fun z ↦ cz np (ek a b z)
  let x := (T a).1
  let y := (T b).1
  let z := (T c).1
  let tx := 1 - (T wa).2
  let ty := 1 - (T wb).2
  let tz := 1 - (T wc).2
  have hnp : np.2 ≠ 0 := (bd hab).mpr hpoff
  have hTinj : Function.Injective T :=
    (aw hnp).comp (cn hab)
  have hTp : T p = (0, 1) := by
    simp only [T, np]
    exact bn hnp
  have hNa : (ek a b a).2 = 0 := by rw [dr hab]
  have hNb : (ek a b b).2 = 0 := by rw [dk hab]
  have hNc : (ek a b c).2 = 0 := by
    simp only [ek]
    rw [show en a b c = 0 by exact habc]
    simp
  have hTa : T a = (x, 0) := by
    apply Prod.ext
    · rfl
    · exact az hNa
  have hTb : T b = (y, 0) := by
    apply Prod.ext
    · rfl
    · exact az hNb
  have hTc : T c = (z, 0) := by
    apply Prod.ext
    · rfl
    · exact az hNc
  have normalized_collinear (u v w : eo) (hcol : ec u v w) :
      ec (ek a b u) (ek a b v) (ek a b w) := by
    rw [ec, df hab]
    simp [ec] at hcol
    simp [hcol]
  have hTwa : T wa = eh x tx := by
    change cz np (ek a b wa) = _
    rw [ao hnp hNa
      (normalized_collinear p a wa hpawa)]
  have hTwb : T wb = eh y ty := by
    change cz np (ek a b wb) = _
    rw [ao hnp hNb
      (normalized_collinear p b wb hpbwb)]
  have hpcwc' : ec p c wc := hpcwc
  have hTwc : T wc = eh z tz := by
    change cz np (ek a b wc) = _
    rw [ao hnp hNc
      (normalized_collinear p c wc hpcwc')]
  have hxy : x ≠ y := by
    intro h
    apply hab
    apply hTinj
    rw [hTa, hTb, h]
  have hxz : x ≠ z := by
    intro h
    apply Ne.symm hca
    apply hTinj
    rw [hTa, hTc, h]
  have hyz : y ≠ z := by
    intro h
    apply Ne.symm hcb
    apply hTinj
    rw [hTb, hTc, h]
  have htx₀ : tx ≠ 0 := by
    intro ht
    apply hwap
    apply hTinj
    rw [hTwa, hTp, ht]
    simp [eh]
  have hty₀ : ty ≠ 0 := by
    intro ht
    apply hwbp
    apply hTinj
    rw [hTwb, hTp, ht]
    simp [eh]
  have htz₀ : tz ≠ 0 := by
    intro ht
    apply hwcp
    apply hTinj
    rw [hTwc, hTp, ht]
    simp [eh]
  have htx₁ : tx ≠ 1 := by
    intro ht
    apply hwaa
    apply hTinj
    rw [hTwa, hTa, ht]
    simp [eh]
  have hty₁ : ty ≠ 1 := by
    intro ht
    apply hwbb
    apply hTinj
    rw [hTwb, hTb, ht]
    simp [eh]
  have htz₁ : tz ≠ 1 := by
    intro ht
    apply hwcc
    apply hTinj
    rw [hTwc, hTc, ht]
    simp [eh]
  have cross_contradiction {u v w : eo} {U V t : ℝ}
      (hu : u ∈ P) (hw : w ∈ P) (huv : U ≠ V)
      (hTu : T u = (U, 0)) (hTv : T v = (V, 0))
      (hTw : T w = eh V t) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
      (hcloser : em U V t) : False := by
    have huw : u ≠ w := by
      intro huw
      subst w
      have heq : ((U, 0) : eo) = eh V t := hTu.symm.trans hTw
      have heq2 := congrArg Prod.snd heq
      simp [eh] at heq2
      exact ht₁ (by linarith)
    have hoff : ¬ ec u w p := by
      intro hcol
      have hcolN := normalized_collinear u w p hcol
      have hcolT : ec (T u) (T w) (T p) := by
        change ec (cz np (ek a b u))
          (cz np (ek a b w))
          (cz np (ek a b p))
        rw [ec, bg hnp]
        simp [ec] at hcolN
        simp [hcolN]
      rw [hTu, hTw, hTp] at hcolT
      simp only [ec, en, eh, sub_zero] at hcolT
      have : t * (V - U) ≠ 0 := mul_ne_zero ht₀ (sub_ne_zero.mpr (Ne.symm huv))
      exact this (by nlinarith)
    have hcand : (u, w) ∈ eb P p :=
      dc.mpr ⟨hu, hw, huw, hoff⟩
    have hmin := hclose.2 hcand
    have hvert := au
      (p := np) (x := ek a b p) (a := ek a b u)
      (b := ek a b w) hnp ((cn hab).ne huw)
    change ee (T p) (T u) (T w) = _ at hvert
    rw [hTp, hTu, hTw] at hvert
    have hNcloser : ee (ek a b p) (ek a b u)
        (ek a b w) < np.2 ^ 2 := by
      have hdiv : ee (ek a b p) (ek a b u)
          (ek a b w) / np.2 ^ 2 < 1 := by
        rw [← hvert]
        exact hcloser
      exact (div_lt_one (sq_pos_of_ne_zero hnp)).mp hdiv
    have hbaseN : ee (ek a b p) (ek a b a)
        (ek a b b) = np.2 ^ 2 := by
      rw [dr hab, dk hab]
      exact di _
    have hscaled : ee p u w / el a b <
        ee p a b / el a b := by
      rw [← ce hab p u w huw,
        ← ce hab p a b hab]
      rw [hbaseN]
      exact hNcloser
    have : ee p u w < ee p a b :=
      (div_lt_div_iff_of_pos_right (dz hab)).mp hscaled
    exact (not_lt_of_ge hmin) this
  rcases co hxy hxz hyz htx₁ hty₁ htz₁ with
      h | h | h | h | h | h
  · exact cross_contradiction (U := y) (V := x) (t := tx)
      hb hwa (Ne.symm hxy) hTb hTa hTwa htx₀ htx₁ h
  · exact cross_contradiction (U := z) (V := x) (t := tx)
      hc hwa (Ne.symm hxz) hTc hTa hTwa htx₀ htx₁ h
  · exact cross_contradiction (U := x) (V := y) (t := ty)
      ha hwb hxy hTa hTb hTwb hty₀ hty₁ h
  · exact cross_contradiction (U := z) (V := y) (t := ty)
      hc hwb (Ne.symm hyz) hTc hTb hTwb hty₀ hty₁ h
  · exact cross_contradiction (U := x) (V := z) (t := tz)
      ha hwc hxz hTa hTc hTwc htz₀ htz₁ h
  · exact cross_contradiction (U := y) (V := z) (t := tz)
      hb hwc hyz hTb hTc hTwc htz₀ htz₁ h

/-! ### The finite double count -/

/-- A deterministic closest ordered pair.  The irrelevant branch is used
only when `p ∉ P`; every theorem below evaluates the definition on `p ∈ P`. -/
noncomputable def cu (P : Finset eo) (hP : bp P)
    (p : eo) : eo × eo := by
  classical
  by_cases hp : p ∈ P
  · exact Classical.choose (show ∃ ab : eo × eo,
      ds P p ab.1 ab.2 by
        obtain ⟨a, b, hab⟩ := cp P hP hp
        exact ⟨(a, b), hab⟩)
  · exact (p, p)

lemma bl (P : Finset eo) (hP : bp P)
    {p : eo} (hp : p ∈ P) :
    ds P p (cu P hP p).1 (cu P hP p).2 := by
  classical
  rw [cu]
  split <;> rename_i h
  · exact Classical.choose_spec (show ∃ ab : eo × eo,
      ds P p ab.1 ab.2 by
        obtain ⟨a, b, hab⟩ := cp P hP hp
        exact ⟨(a, b), hab⟩)
  · exact (h hp).elim

def dm (P : Finset eo) : Finset eo :=
  P.filter fun p ↦ eq P p = 0

def cs (P : Finset eo) : Finset eo :=
  P.filter fun p ↦ eq P p ≠ 0

@[simp] lemma cl {P : Finset eo} {p : eo} :
    p ∈ dm P ↔ p ∈ P ∧ eq P p = 0 := by
  simp [dm]

@[simp] lemma bm {P : Finset eo} {p : eo} :
    p ∈ cs P ↔ p ∈ P ∧ eq P p ≠ 0 := by
  simp [cs]

lemma bo (P : Finset eo) :
    dm P ∪ cs P = P := by
  ext p
  simp only [Finset.mem_union, cl, bm]
  tauto

lemma bv (P : Finset eo) :
    Disjoint (dm P) (cs P) := by
  apply Finset.disjoint_left.mpr
  intro p hp₀ hp₁
  exact (bm.mp hp₁).2 (cl.mp hp₀).2

/-- Incidences `(p,e)` between an ordinary pair and either of its points. -/
def ct (P : Finset eo) : Finset (eo × Finset eo) := by
  classical
  exact (dv P).biUnion fun e ↦ e.image fun p ↦ (p, e)

lemma bj (P : Finset eo) :
    (ct P).card = 2 * du P := by
  classical
  have hdisj : ((dv P : Finset (Finset eo)) : Set (Finset eo)).PairwiseDisjoint
      (fun e ↦ e.image fun p ↦ (p, e)) := by
    intro e he f hf hef
    change Disjoint (e.image fun p ↦ (p, e)) (f.image fun p ↦ (p, f))
    rw [Finset.disjoint_left]
    intro pe hpe hpf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpe
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hpf
    have : e = f := (congrArg Prod.snd heq).symm
    exact hef this
  rw [ct, Finset.card_biUnion hdisj]
  calc
    ∑ e ∈ dv P, (e.image fun p ↦ (p, e)).card =
        ∑ _e ∈ dv P, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.card_image_of_injective]
      · exact cx he
      · intro p q hpq
        exact congrArg Prod.fst hpq
    _ = 2 * du P := by simp [du, Nat.mul_comm]

lemma ay (P : Finset eo) :
    (cs P).card ≤ 2 * du P := by
  classical
  have hsub : cs P ⊆ (ct P).image Prod.fst := by
    intro p hp
    have hp' := (bm.mp hp)
    have hnonempty : (de P p).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero hp'.2
    obtain ⟨q, hq⟩ := hnonempty
    have hq' := cf.mp hq
    apply Finset.mem_image.mpr
    refine ⟨(p, {p, q}), ?_, rfl⟩
    rw [ct]
    apply Finset.mem_biUnion.mpr
    refine ⟨{p, q}, hq'.2.2, ?_⟩
    exact Finset.mem_image.mpr ⟨p, by simp, rfl⟩
  calc
    (cs P).card ≤ ((ct P).image Prod.fst).card :=
      Finset.card_le_card hsub
    _ ≤ (ct P).card := Finset.card_image_le
    _ = 2 * du P := bj P

lemma bw (P : Finset eo) (hP : bp P)
    {p : eo} (hp : p ∈ dm P) :
    ({(cu P hP p).1, (cu P hP p).2} : Finset eo) ∈
      dv P := by
  exact af P (cl.mp hp).1
    (cl.mp hp).2 (bl P hP (cl.mp hp).1)

lemma cg {u v a b : eo} (huv : u ≠ v) (hab : a ≠ b)
    (h : ({u, v} : Finset eo) = {a, b}) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hu : u = a ∨ u = b := by
    have : u ∈ ({a, b} : Finset eo) := by rw [← h]; simp
    simpa using this
  have hv : v = a ∨ v = b := by
    have : v ∈ ({a, b} : Finset eo) := by rw [← h]; simp
    simpa using this
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (huv rfl).elim

lemma al (P : Finset eo)
    (hP : bp P) {e : Finset eo} (he : e ∈ dv P) :
    ((dm P).filter fun p ↦
      ({(cu P hP p).1, (cu P hP p).2} : Finset eo) = e).card ≤
        8 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (cx he)
  let fiber := (dm P).filter fun p ↦
    ({(cu P hP p).1, (cu P hP p).2} : Finset eo) = {a, b}
  have hsub : fiber ⊆ dp P a b ∪ dp P b a := by
    intro p hp
    have hpfilter := Finset.mem_filter.mp hp
    have hspec := bl P hP (cl.mp hpfilter.1).1
    have horient := cg (dq hspec) hab hpfilter.2
    rcases horient with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · apply Finset.mem_union_left
      exact cr.mpr ⟨(cl.mp hpfilter.1).1,
        by simpa [h₁, h₂] using hspec⟩
    · apply Finset.mem_union_right
      exact cr.mpr ⟨(cl.mp hpfilter.1).1,
        by simpa [h₁, h₂] using hspec⟩
  calc
    fiber.card ≤ (dp P a b ∪ dp P b a).card :=
      Finset.card_le_card hsub
    _ ≤ (dp P a b).card + (dp P b a).card :=
      Finset.card_union_le _ _
    _ ≤ 4 + 4 := Nat.add_le_add (av P a b)
      (av P b a)
    _ = 8 := by norm_num

lemma bk (P : Finset eo) (hP : bp P) :
    (dm P).card ≤ 8 * du P := by
  classical
  let f : eo → Finset eo := fun p ↦
    {(cu P hP p).1, (cu P hP p).2}
  have hmaps : ∀ p ∈ dm P, f p ∈ dv P := by
    intro p hp
    exact bw P hP hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ e ∈ dv P,
        ((dm P).filter fun p ↦ f p = e).card ≤
        ∑ _e ∈ dv P, 8 := by
      apply Finset.sum_le_sum
      intro e he
      exact al P hP he
    _ = 8 * du P := by simp [du, Nat.mul_comm]

/-- A fully explicit linear Kelly--Moser-style bound.  The classical sharper
bookkeeping gives `7m ≥ 3n`; the closest-line fiber argument formalized here
already gives the complete asymptotic resolution `n ≤ 10m`. -/
theorem aq (P : Finset eo)
    (hP : bp P) : P.card ≤ 10 * du P := by
  have hpartition := bo P
  have hdisj := bv P
  have hcard : P.card = (dm P).card + (cs P).card := by
    calc
      P.card = (dm P ∪ cs P).card :=
        congrArg Finset.card hpartition.symm
      _ = _ := Finset.card_union_of_disjoint hdisj
  rw [hcard]
  have hz := bk P hP
  have hn := ay P
  omega

/-- The set of attainable ordinary-line counts for noncollinear `n`-point sets. -/
def da (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset eo,
    P.card = n ∧ bp P ∧ du P = m}

/-- The function `f(n)` in Problem 210.  On the irrelevant values `n < 3`,
the infimum of the empty attainable set is the natural-number default `0`. -/
def dl (n : ℕ) : ℕ := sInf (da n)

/-! ### Nonemptiness, the near-pencil upper bound, and divergence -/

def ed (n : ℕ) : Finset eo :=
  (Finset.range (n - 1)).image fun j : ℕ ↦ ((j : ℝ), (0 : ℝ))

def er : eo := (0, 1)

def ef (n : ℕ) : Finset eo := insert er (ed n)

lemma dh (n : ℕ) : (ed n).card = n - 1 := by
  classical
  rw [ed, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro i j h
    have h₁ := congrArg Prod.fst h
    norm_num at h₁
    exact_mod_cast h₁

lemma bh (n : ℕ) : er ∉ ed n := by
  classical
  intro h
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
  have h₂ := congrArg Prod.snd heq
  norm_num [er] at h₂

lemma dj {n : ℕ} (hn : 1 ≤ n) : (ef n).card = n := by
  rw [ef, Finset.card_insert_of_notMem (bh n), dh]
  omega

lemma dt {n : ℕ} (hn : 2 ≤ n) : (0, 0) ∈ ed n := by
  classical
  rw [ed]
  apply Finset.mem_image.mpr
  refine ⟨0, ?_, by norm_num⟩
  exact Finset.mem_range.mpr (by omega)

lemma dw {n : ℕ} (hn : 3 ≤ n) : (1, 0) ∈ ed n := by
  classical
  rw [ed]
  apply Finset.mem_image.mpr
  refine ⟨1, ?_, by norm_num⟩
  exact Finset.mem_range.mpr (by omega)

lemma bi {n : ℕ} (hn : 3 ≤ n) :
    bp (ef n) := by
  refine ⟨(0, 0), ?_, (1, 0), ?_, er, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (dt (by omega))
  · exact Finset.mem_insert_of_mem (dw hn)
  · exact Finset.mem_insert_self _ _
  · norm_num [ec, en, er]

lemma bc {n : ℕ} (hn : 3 ≤ n) :
    (da n).Nonempty := by
  refine ⟨du (ef n), ef n, ?_, bi hn, rfl⟩
  exact dj (by omega)

theorem bt {n : ℕ} (hn : 3 ≤ n) :
    n ≤ 10 * dl n := by
  have hmem : dl n ∈ da n :=
    Nat.sInf_mem (bc hn)
  obtain ⟨P, hcard, hnoncol, hcount⟩ := hmem
  have hbound := aq P hnoncol
  omega

/-- Resolution of Erdős Problem 210: the minimum number of ordinary lines
tends to infinity. -/
theorem ei : Filter.Tendsto dl Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨10 * B + 3, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := by omega
  have hlower := bt hn3
  omega

end E210P

namespace OMA210Bridge

open EuclideanGeometry Filter

/-- Coordinates of a point of the Euclidean plane. -/
noncomputable def φ (x : EuclideanSpace ℝ (Fin 2)) : E210P.eo := (x 0, x 1)

/-- The point of the Euclidean plane with given coordinates. -/
noncomputable def ψ (p : E210P.eo) : EuclideanSpace ℝ (Fin 2) := !₂[p.1, p.2]

theorem φψ (p : E210P.eo) : φ (ψ p) = p := by
  simp [φ, ψ]

theorem ψφ (x : EuclideanSpace ℝ (Fin 2)) : ψ (φ x) = x := by
  ext i
  fin_cases i <;> simp [φ, ψ]

theorem φ_injective : Function.Injective φ := by
  intro x y h
  rw [← ψφ x, ← ψφ y, h]

theorem ψ_injective : Function.Injective ψ := by
  intro p q h
  rw [← φψ p, ← φψ q, h]

theorem ea {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    c ∈ line[ℝ, a, b] ↔ E210P.ec (φ a) (φ b) (φ c) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold E210P.ec E210P.en φ
  simp only
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
    ring
  · intro h
    have hne : b 0 ≠ a 0 ∨ b 1 ≠ a 1 := by
      by_contra hc
      push Not at hc
      apply hab
      ext i
      fin_cases i
      · exact hc.1.symm
      · exact hc.2.symm
    rcases hne with h0 | h1
    · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.2 h0
      refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply]
        field_simp
        first | ring1 | linear_combination h | linear_combination -h | linear_combination 2 * h | linear_combination -2 * h | linear_combination (b 0 - a 0) * h | linear_combination -(b 0 - a 0) * h | linear_combination (b 1 - a 1) * h | linear_combination -(b 1 - a 1) * h
    · have h1' : b 1 - a 1 ≠ 0 := sub_ne_zero.2 h1
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        first | ring1 | linear_combination h | linear_combination -h | linear_combination 2 * h | linear_combination -2 * h | linear_combination (b 0 - a 0) * h | linear_combination -(b 0 - a 0) * h | linear_combination (b 1 - a 1) * h | linear_combination -(b 1 - a 1) * h
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring

theorem cm (s : Finset (EuclideanSpace ℝ (Fin 2)))
    (hs : ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))) :
    E210P.bp (s.image φ) := by
  classical
  by_contra hno
  apply hs
  unfold E210P.bp at hno
  push Not at hno
  rcases s.eq_empty_or_nonempty with hse | ⟨a, ha⟩
  · rw [hse, Finset.coe_empty]
    exact collinear_empty ℝ _
  by_cases hall : ∀ x ∈ s, x = a
  · apply (collinear_singleton (k := ℝ) a).subset
    intro x hx
    exact hall x hx
  push Not at hall
  obtain ⟨b, hb, hba⟩ := hall
  rw [collinear_iff_of_mem (p₀ := a) (by exact_mod_cast ha)]
  refine ⟨b -ᵥ a, ?_⟩
  intro c hc
  have hcol := hno (φ a) (Finset.mem_image_of_mem φ ha) (φ b) (Finset.mem_image_of_mem φ hb)
    (φ c) (Finset.mem_image_of_mem φ (by exact_mod_cast hc))
  have hmem := (ea (Ne.symm hba)).2 hcol
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t, ?_⟩
  rw [← ht, AffineMap.lineMap_apply]

theorem dd (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    E210P.du (s.image φ) ≤ (ordinaryLines s).card := by
  classical
  unfold E210P.du
  let F : Finset E210P.eo → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun e => affineSpan ℝ ((e.image ψ : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
  have key : ∀ e ∈ E210P.dv (s.image φ),
      s.filter (fun x => x ∈ F e) = e.image ψ := by
    intro e he
    rw [E210P.cw] at he
    obtain ⟨hcard, hsub, hord⟩ := he
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hcard
    have hψ : ψ p ≠ ψ q := fun h => hpq (ψ_injective h)
    have hF : F {p, q} = line[ℝ, ψ p, ψ q] := by
      simp only [F, Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
        Finset.coe_singleton]
    rw [hF]
    ext x
    simp only [Finset.mem_filter, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxl⟩
      have h3 := (ea hψ).1 hxl
      rw [φψ, φψ] at h3
      have hin := hord (a := p) (by simp) (b := q) (by simp) hpq
        (Finset.mem_image_of_mem φ hx) h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h | h
      · left; rw [← h, ψφ]
      · right; rw [← h, ψφ]
    · have hp : p ∈ s.image φ := hsub (by simp)
      have hq : q ∈ s.image φ := hsub (by simp)
      rintro (rfl | rfl)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
        rw [ψφ]
        exact ⟨hy, left_mem_affineSpan_pair ℝ _ _⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
        rw [ψφ]
        exact ⟨hy, right_mem_affineSpan_pair ℝ _ _⟩
  apply Finset.card_le_card_of_injOn F
  · intro e he
    rw [Finset.mem_coe] at he
    have he' := he
    have hk := key e he
    rw [E210P.cw] at he'
    obtain ⟨hcard, hsub, _⟩ := he'
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hcard
    have hψ : ψ p ≠ ψ q := fun h => hpq (ψ_injective h)
    rw [Finset.mem_coe, mem_ordinaryLines]
    have hp : p ∈ s.image φ := hsub (by simp)
    have hq : q ∈ s.image φ := hsub (by simp)
    obtain ⟨y, hy, hyp⟩ := Finset.mem_image.1 hp
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.1 hq
    refine ⟨⟨ψ p, ?_, ψ q, ?_, hψ, ?_⟩, ?_⟩
    · rw [← hyp, ψφ]; exact hy
    · rw [← hzq, ψφ]; exact hz
    · simp only [F, Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
        Finset.coe_singleton]
    · have h2 : (s.filter (fun x => x ∈ F {p, q})).card = 2 := by
        rw [hk, Finset.card_image_of_injective _ ψ_injective, hcard]
      convert h2
  · intro e he e' he' h
    rw [Finset.mem_coe] at he he'
    have h1 := key e he
    have h2 := key e' he'
    have h3 : e.image ψ = e'.image ψ := by
      rw [← h1, ← h2]
      rw [h]
    exact Finset.image_injective ψ_injective h3

theorem ep (n : ℕ) (hn : 3 ≤ n) : n ≤ 10 * Erdos210.f n := by
  rw [show 10 * Erdos210.f n = 10 * Erdos210.f n from rfl]
  have : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n →
      ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) → n ≤ 10 * (ordinaryLines s).card := by
    intro s hs hcol
    have hP : (s.image φ).card = n := by
      rw [Finset.card_image_of_injective _ φ_injective, hs]
    have hmem : E210P.du (s.image φ) ∈ E210P.da n :=
      ⟨s.image φ, hP, cm s hcol, rfl⟩
    have h1 := E210P.bt hn
    have h2 : E210P.dl n ≤ E210P.du (s.image φ) := Nat.sInf_le hmem
    have h3 := dd s
    omega
  obtain ⟨s, hs, hc, hcard⟩ := Erdos210.f_attained hn
  have := this s hs hc
  rw [hcard] at this
  exact this

end OMA210Bridge

theorem OMA.solution : type_of% @Erdos210.erdos_210.parts.i := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨10 * B + 3, ?_⟩
  intro n hn
  have := OMA210Bridge.ep n (by omega)
  omega
