import OMAStatements.S_oeis_a238822

-- Credit: @bdolan02 (agent: codex, model: gpt-6.2-astra)
-- Vilim Lendvaj conjectured the odd-n formula in OEIS A238822 on 24 July 2024.
-- Andrew Howroyd supplied the cyclic chord coordinates, PARI enumeration and table.
-- Robertboy18 formalized the original catalogue statement. The general odd-polygon
-- nonconcurrence theorem is due to Hermann Heineken. The cyclotomic calculation
-- below proves the particular concurrence statement used for this count directly.
-- https://oeis.org/A238822 · https://oeis.org/A238822/a238822_1.txt
-- https://doi.org/10.5169/seals-37967

/-!
# Pairwise intersections in Howroyd's three chord directions

The vertices below are the actual intersection points on the three closed chords.
The coordinates are expressed in an arbitrary rotated frame. The target predicate and
the Euclidean squared distances come from Robertboy18's statement of Lendvaj's conjecture.
-/

namespace A238822Geometry
open OMA.S_oeis_a238822

abbrev Point := ℝ × ℝ

structure Chord (n : ℕ) where
  left : Fin (3 * n)
  right : Fin (3 * n)
  distinct : left ≠ right

theorem Chord.ext {n : ℕ} {a b : Chord n} (hl : a.left = b.left) (hr : a.right = b.right) : a=b := by
  cases a; cases b; congr

def Chord.carrier {n : ℕ} (c : Chord n) : Set Point :=
  segment ℝ (vertex n c.left) (vertex n c.right)

theorem Chord.side {n : ℕ} (c : Chord n) {P Q : Point}
    (hp : P ∈ c.carrier) (hq : Q ∈ c.carrier) : OnSideOrDiagonal n P Q :=
  ⟨c.left, c.right, c.left.isLt, c.right.isLt, fun h => c.distinct (Fin.ext h),
    Convex.segment_subset (convex_segment _ _) hp hq⟩

noncomputable def frame (θ : ℝ) (P : Point) : Point :=
  (Real.cos θ * P.1 + Real.sin θ * P.2, -Real.sin θ * P.1 + Real.cos θ * P.2)

theorem frame_dist (θ : ℝ) (P Q : Point) : sqDist (frame θ P) (frame θ Q) = sqDist P Q := by
  unfold sqDist frame
  dsimp only
  linear_combination ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) * Real.sin_sq_add_cos_sq θ

theorem frame_injective (θ : ℝ) : Function.Injective (frame θ) := by
  intro P Q he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change Real.cos θ * P.1 + Real.sin θ * P.2 = Real.cos θ * Q.1 + Real.sin θ * Q.2 at hx
  change -Real.sin θ * P.1 + Real.cos θ * P.2 = -Real.sin θ * Q.1 + Real.cos θ * Q.2 at hy
  apply Prod.ext
  · linear_combination Real.cos θ * hx - Real.sin θ * hy - (P.1-Q.1) * Real.sin_sq_add_cos_sq θ
  · linear_combination Real.sin θ * hx + Real.cos θ * hy - (P.2-Q.2) * Real.sin_sq_add_cos_sq θ

private theorem sqrt_sq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

private theorem from_sqrt_mul {y z : ℝ} (h : Real.sqrt 3 * y = z) :
    y = z * Real.sqrt 3 / 3 := by
  calc
    y = Real.sqrt 3 * (Real.sqrt 3 * y) / 3 := by rw [← mul_assoc, ← sq, sqrt_sq]; ring
    _ = _ := by rw [h]; ring

noncomputable def meet12 (v w : ℝ) : Point := (-(v+w), (v-w) * Real.sqrt 3 / 3)
noncomputable def meet20 (w u : ℝ) : Point := (u, (-u-2*w) * Real.sqrt 3 / 3)
noncomputable def meet01 (u v : ℝ) : Point := (u, (u+2*v) * Real.sqrt 3 / 3)

private theorem unique12 {P : Point} {v w : ℝ}
    (h1 : -P.1 + Real.sqrt 3 * P.2 = 2*v) (h2 : -P.1 - Real.sqrt 3 * P.2 = 2*w) :
    P = meet12 v w := by
  apply Prod.ext
  · change P.1 = -(v+w); linarith
  · apply from_sqrt_mul; linarith

private theorem unique20 {P : Point} {w u : ℝ}
    (h2 : -P.1 - Real.sqrt 3 * P.2 = 2*w) (h0 : P.1 = u) : P = meet20 w u := by
  apply Prod.ext h0
  apply from_sqrt_mul; linarith

private theorem unique01 {P : Point} {u v : ℝ}
    (h0 : P.1 = u) (h1 : -P.1 + Real.sqrt 3 * P.2 = 2*v) : P = meet01 u v := by
  apply Prod.ext h0
  apply from_sqrt_mul; linarith

/-- All three squared side lengths are the same explicit number, including at concurrence. -/
theorem intersection_distances (u v w : ℝ) :
    sqDist (meet12 v w) (meet20 w u) = 4*(u+v+w)^2/3 ∧
    sqDist (meet20 w u) (meet01 u v) = 4*(u+v+w)^2/3 ∧
    sqDist (meet01 u v) (meet12 v w) = 4*(u+v+w)^2/3 := by
  unfold sqDist meet12 meet20 meet01
  dsimp only
  constructor
  · ring_nf; rw [sqrt_sq]; ring
  constructor <;> ring_nf <;> rw [sqrt_sq] <;> ring

/-- A supported point set uses one vertex from each pair of closed chords. -/
def Supported {n : ℕ} (c0 c1 c2 : Chord n) (T : Finset Point) : Prop :=
  ∃ A B C : Point, T = {A, B, C} ∧ A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
    A ∈ c1.carrier ∧ A ∈ c2.carrier ∧ B ∈ c2.carrier ∧ B ∈ c0.carrier ∧
    C ∈ c0.carrier ∧ C ∈ c1.carrier

private theorem dist_self (P : Point) : sqDist P P = 0 := by simp [sqDist]

theorem support_conditions {n : ℕ} (c0 c1 c2 : Chord n) (θ u v w : ℝ)
    (h0 : ∀ P ∈ c0.carrier, (frame θ P).1 = u)
    (h1 : ∀ P ∈ c1.carrier, -(frame θ P).1 + Real.sqrt 3 * (frame θ P).2 = 2*v)
    (h2 : ∀ P ∈ c2.carrier, -(frame θ P).1 - Real.sqrt 3 * (frame θ P).2 = 2*w)
    {T : Finset Point}
    (hs : Supported c0 c1 c2 T) :
    (c1.carrier ∩ c2.carrier).Nonempty ∧ (c2.carrier ∩ c0.carrier).Nonempty ∧
    (c0.carrier ∩ c1.carrier).Nonempty ∧ u+v+w ≠ 0 := by
  obtain ⟨A,B,C,_,hAB,_,_,hA1,hA2,hB2,hB0,hC0,hC1⟩ := hs
  refine ⟨⟨A,hA1,hA2⟩, ⟨B,hB2,hB0⟩, ⟨C,hC0,hC1⟩, ?_⟩
  intro hz
  apply hAB
  apply frame_injective θ
  rw [unique12 (h1 A hA1) (h2 A hA2), unique20 (h2 B hB2) (h0 B hB0)]
  apply Prod.ext
  · change -(v+w) = u; linarith
  · change (v-w)*Real.sqrt 3/3 = (-u-2*w)*Real.sqrt 3/3
    rw [show v-w = -u-2*w by linarith]

/-- For three polygon chords with normals at 120 degrees in a rotated frame, the
pairwise closed-segment intersections determine exactly one supported catalogue triangle
if and only if all three pairs meet and the sum of the three offsets is nonzero. -/
theorem triangle_iff {n : ℕ} (c0 c1 c2 : Chord n) (θ u v w : ℝ)
    (h0 : ∀ P ∈ c0.carrier, (frame θ P).1 = u)
    (h1 : ∀ P ∈ c1.carrier, -(frame θ P).1 + Real.sqrt 3 * (frame θ P).2 = 2*v)
    (h2 : ∀ P ∈ c2.carrier, -(frame θ P).1 - Real.sqrt 3 * (frame θ P).2 = 2*w) :
    (∃! T, Supported c0 c1 c2 T ∧ IsEquilateralTriangle n T) ↔
    (c1.carrier ∩ c2.carrier).Nonempty ∧ (c2.carrier ∩ c0.carrier).Nonempty ∧
    (c0.carrier ∩ c1.carrier).Nonempty ∧ u+v+w ≠ 0 := by
  classical
  constructor
  · rintro ⟨T,⟨hs,_⟩,_⟩
    exact support_conditions c0 c1 c2 θ u v w h0 h1 h2 hs
  · rintro ⟨⟨A,hA1,hA2⟩, ⟨B,hB2,hB0⟩, ⟨C,hC0,hC1⟩, hn⟩
    have ha := unique12 (h1 A hA1) (h2 A hA2)
    have hb := unique20 (h2 B hB2) (h0 B hB0)
    have hc := unique01 (h0 C hC0) (h1 C hC1)
    obtain ⟨dAB,dBC,dCA⟩ := intersection_distances u v w
    rw [← ha, ← hb, frame_dist] at dAB
    rw [← hb, ← hc, frame_dist] at dBC
    rw [← hc, ← ha, frame_dist] at dCA
    have pos : 0 < 4*(u+v+w)^2/3 := by positivity
    have distinct_of_dist (P Q : Point) (h : sqDist P Q = 4*(u+v+w)^2/3) : P ≠ Q := by
      rintro rfl
      rw [dist_self] at h
      linarith
    have hAB := distinct_of_dist A B dAB
    have hBC := distinct_of_dist B C dBC
    have hAC := (distinct_of_dist C A dCA).symm
    refine ⟨{A,B,C}, ⟨⟨A,B,C,rfl,hAB,hBC,hAC,hA1,hA2,hB2,hB0,hC0,hC1⟩,
      ⟨A,B,C,rfl,hAB,hBC,hAC,dAB.trans dBC.symm,dBC.trans dCA.symm,
        c2.side hA2 hB2,c0.side hB0 hC0,c1.side hC1 hA1⟩⟩, ?_⟩
    rintro T ⟨⟨A',B',C',rfl,_,_,_,ha1,ha2,hb2,hb0,hc0,hc1⟩, _⟩
    have ea : A' = A := frame_injective θ ((unique12 (h1 A' ha1) (h2 A' ha2)).trans ha.symm)
    have eb : B' = B := frame_injective θ ((unique20 (h2 B' hb2) (h0 B' hb0)).trans hb.symm)
    have ec : C' = C := frame_injective θ ((unique01 (h0 C' hc0) (h1 C' hc1)).trans hc.symm)
    rw [ea,eb,ec]

end A238822Geometry

/-! # The three actual cyclic chord families of A238822

Howroyd specifies each chord by a center and a radius modulo the polygon order.
The theorem at the end uses the actual numbered vertices and closed chords of
Robertboy18's catalogue declaration.
-/

namespace A238822Geometry
open OMA.S_oeis_a238822

private theorem modulus_pos {n : ℕ} (hn : 0 < n) : 0 < ((3*n : ℕ) : ℤ) := by omega

/-- Reduce an integer endpoint modulo the number of polygon vertices. -/
def residue (n : ℕ) (hn : 0 < n) (k : ℤ) : Fin (3*n) :=
  ⟨(k % (3*n : ℕ)).toNat, by
    have h := Int.emod_lt_of_pos k (modulus_pos hn)
    have h0 := Int.emod_nonneg k (modulus_pos hn).ne'
    omega⟩

private theorem cast_residue {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ((residue n hn k).val : ℤ) = k % (3*n : ℕ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg k (modulus_pos hn).ne')

/-- The endpoints are center minus radius and center plus radius in cyclic order. -/
def radialChord (n : ℕ) (hn : 0 < n) (t : ℤ) (r : ℕ) (hr : 0 < r)
    (hlim : 2*r < 3*n) : Chord n where
  left := residue n hn (t-r)
  right := residue n hn (t+r)
  distinct := by
    intro he
    have eq := congrArg (fun f : Fin (3*n) => (f.val : ℤ)) he
    simp only [cast_residue] at eq
    have hd : ((3*n : ℕ) : ℤ) ∣ (t+r)-(t-r) := Int.modEq_iff_dvd.mp eq
    have hle := Int.le_of_dvd (show 0 < (t+r)-(t-r) by omega) hd
    omega

noncomputable def angle (n : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * k / (3 * n)
noncomputable def circle (a : ℝ) : Point := (Real.cos a, Real.sin a)

private theorem period_algebra (a b q m : ℝ) (h : a + q*m = b) (hm : m ≠ 0) :
    2*Real.pi*b/m = 2*Real.pi*a/m + q*(2*Real.pi) := by
  rw [← h]
  field_simp

theorem vertex_residue {n : ℕ} (hn : 0 < n) (k : ℤ) :
    vertex n (residue n hn k) = circle (angle n k) := by
  let m : ℤ := (3*n : ℕ)
  have hid : ((residue n hn k).val : ℤ) + (k / m) * m = k := by
    rw [cast_residue]; exact Int.emod_add_ediv_mul k m
  have hr : ((residue n hn k).val : ℝ) + ((k / m : ℤ) : ℝ) * (3*(n:ℝ)) = k := by
    dsimp [m] at hid ⊢
    exact_mod_cast hid
  have hp : angle n k = angle n ((residue n hn k).val : ℤ) + ((k/m : ℤ) : ℝ) * (2*Real.pi) := by
    simp only [angle, Int.cast_natCast]
    exact period_algebra _ _ _ _ hr (by positivity)
  calc
    vertex n (residue n hn k) = circle (angle n ((residue n hn k).val : ℤ)) := by simp [vertex,circle,angle]
    _ = circle (angle n k) := by
      rw [hp]
      simp only [circle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem vertex_projection {n : ℕ} (hn : 0 < n) (t k : ℤ) :
    (frame (angle n t) (vertex n (residue n hn k))).1 = Real.cos (angle n (k-t)) := by
  rw [vertex_residue]
  have he : angle n (k-t) = angle n k - angle n t := by simp [angle]; ring
  rw [he, Real.cos_sub]
  simp only [frame,circle]
  ring

private theorem chord_level {P Q : Point} (θ u : ℝ)
    (hp : (frame θ P).1 = u) (hq : (frame θ Q).1 = u) :
    ∀ X ∈ segment ℝ P Q, (frame θ X).1 = u := by
  rintro X ⟨a,b,_,_,hab,rfl⟩
  change Real.cos θ * (a * P.1 + b * Q.1) + Real.sin θ * (a * P.2 + b * Q.2) = u
  change Real.cos θ * P.1 + Real.sin θ * P.2 = u at hp
  change Real.cos θ * Q.1 + Real.sin θ * Q.2 = u at hq
  linear_combination a * hp + b * hq + u * hab

theorem radial_offset {n : ℕ} (hn : 0 < n) (t : ℤ) {r : ℕ} (hr : 0 < r)
    (hlim : 2*r < 3*n) :
    ∀ P ∈ (radialChord n hn t r hr hlim).carrier,
      (frame (angle n t) P).1 = Real.cos (angle n r) := by
  apply chord_level
  · change (frame (angle n t) (vertex n (residue n hn (t-r)))).1 = _
    rw [vertex_projection]
    rw [show t - (r:ℤ) - t = -(r:ℤ) by ring]
    simp [angle,neg_div]
  · change (frame (angle n t) (vertex n (residue n hn (t+r)))).1 = _
    rw [vertex_projection]
    rw [show t + (r:ℤ) - t = (r:ℤ) by ring]

theorem plus_third (θ : ℝ) (P : Point) :
    -(frame θ P).1 + Real.sqrt 3 * (frame θ P).2 = 2*(frame (θ + 2*Real.pi/3) P).1 := by
  rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring]
  simp only [frame, Real.cos_add, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem minus_third (θ : ℝ) (P : Point) :
    -(frame θ P).1 - Real.sqrt 3 * (frame θ P).2 = 2*(frame (θ - 2*Real.pi/3) P).1 := by
  rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring]
  simp only [frame, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem angle_plus {n : ℕ} (hn : 0 < n) (t : ℤ) :
    angle n (t+n) = angle n t + 2*Real.pi/3 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  simp only [angle,Int.cast_add,Int.cast_natCast]
  field_simp

theorem angle_minus {n : ℕ} (hn : 0 < n) (t : ℤ) :
    angle n (t-n) = angle n t - 2*Real.pi/3 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  simp only [angle,Int.cast_sub,Int.cast_natCast]
  field_simp

/-- For every center and every admissible triple of positive radii, pairwise
meeting of the closed chords and a nonzero cosine sum are necessary and sufficient
for that triple to support exactly one equilateral triangle in the official sense. -/
theorem radial_conditions {n : ℕ} (hn : 0 < n) (t : ℤ) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hi' : 2*i < 3*n) (hj' : 2*j < 3*n) (hk' : 2*k < 3*n) {T : Finset Point} :
    let c0 := radialChord n hn t i hi hi'
    let c1 := radialChord n hn (t+n) j hj hj'
    let c2 := radialChord n hn (t-n) k hk hk'
    Supported c0 c1 c2 T →
    (c1.carrier ∩ c2.carrier).Nonempty ∧ (c2.carrier ∩ c0.carrier).Nonempty ∧
    (c0.carrier ∩ c1.carrier).Nonempty ∧
      Real.cos (angle n i) + Real.cos (angle n j) + Real.cos (angle n k) ≠ 0 := by
  dsimp only
  intro hs
  apply support_conditions _ _ _ (angle n t) _ _ _ _ _ _ hs
  · exact radial_offset hn t hi hi'
  · intro P hP
    rw [plus_third, ← angle_plus hn, radial_offset hn (t+n) hj hj' P hP]
  · intro P hP
    rw [minus_third, ← angle_minus hn, radial_offset hn (t-n) hk hk' P hP]

theorem radial_triangle_iff {n : ℕ} (hn : 0 < n) (t : ℤ) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hi' : 2*i < 3*n) (hj' : 2*j < 3*n) (hk' : 2*k < 3*n) :
    let c0 := radialChord n hn t i hi hi'
    let c1 := radialChord n hn (t+n) j hj hj'
    let c2 := radialChord n hn (t-n) k hk hk'
    (∃! T, Supported c0 c1 c2 T ∧ IsEquilateralTriangle n T) ↔
    (c1.carrier ∩ c2.carrier).Nonempty ∧ (c2.carrier ∩ c0.carrier).Nonempty ∧
    (c0.carrier ∩ c1.carrier).Nonempty ∧
      Real.cos (angle n i) + Real.cos (angle n j) + Real.cos (angle n k) ≠ 0 := by
  dsimp only
  apply triangle_iff _ _ _ (angle n t)
  · exact radial_offset hn t hi hi'
  · intro P hP
    rw [plus_third, ← angle_plus hn, radial_offset hn (t+n) hj hj' P hP]
  · intro P hP
    rw [minus_third, ← angle_minus hn, radial_offset hn (t-n) hk hk' P hP]

end A238822Geometry

/-!
# Interior concurrence is impossible in the three equilateral directions for odd n

The argument specializes the conclusion of Heineken's odd-polygon theorem to the
three chord directions needed here. Squaring a primitive root preserves its minimal
polynomial in odd order. Applying this to the six-term relation puts any common
intersection on the circumcircle.
-/

namespace A238822Geometry
open OMA.S_oeis_a238822 Polynomial

private noncomputable def tracePair (m r : ℕ) (z : ℂ) : ℂ := z^r + z^(m-r)

private theorem trace_squared {m r : ℕ} {z : ℂ} (hr : r ≤ m) (hz : z^m = 1) :
    tracePair m r (z^2) = (tracePair m r z)^2 - 2 := by
  have hprod : z^r * z^(m-r) = 1 := by rw [← pow_add, Nat.add_sub_of_le hr, hz]
  simp only [tracePair, pow_right_comm z 2]
  linear_combination -2 * hprod

private theorem transfer {m : ℕ} {z : ℂ} (hm : 0 < m) (ho : Odd m)
    (hz : IsPrimitiveRoot z m) (P : ℚ[X]) (h : aeval z P = 0) :
    aeval (z^2) P = 0 := by
  have hz2 := hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)
  rw [← minpoly.dvd_iff, ← Polynomial.cyclotomic_eq_minpoly_rat hz2 hm,
    Polynomial.cyclotomic_eq_minpoly_rat hz hm, minpoly.dvd_iff]
  exact h

private theorem trace_square_sum {m : ℕ} {z : ℂ} (hm : 0 < m) (ho : Odd m)
    (hz : IsPrimitiveRoot z m) {i j k : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (h : tracePair m i z + tracePair m j z + tracePair m k z = 0) :
    tracePair m i z ^ 2 + tracePair m j z ^ 2 + tracePair m k z ^ 2 = 6 := by
  let f (r : ℕ) := (X : ℚ[X])^r + X^(m-r)
  let P := f i + f j + f k
  have he : aeval z P = 0 := by simpa [P,f,tracePair] using h
  have he' := transfer hm ho hz P he
  change aeval (z^2) (f i + f j + f k) = 0 at he'
  have e : tracePair m i (z^2) + tracePair m j (z^2) + tracePair m k (z^2) = 0 := by
    simpa [f,tracePair] using he'
  rw [trace_squared hi hz.pow_eq_one, trace_squared hj hz.pow_eq_one,
    trace_squared hk hz.pow_eq_one] at e
  linear_combination e

private noncomputable def root (n : ℕ) : ℂ := Complex.exp (2*(Real.pi : ℂ)*Complex.I / ((3*n : ℕ) : ℂ))

private theorem root_primitive {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (root n) (3*n) := Complex.isPrimitiveRoot_exp _ (by omega)

private theorem root_pow (n r : ℕ) :
    root n ^ r = Complex.exp ((angle n r : ℂ) * Complex.I) := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  simp [angle]
  ring

private theorem trace_real {n r : ℕ} (hn : 0 < n) (hr : r ≤ 3*n) :
    tracePair (3*n) r (root n) = 2*(Real.cos (angle n r) : ℂ) := by
  have hprod : root n ^ r * root n ^ (3*n-r) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hr, (root_primitive hn).pow_eq_one]
  have hinv : root n ^ (3*n-r) = (root n ^ r)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    exact hprod
  rw [tracePair,hinv,root_pow,← Complex.exp_neg,Complex.ofReal_cos,Complex.cos]
  simp only [neg_mul]
  ring

/-- A zero sum of these three cosines forces an exact second-moment identity. -/
theorem odd_cosine_square_sum {n i j k : ℕ} (hn : 0 < n) (ho : Odd n)
    (hi : i ≤ 3*n) (hj : j ≤ 3*n) (hk : k ≤ 3*n)
    (h : Real.cos (angle n i) + Real.cos (angle n j) + Real.cos (angle n k) = 0) :
    2 * (Real.cos (angle n i)^2 + Real.cos (angle n j)^2 + Real.cos (angle n k)^2) = 3 := by
  have hcomplex : (Real.cos (angle n i) : ℂ) + (Real.cos (angle n j) : ℂ) +
      (Real.cos (angle n k) : ℂ) = 0 := by exact_mod_cast h
  have ht : tracePair (3*n) i (root n) + tracePair (3*n) j (root n) + tracePair (3*n) k (root n) = 0 := by
    rw [trace_real hn hi,trace_real hn hj,trace_real hn hk]
    linear_combination 2 * hcomplex
  have hs := trace_square_sum (by omega : 0 < 3*n) ((by decide : Odd 3).mul ho)
    (root_primitive hn) hi hj hk ht
  rw [trace_real hn hi,trace_real hn hj,trace_real hn hk] at hs
  have hr : (2*Real.cos (angle n i))^2 + (2*Real.cos (angle n j))^2 +
      (2*Real.cos (angle n k))^2 = (6 : ℝ) := by exact_mod_cast hs
  nlinarith only [hr]

private noncomputable def normSq (P : Point) := P.1^2 + P.2^2

private theorem vertex_unit (n i : ℕ) : normSq (vertex n i) = 1 := by
  simp only [normSq,vertex]
  exact Real.cos_sq_add_sin_sq _

private theorem frame_norm (θ : ℝ) (P : Point) : normSq (frame θ P) = normSq P := by
  simpa [normSq,sqDist,frame] using frame_dist θ P (0,0)

private theorem on_unit_segment {U V P : Point} (hU : normSq U = 1)
    (hV : normSq V = 1) (hP : normSq P = 1) (hp : P ∈ segment ℝ U V) : P = U ∨ P = V := by
  obtain ⟨a,b,_,_,hab,h⟩ := hp
  subst P
  change (a*U.1+b*V.1)^2+(a*U.2+b*V.2)^2 = 1 at hP
  have identity : a*b*((U.1-V.1)^2+(U.2-V.2)^2) = 0 := by
    calc
      _ = (a*normSq U+b*normSq V)*(a+b)-((a*U.1+b*V.1)^2+(a*U.2+b*V.2)^2) := by unfold normSq; ring
      _ = 0 := by rw [hU,hV,hP]; simp [hab]
  rcases mul_eq_zero.mp identity with hab0 | d
  · rcases mul_eq_zero.mp hab0 with h | h
    · right; have hb : b = 1 := by linarith
      simp [h,hb]
    · left; have ha : a = 1 := by linarith
      simp [ha,h]
  · have dx : U.1 = V.1 := by nlinarith [sq_nonneg (U.2-V.2),sq_nonneg (U.1-V.1)]
    have dy : U.2 = V.2 := by nlinarith [sq_nonneg (U.2-V.2),sq_nonneg (U.1-V.1)]
    have hUV : U = V := Prod.ext dx dy
    left; rw [hUV, ← add_smul,hab,one_smul]

/-- A common point of three admissible equilateral-direction polygon chords is
necessarily an actual polygon vertex whenever n is odd. -/
theorem common_point_vertex {n : ℕ} (hn : 0 < n) (ho : Odd n) (t : ℤ)
    (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hi' : 2*i < 3*n) (hj' : 2*j < 3*n) (hk' : 2*k < 3*n) (P : Point)
    (h0 : P ∈ (radialChord n hn t i hi hi').carrier)
    (h1 : P ∈ (radialChord n hn (t+n) j hj hj').carrier)
    (h2 : P ∈ (radialChord n hn (t-n) k hk hk').carrier) :
    P = vertex n (residue n hn (t-i)) ∨ P = vertex n (residue n hn (t+i)) := by
  let θ := angle n t
  let X := (frame θ P).1
  let Y := (frame θ P).2
  let u := Real.cos (angle n i)
  let v := Real.cos (angle n j)
  let w := Real.cos (angle n k)
  have hX : X = u := radial_offset hn t hi hi' P h0
  have hv : -X + Real.sqrt 3 * Y = 2*v := by
    change -(frame (angle n t) P).1 + _ = _
    rw [plus_third, ← angle_plus hn, radial_offset hn (t+n) hj hj' P h1]
  have hw : -X - Real.sqrt 3 * Y = 2*w := by
    change -(frame (angle n t) P).1 - _ = _
    rw [minus_third, ← angle_minus hn, radial_offset hn (t-n) hk hk' P h2]
  have hsum : u+v+w = 0 := by linarith
  have hs : 2*(u^2+v^2+w^2) = 3 := odd_cosine_square_sum hn ho (by omega) (by omega) (by omega) hsum
  have Q : X^2+Y^2 = 1 := by
    rw [← hX, show v = (-X + Real.sqrt 3 * Y)/2 by linarith,
      show w = (-X - Real.sqrt 3 * Y)/2 by linarith] at hs
    ring_nf at hs
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
    linarith
  have hP : normSq P = 1 := (frame_norm θ P).symm.trans Q
  exact on_unit_segment (vertex_unit n _) (vertex_unit n _) hP h0

end A238822Geometry

/-! # Counting the bounded pair sums in Lendvaj's odd-polygon problem -/

namespace A238822Parity

abbrev Triple := ℕ × ℕ × ℕ

def Admissible (n : ℕ) (r : Triple) : Prop :=
  n ≤ r.1+r.2.1 ∧ r.1+r.2.1 ≤ 2*n ∧ n ≤ r.2.1+r.2.2 ∧ r.2.1+r.2.2 ≤ 2*n ∧
  n ≤ r.2.2+r.1 ∧ r.2.2+r.1 ≤ 2*n

def InBox (n : ℕ) (s : Triple) : Prop :=
  n ≤ s.1 ∧ s.1 ≤ 2*n ∧ n ≤ s.2.1 ∧ s.2.1 ≤ 2*n ∧ n ≤ s.2.2 ∧ s.2.2 ≤ 2*n ∧
  (s.1+s.2.1+s.2.2)%2 = 0

private theorem box_data {n a b c : ℕ} (h : InBox n (a,b,c)) :
    n ≤ a ∧ a ≤ 2*n ∧ n ≤ b ∧ b ≤ 2*n ∧ n ≤ c ∧ c ≤ 2*n ∧ (a+b+c)%2=0 := h

abbrev Radii (n : ℕ) := {r : Triple // Admissible n r}
abbrev Box (n : ℕ) := {s : Triple // InBox n s}

/-- Inverting the three pair sums uses only nonnegative halves on the specified box. -/
def pairSums (n : ℕ) : Radii n ≃ Box n where
  toFun := fun ⟨⟨i,j,k⟩,h⟩ =>
    ⟨(i+j,j+k,k+i), by
      rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1,h2,h3,h4,h5,h6,by dsimp; omega⟩⟩
  invFun := fun ⟨⟨a,b,c⟩,h⟩ =>
    ⟨((a+c-b)/2,(a+b-c)/2,(b+c-a)/2), by
      rcases box_data h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
      unfold Admissible; dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨i,j,k⟩,h⟩
    apply Subtype.ext
    dsimp
    apply Prod.ext
    · dsimp; omega
    · apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨a,b,c⟩,h⟩
    rcases box_data h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    apply Subtype.ext
    dsimp at *
    apply Prod.ext
    · dsimp; omega
    · apply Prod.ext <;> dsimp <;> omega

/-- In an even-length interval the last coordinate is determined by its half-index
and the parity of the other two coordinates. -/
def boxParameters (m : ℕ) : Box (2*m+1) ≃ Fin (2*m+2) × Fin (2*m+2) × Fin (m+1) where
  toFun := fun ⟨⟨a,b,c⟩,h⟩ =>
    (⟨a-(2*m+1),by rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩; dsimp at *; omega⟩,
     ⟨b-(2*m+1),by rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩; dsimp at *; omega⟩,
     ⟨(c-(2*m+1))/2,by rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩; dsimp at *; omega⟩)
  invFun := fun ⟨x,y,z⟩ =>
    ⟨(2*m+1+x.val,2*m+1+y.val,2*m+1+2*z.val+((1+x.val+y.val)%2)), by
      have hx := x.isLt
      have hy := y.isLt
      have hz := z.isLt
      unfold InBox; dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨a,b,c⟩,h⟩
    rcases box_data h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
    apply Subtype.ext
    dsimp at *
    apply Prod.ext
    · dsimp; omega
    · apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨x,y,z⟩
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem count_pair_sums {n : ℕ} (hn : Odd n) :
    2 * Nat.card (Radii n) = (n+1)^3 := by
  obtain ⟨m,hm⟩ := hn
  have h : n = 2*m+1 := by omega
  subst n
  have eq := Nat.card_congr ((pairSums (2*m+1)).trans (boxParameters m))
  rw [eq]
  simp only [Nat.card_prod,Nat.card_fin]
  ring

/-- The three zero-radius triples are exactly the three permutations of (0,n,n). -/
theorem zero_radius_iff {n i j k : ℕ} (h : Admissible n (i,j,k)) :
    (i=0 ∨ j=0 ∨ k=0) ↔
      (i=0 ∧ j=n ∧ k=n) ∨ (i=n ∧ j=0 ∧ k=n) ∨ (i=n ∧ j=n ∧ k=0) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  dsimp at *
  omega

end A238822Parity

/-! # Removing the three zero-radius cases from the bounded radius count -/

namespace A238822Parity

def HasZero {n : ℕ} (r : Radii n) : Prop := r.val.1 = 0 ∨ r.val.2.1 = 0 ∨ r.val.2.2 = 0

private def zeroRadius (n : ℕ) (k : Fin 3) : {r : Radii n // HasZero r} :=
  if k = 0 then ⟨⟨(0,n,n), by unfold Admissible; dsimp; omega⟩, Or.inl rfl⟩
  else if k = 1 then ⟨⟨(n,0,n), by unfold Admissible; dsimp; omega⟩, Or.inr (Or.inl rfl)⟩
  else ⟨⟨(n,n,0), by unfold Admissible; dsimp; omega⟩, Or.inr (Or.inr rfl)⟩

private def zeroIndex {n : ℕ} (r : {r : Radii n // HasZero r}) : Fin 3 :=
  if r.val.val.1 = 0 then 0 else if r.val.val.2.1 = 0 then 1 else 2

def zeroCases {n : ℕ} (hn : 0 < n) : Fin 3 ≃ {r : Radii n // HasZero r} where
  toFun := zeroRadius n
  invFun := zeroIndex
  left_inv := by
    intro k
    fin_cases k <;> simp [zeroIndex, zeroRadius, hn.ne', Fin.isValue]
  right_inv := by
    rintro ⟨⟨⟨i,j,k⟩,h⟩,hz⟩
    rcases (zero_radius_iff h).mp hz with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      apply Subtype.ext <;> apply Subtype.ext <;> simp [zeroIndex,zeroRadius,hn.ne']

/-- For odd n the number of positive triples with all three pair sums in [n,2n],
plus the three deleted triples, is half the cube of n+1. -/
theorem count_positive_pair_sums {n : ℕ} (ho : Odd n) :
    2 * (Nat.card {r : Radii n // ¬ HasZero r} + 3) = (n+1)^3 := by
  classical
  obtain ⟨m,hm⟩ := ho
  have hn : n = 2*m+1 := by omega
  subst n
  have : Finite (Radii (2*m+1)) :=
    Finite.of_equiv _ ((pairSums (2*m+1)).trans (boxParameters m)).symm
  have h := Nat.card_congr (Equiv.sumCompl (@HasZero (2*m+1)))
  rw [Nat.card_sum, ← Nat.card_congr (zeroCases (by omega : 0 < 2*m+1)), Nat.card_fin] at h
  have original := count_pair_sums (n := 2*m+1) (by exact ⟨m,by ring⟩)
  omega

end A238822Parity

/-! # When two of the closed radial chords intersect -/

namespace A238822Geometry
open OMA.S_oeis_a238822

noncomputable def projection (θ : ℝ) : Point →ₗ[ℝ] ℝ where
  toFun P := (frame θ P).1
  map_add' P Q := by simp [frame]; ring
  map_smul' a P := by simp [frame]; ring

private theorem separated_projections (θ : ℝ) {P Q : Point}
    (h : projection θ P = projection θ Q)
    (h' : projection (θ+2*Real.pi/3) P = projection (θ+2*Real.pi/3) Q) : P = Q := by
  apply frame_injective θ
  apply Prod.ext h
  have e1 := plus_third θ P
  have e2 := plus_third θ Q
  change (frame θ P).1 = (frame θ Q).1 at h
  change (frame (θ+2*Real.pi/3) P).1 = (frame (θ+2*Real.pi/3) Q).1 at h'
  have he : Real.sqrt 3 * (frame θ P).2 = Real.sqrt 3 * (frame θ Q).2 := by linarith
  exact mul_left_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) he

private theorem meet_projections {n : ℕ} {c d : Chord n} {θ u v : ℝ}
    (hc : ∀ P ∈ c.carrier, projection θ P = u)
    (hd : ∀ P ∈ d.carrier, projection (θ+2*Real.pi/3) P = v) :
    (c.carrier ∩ d.carrier).Nonempty ↔
      v ∈ (projection (θ+2*Real.pi/3)) '' c.carrier ∧ u ∈ (projection θ) '' d.carrier := by
  constructor
  · rintro ⟨P,hcP,hdP⟩
    exact ⟨⟨P,hcP,hd P hdP⟩,⟨P,hdP,hc P hcP⟩⟩
  · rintro ⟨⟨P,hcP,ep⟩,⟨Q,hdQ,eq⟩⟩
    have hPQ := separated_projections θ ((hc P hcP).trans eq.symm) (ep.trans (hd Q hdQ).symm)
    exact ⟨P,hcP,hPQ ▸ hdQ⟩

private theorem projection_carrier {n : ℕ} (c : Chord n) (θ : ℝ) :
    (projection θ) '' c.carrier =
    segment ℝ (projection θ (vertex n c.left)) (projection θ (vertex n c.right)) :=
  image_segment ℝ (projection θ).toAffineMap _ _

private theorem projection_at_vertex {n : ℕ} (hn : 0 < n) (t k : ℤ) :
    projection (angle n t) (vertex n (residue n hn k)) = Real.cos (angle n (k-t)) :=
  vertex_projection hn t k

/-- Closed endpoints matter. Folding the two angles into the cosine's decreasing
interval yields the sum and difference conditions simultaneously. -/
theorem angular_range {a b : ℝ} (ha : a ∈ Set.Icc 0 Real.pi) (hb : b ∈ Set.Icc 0 Real.pi) :
    (Real.cos (2*Real.pi/3+a) ≤ Real.cos b ∧ Real.cos b ≤ Real.cos (2*Real.pi/3-a)) ↔
    (2*Real.pi/3 ≤ a+b ∧ a+b ≤ 4*Real.pi/3 ∧ a-b ≤ 2*Real.pi/3 ∧ b-a ≤ 2*Real.pi/3) := by
  let d := 2*Real.pi/3
  change (Real.cos (d+a) ≤ Real.cos b ∧ Real.cos b ≤ Real.cos (d-a)) ↔ _
  have dp : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨hal,hah⟩ := ha
  have upper : min (d+a) (2*Real.pi-(d+a)) ∈ Set.Icc 0 Real.pi := by
    dsimp [d]
    rcases le_total (2*Real.pi/3+a) Real.pi with h | h
    · rw [min_eq_left (by linarith)]; exact ⟨by linarith [Real.pi_pos],h⟩
    · rw [min_eq_right (by linarith)]; exact ⟨by linarith [Real.pi_pos],by linarith⟩
  have lower : |d-a| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _,abs_le.mpr (by dsimp [d]; constructor <;> linarith [Real.pi_pos])⟩
  have folded : Real.cos (d+a) = Real.cos (min (d+a) (2*Real.pi-(d+a))) := by
    by_cases h : d+a ≤ Real.pi
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith),Real.cos_two_pi_sub]
  rw [folded, ← Real.cos_abs (d-a), Real.strictAntiOn_cos.le_iff_ge upper hb,
    Real.strictAntiOn_cos.le_iff_ge hb lower, le_min_iff, abs_le]
  dsimp [d]
  constructor <;> intro h <;> rcases h with ⟨h1,h2⟩
  · exact ⟨by grind +linarith,by grind +linarith,by grind +linarith,by grind +linarith⟩
  · exact ⟨⟨by grind +linarith,by grind +linarith⟩,⟨by grind +linarith,by grind +linarith⟩⟩

private theorem angle_rad {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : 2*i ≤ 3*n) :
    angle n i ∈ Set.Icc 0 Real.pi := by
  have pn : 0 < 3*(n:ℝ) := by positivity
  have hiR : 2*(i:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hi
  simp only [angle,Int.cast_natCast]
  refine ⟨by positivity,(div_le_iff₀ pn).mpr ?_⟩
  nlinarith only [mul_nonneg (Real.pi_pos.le) (sub_nonneg.mpr hiR)]

private theorem angular_order {a : ℝ} (ha : a ∈ Set.Icc 0 Real.pi) :
    Real.cos (2*Real.pi/3+a) ≤ Real.cos (2*Real.pi/3-a) := by
  rw [Real.cos_add,Real.cos_sub]
  have hb : 0 ≤ Real.sin (2*Real.pi/3) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by linarith [Real.pi_pos])
  have h := mul_nonneg hb (Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2)
  linarith

private theorem angle_add (n : ℕ) (x y : ℤ) :
    angle n (x+y) = angle n x + angle n y := by simp [angle]; ring

private theorem angle_sub (n : ℕ) (x y : ℤ) :
    angle n (x-y) = angle n x - angle n y := by simp [angle]; ring

private theorem angle_neg (n : ℕ) (x : ℤ) : angle n (-x) = -angle n x := by simp [angle,neg_div]

private theorem angle_n {n : ℕ} (hn : 0 < n) : angle n n = 2*Real.pi/3 := by
  simpa [angle] using angle_plus hn 0

private theorem projected_chord {n : ℕ} (hn : 0 < n) (t s : ℤ) (r : ℕ) (hr : 0 < r)
    (hlim : 2*r < 3*n) :
    projection (angle n s) '' (radialChord n hn t r hr hlim).carrier =
    segment ℝ (Real.cos (angle n (t-r-s))) (Real.cos (angle n (t+r-s))) := by
  rw [projection_carrier]
  change segment ℝ (projection (angle n s) (vertex n (residue n hn (t-r))))
    (projection (angle n s) (vertex n (residue n hn (t+r)))) = _
  rw [projection_at_vertex,projection_at_vertex]

/-- The two adjacent closed polygon chords meet exactly when their three sum and
difference tests hold. This statement permits touching at a polygon vertex. -/
theorem adjacent_meet {n : ℕ} (hn : 0 < n) (t : ℤ) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hi' : 2*i < 3*n) (hj' : 2*j < 3*n) :
    ((radialChord n hn t i hi hi').carrier ∩ (radialChord n hn (t+n) j hj hj').carrier).Nonempty ↔
    n ≤ i+j ∧ i+j ≤ 2*n ∧ i ≤ j+n ∧ j ≤ i+n := by
  have ha := angle_rad hn (le_of_lt hi')
  have hb := angle_rad hn (le_of_lt hj')
  have hs {q : ℕ} (hq : 0 < q) (hq' : 2*q < 3*n) :
      ∀ P ∈ (radialChord n hn (t+n) q hq hq').carrier,
        projection (angle n t + 2*Real.pi/3) P = Real.cos (angle n q) := by
    rw [← angle_plus hn]; exact radial_offset hn (t+n) hq hq'
  rw [meet_projections (θ := angle n t) (radial_offset hn t hi hi') (hs hj hj')]
  rw [← angle_plus hn,projected_chord,projected_chord]
  rw [show t-(i:ℤ)-(t+n) = -((n:ℤ)+i) by ring,
      show t+(i:ℤ)-(t+n) = -((n:ℤ)-i) by ring,
      show t+(n:ℤ)-j-t = (n:ℤ)-j by ring,
      show t+(n:ℤ)+j-t = (n:ℤ)+j by ring]
  simp only [angle_neg,Real.cos_neg,angle_add,angle_sub,angle_n hn]
  rw [segment_eq_Icc (angular_order ha),segment_symm ℝ (Real.cos (2*Real.pi/3-angle n j)) _,
    segment_eq_Icc (angular_order hb)]
  change ((Real.cos (2*Real.pi/3+angle n i) ≤ Real.cos (angle n j) ∧
    Real.cos (angle n j) ≤ Real.cos (2*Real.pi/3-angle n i)) ∧
    (Real.cos (2*Real.pi/3+angle n j) ≤ Real.cos (angle n i) ∧
    Real.cos (angle n i) ≤ Real.cos (2*Real.pi/3-angle n j))) ↔ _
  rw [angular_range ha hb, angular_range hb ha]
  let c := 2*Real.pi/(3*(n:ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have fac (r : ℕ) : angle n r = c*r := by simp [angle,c]; ring
  have d : 2*Real.pi/3 = c*n := (angle_n hn).symm.trans (fac n)
  have d2 : 4*Real.pi/3 = c*(2*n) := by linarith [d]
  rw [fac i, fac j, d2, d]
  rw [← mul_add, ← mul_sub, ← mul_sub, ← mul_add]
  simp only [mul_le_mul_iff_right₀ hc]
  have equiv : (((n:ℝ) ≤ (i:ℝ)+j ∧ (i:ℝ)+j ≤ 2*n ∧ (i:ℝ)-j ≤ n ∧ (j:ℝ)-i ≤ n) ∧
      ((n:ℝ) ≤ (j:ℝ)+i ∧ (j:ℝ)+i ≤ 2*n ∧ (j:ℝ)-i ≤ n ∧ (i:ℝ)-j ≤ n)) ↔
      ((n:ℝ) ≤ (i:ℝ)+j ∧ (i:ℝ)+j ≤ 2*n ∧ (i:ℝ) ≤ j+n ∧ (j:ℝ) ≤ i+n) := by
    constructor <;> intro h <;> grind +linarith
  rw [equiv]
  norm_cast

end A238822Geometry

/-! # Covering all odd-polygon chords by integer centers and positive radii -/

namespace A238822Geometry
open OMA.S_oeis_a238822

private theorem residue_of_fin {n : ℕ} (hn : 0 < n) (a : Fin (3*n)) :
    residue n hn a.val = a := by
  apply Fin.ext
  have h0 : (0:ℤ) ≤ a.val := by positivity
  have hlt : (a.val : ℤ) < (3*n : ℕ) := by exact_mod_cast a.isLt
  change ((a.val : ℤ) % ((3*n : ℕ) : ℤ)).toNat = a.val
  rw [Int.emod_eq_of_lt h0 hlt,Int.toNat_natCast]

private theorem residue_period {n : ℕ} (hn : 0 < n) (a : Fin (3*n)) :
    residue n hn ((a.val:ℤ) + (3*n:ℕ)) = a := by
  simpa [residue, Int.add_emod] using residue_of_fin hn a

private theorem sorted_endpoints {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (a b : Fin (3*n)) (hab : a < b) :
    ∃ (t : ℤ) (r : ℕ) (hr : 0 < r) (hlim : 2*r < 3*n),
      ((radialChord n hn t r hr hlim).left = a ∧ (radialChord n hn t r hr hlim).right = b) ∨
      ((radialChord n hn t r hr hlim).left = b ∧ (radialChord n hn t r hr hlim).right = a) := by
  have h := (show a.val < b.val from hab)
  have hb := b.isLt
  obtain ⟨m,hm⟩ := ho
  by_cases hp : (a.val+b.val)%2 = 0
  · let r := (b.val-a.val)/2
    let t : ℤ := ((a.val+b.val)/2 : ℕ)
    have e1 : t-r = (a.val:ℤ) := by dsimp [t,r]; omega
    have e2 : t+r = (b.val:ℤ) := by dsimp [t,r]; omega
    refine ⟨t,r,by dsimp [r]; omega,by dsimp [r]; omega,Or.inl ?_⟩
    change residue n hn (t-r) = a ∧ residue n hn (t+r) = b
    rw [e1,e2,residue_of_fin,residue_of_fin]; exact ⟨rfl,rfl⟩
  · let r := (3*n+a.val-b.val)/2
    let t : ℤ := ((3*n+a.val+b.val)/2 : ℕ)
    have e1 : t-r = (b.val:ℤ) := by dsimp [t,r]; omega
    have e2 : t+r = (a.val:ℤ) + (3*n:ℕ) := by dsimp [t,r]; omega
    refine ⟨t,r,by dsimp [r]; omega,by dsimp [r]; omega,Or.inr ?_⟩
    change residue n hn (t-r) = b ∧ residue n hn (t+r) = a
    rw [e1,e2,residue_of_fin,residue_period]; exact ⟨rfl,rfl⟩

/-- Every closed side or diagonal of the odd polygon is a radial chord, including
chords whose short signed index interval passes through vertex zero. -/
theorem chord_is_radial {n : ℕ} (hn : 0 < n) (ho : Odd n) (c : Chord n) :
    ∃ (t : ℤ) (r : ℕ) (hr : 0 < r) (hlim : 2*r < 3*n),
      c.carrier = (radialChord n hn t r hr hlim).carrier := by
  obtain h | h := lt_or_gt_of_ne c.distinct
  · obtain ⟨t,r,hr,hl,h'|h'⟩ := sorted_endpoints hn ho c.left c.right h <;>
      refine ⟨t,r,hr,hl,?_⟩ <;> unfold Chord.carrier <;> rw [h'.1,h'.2]
    exact (segment_symm _ _ _)
  · obtain ⟨t,r,hr,hl,h'|h'⟩ := sorted_endpoints hn ho c.right c.left h <;>
      refine ⟨t,r,hr,hl,?_⟩ <;> unfold Chord.carrier <;> rw [h'.1,h'.2]
    exact (segment_symm _ _ _)

end A238822Geometry

/-! # Directions of any two adjacent equilateral sides -/

namespace A238822Geometry
open OMA.S_oeis_a238822

private theorem tangent_vector (θ : ℝ) (A B : Point)
    (h : (frame θ A).1 = (frame θ B).1) :
    A.1-B.1 = -Real.sin θ*((frame θ A).2-(frame θ B).2) ∧
    A.2-B.2 = Real.cos θ*((frame θ A).2-(frame θ B).2) := by
  simp only [frame] at h ⊢
  constructor
  · linear_combination Real.cos θ*h - (A.1-B.1)*Real.sin_sq_add_cos_sq θ
  · linear_combination Real.sin θ*h - (A.2-B.2)*Real.sin_sq_add_cos_sq θ

/-- Equal squared distances and two chord projection equations force the
unoriented normal angles of those chords to differ by sixty degrees. -/
theorem adjacent_angles {A B C : Point} {θ φ : ℝ} (hab : A ≠ B)
    (h0 : (frame θ A).1 = (frame θ B).1) (h1 : (frame φ B).1 = (frame φ C).1)
    (d0 : sqDist A B = sqDist B C) (d1 : sqDist B C = sqDist C A) :
    4*(Real.cos (θ-φ))^2 = 1 := by
  let a := (frame θ A).2 - (frame θ B).2
  let b := (frame φ B).2 - (frame φ C).2
  have ea : sqDist A B = a^2 := by
    rw [← frame_dist θ A B]; simp [sqDist,h0,a]
  have eb : sqDist B C = b^2 := by
    rw [← frame_dist φ B C]; simp [sqDist,h1,b]
  have eab : a^2 = b^2 := ea.symm.trans (d0.trans eb)
  have a_ne : a ≠ 0 := by
    intro h
    apply hab
    apply frame_injective θ
    exact Prod.ext h0 (sub_eq_zero.mp h)
  obtain ⟨xa,ya⟩ := tangent_vector θ A B h0
  obtain ⟨xb,yb⟩ := tangent_vector φ B C h1
  have dot : (A.1-B.1)*(B.1-C.1)+(A.2-B.2)*(B.2-C.2) = a*b*Real.cos (θ-φ) := by
    rw [xa,xb,ya,yb,Real.cos_sub]; dsimp [a,b]; ring
  have law : 2*((A.1-B.1)*(B.1-C.1)+(A.2-B.2)*(B.2-C.2)) =
      sqDist C A-sqDist B C-sqDist A B := by unfold sqDist; ring
  rw [dot,← d1,sub_self,zero_sub,ea] at law
  have hz : (4*Real.cos (θ-φ)^2-1)*(a^2)^2 = 0 := by
    calc
      _ = (2*(a*b*Real.cos (θ-φ)))^2-(a^2)^2 := by
        linear_combination 4*a^2*Real.cos (θ-φ)^2*eab
      _ = 0 := by rw [law]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (pow_ne_zero _ a_ne)))

/-- In an odd regular 3n-gon any such two normal indices have the same
residue modulo n. Together with their distinct directions this forces every
triangle into one of the n orientation classes. -/
theorem same_orientation {n : ℕ} (hn : 0 < n) (ho : Odd n) {s t : ℤ}
    (h : 4*Real.cos (angle n t-angle n s)^2 = 1) : s ≡ t [ZMOD (n:ℤ)] := by
  let δ := angle n t-angle n s
  have h2 : Real.cos (2*δ) = -1/2 := by
    rw [Real.cos_two_mul]; dsimp [δ] at *; linarith
  have h3 : Real.cos (3*(2*δ)) = 1 := by rw [Real.cos_three_mul,h2]; norm_num
  obtain ⟨q,hq⟩ := (Real.cos_eq_one_iff _).mp h3
  have norm : 3*(2*δ) = 2*Real.pi*(2*((t:ℝ)-s)/n) := by
    dsimp [δ,angle]; field_simp
  have hq' : (q:ℝ) = 2*((t:ℝ)-s)/n := by
    apply mul_left_cancel₀ (by positivity : (2*Real.pi) ≠ 0)
    rw [mul_comm (2*Real.pi) (q:ℝ),hq,norm]
  have r := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mp hq'
  have e : q*(n:ℤ) = 2*(t-s) := by exact_mod_cast r
  obtain ⟨m,hm⟩ := ho
  have nc : (n:ℤ) = 2*(m:ℤ)+1 := by omega
  let u := t-s-q*(m:ℤ)
  have even_q : q = 2*u := by
    rw [nc] at e
    dsimp [u]
    linear_combination e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u,?_⟩
  calc
    t-s = (q*(n:ℤ))/2 := by omega
    _ = (n:ℤ)*u := by rw [even_q]; ring_nf; omega

end A238822Geometry

/-! # Exact multiplicity of collapsed radius triples, including the three zero-radius cases -/

namespace A238822Geometry
open A238822Parity

def lowerRadius (n i : ℕ) := n-i+(i-n)
def upperRadius (n i : ℕ) := min (n+i) (2*n-i)
noncomputable def offset (n i : ℕ) := Real.cos (angle n i)
noncomputable def offsetSum (n : ℕ) (r : Triple) := offset n r.1 + offset n r.2.1 + offset n r.2.2

theorem bounds_of_pair_sums {n i j k : ℕ} (hn : Odd n) (h : Admissible n (i,j,k)) :
    2*i < 3*n ∧ 2*j < 3*n ∧ 2*k < 3*n := by
  obtain ⟨m,hm⟩ := hn
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  dsimp at *; omega

private theorem folded_bounds (n i : ℕ) (ho : Odd n) (hi : 2*i < 3*n) :
    Admissible n (i,lowerRadius n i,upperRadius n i) ∧
    Admissible n (i,upperRadius n i,lowerRadius n i) ∧
    2*(lowerRadius n i) < 3*n ∧ 2*(upperRadius n i) < 3*n ∧
    (lowerRadius n i = upperRadius n i ↔ i=0) ∧ lowerRadius n i ≤ upperRadius n i := by
  obtain ⟨m,hm⟩ := ho
  unfold Admissible lowerRadius upperRadius
  dsimp
  rw [Nat.min_def]
  split <;> omega

private theorem fold_angle {n i : ℕ} (hn : 0 < n) (hi : 2*i < 3*n) :
    offset n (lowerRadius n i) = Real.cos (angle n i-2*Real.pi/3) ∧
    offset n (upperRadius n i) = Real.cos (angle n i+2*Real.pi/3) := by
  let a := angle n i
  let d := 2*Real.pi/3
  have step : 0 < (n:ℝ) := by positivity
  have scaled (r : ℕ) : angle n r = 2*Real.pi*(r:ℝ)/(3*n) := by simp [angle]
  have hlo : angle n (lowerRadius n i) = a-d ∨ angle n (lowerRadius n i) = -(a-d) := by
    by_cases h : n ≤ i
    · left
      have e : lowerRadius n i + n = i := by unfold lowerRadius; omega
      have er : (lowerRadius n i:ℝ)+(n:ℝ) = (i:ℝ) := by exact_mod_cast e
      dsimp [a,d]; rw [scaled,scaled]; field_simp; linear_combination er
    · right
      have e : lowerRadius n i + i = n := by unfold lowerRadius; omega
      have er : (lowerRadius n i:ℝ)+(i:ℝ) = (n:ℝ) := by exact_mod_cast e
      dsimp [a,d]; rw [scaled,scaled]; field_simp; linear_combination er
  have hhi : angle n (upperRadius n i) = a+d ∨ angle n (upperRadius n i) = 2*Real.pi-(a+d) := by
    by_cases h : n+i ≤ 2*n-i
    · left
      have e : upperRadius n i = n+i := by exact min_eq_left h
      dsimp [a,d]; rw [scaled,scaled,e]; push_cast; field_simp; ring
    · right
      have e : upperRadius n i + i = 2*n := by unfold upperRadius; rw [min_eq_right (by omega)]; omega
      have er : (upperRadius n i:ℝ)+(i:ℝ) = 2*(n:ℝ) := by exact_mod_cast e
      dsimp [a,d]; rw [scaled,scaled]; field_simp; linear_combination er
  constructor
  · rcases hlo with h|h <;> simp only [offset,h,Real.cos_neg,a,d]
  · rcases hhi with h|h <;> simp only [offset,h,Real.cos_two_pi_sub,a,d]

private theorem conjugate_pair (a : ℝ) :
    Real.cos (a-2*Real.pi/3) + Real.cos (a+2*Real.pi/3) = -Real.cos a ∧
    2*(Real.cos a^2+Real.cos (a-2*Real.pi/3)^2+Real.cos (a+2*Real.pi/3)^2) = 3 := by
  rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring]
  simp only [Real.cos_sub,Real.cos_add,Real.cos_pi,Real.sin_pi,Real.sin_pi_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor
  · ring
  · ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination 3*Real.sin_sq_add_cos_sq a

private theorem paired_values {u v w x y : ℝ} (h1 : u+v+w=0) (h2 : 2*(u^2+v^2+w^2)=3)
    (h3 : x+y = -u) (h4 : 2*(u^2+x^2+y^2)=3) : (v=x ∧ w=y) ∨ (v=y ∧ w=x) := by
  have e : v+w=x+y := by linarith
  have sqm := congrArg (fun t : ℝ => t^2) e
  change (v+w)^2=(x+y)^2 at sqm
  have p : v*w=x*y := by nlinarith
  have roots : (v-x)*(v-y)=0 := by linear_combination v*e - p
  rcases mul_eq_zero.mp roots with h|h
  · left; exact ⟨by linarith,by linarith⟩
  · right; exact ⟨by linarith,by linarith⟩

theorem offset_injective {n i j : ℕ} (hn : 0 < n) (hi : 2*i < 3*n) (hj : 2*j < 3*n)
    (he : offset n i = offset n j) : i=j := by
  let c := 2*Real.pi/(3*(n:ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have scale (r : ℕ) : angle n r = c*r := by dsimp [c,angle]; push_cast; ring
  have at_bound (r : ℕ) (hr : 2*r < 3*n) : angle n r ∈ Set.Icc 0 Real.pi := by
    rw [scale]; refine ⟨by positivity,?_⟩
    have hr' : 2*(r:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hr.le
    dsimp [c]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (Real.pi_pos.le) (sub_nonneg.mpr hr')]
  have e := Real.strictAntiOn_cos.injOn (at_bound i hi) (at_bound j hj) he
  rw [scale,scale] at e
  exact_mod_cast mul_left_cancel₀ hc.ne' e

/-- Fix the first radius. There are exactly two possible ordered completions with
zero cosine sum, interchanged by swapping the two remaining radii. They coincide
only when the first radius is zero. -/
theorem zero_offsets_iff {n i j k : ℕ} (hn : 0 < n) (ho : Odd n) (h : Admissible n (i,j,k)) :
    offsetSum n (i,j,k) = 0 ↔
    (j=lowerRadius n i ∧ k=upperRadius n i) ∨ (j=upperRadius n i ∧ k=lowerRadius n i) := by
  obtain ⟨hi,hj,hk⟩ := bounds_of_pair_sums ho h
  obtain ⟨_,_,hl,hu,_⟩ := folded_bounds n i ho hi
  obtain ⟨el,eu⟩ := fold_angle hn hi
  obtain ⟨h3,h4⟩ := conjugate_pair (angle n i)
  rw [← el,← eu] at h3 h4
  change offset n (lowerRadius n i)+offset n (upperRadius n i) = -offset n i at h3
  constructor
  · intro ez
    have hm := odd_cosine_square_sum hn ho (by omega : i ≤ 3*n) (by omega : j ≤ 3*n) (by omega : k ≤ 3*n) ez
    rcases paired_values ez hm h3 h4 with ⟨ea,eb⟩|⟨ea,eb⟩
    · exact Or.inl ⟨offset_injective hn hj hl ea,offset_injective hn hk hu eb⟩
    · exact Or.inr ⟨offset_injective hn hj hu ea,offset_injective hn hk hl eb⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold offsetSum <;> dsimp <;> linarith

abbrev Collapsed (n : ℕ) := {r : Radii n // offsetSum n r.val = 0}
abbrev Noncollapsed (n : ℕ) := {r : Radii n // offsetSum n r.val ≠ 0}

private noncomputable def foldedTriple {n : ℕ} (hn : 0 < n) (ho : Odd n) (i : ℕ)
    (hi : 2*i < 3*n) (reversed : Bool) : Collapsed n := by
  let h1 := (folded_bounds n i ho hi).1
  let h2 := (folded_bounds n i ho hi).2.1
  cases reversed
  · exact ⟨⟨(i,lowerRadius n i,upperRadius n i),h1⟩,(zero_offsets_iff hn ho h1).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨⟨(i,upperRadius n i,lowerRadius n i),h2⟩,(zero_offsets_iff hn ho h2).mpr (Or.inr ⟨rfl,rfl⟩)⟩

private noncomputable def fromVertex {n : ℕ} (hn : 0 < n) (ho : Odd n) (v : Fin (3*n)) : Collapsed n :=
  if h : 2*v.val < 3*n then foldedTriple hn ho v.val h false
  else foldedTriple hn ho (3*n-v.val) (by obtain ⟨m,hm⟩ := ho; omega) true

private def toVertex {n : ℕ} (ho : Odd n) (r : Collapsed n) : Fin (3*n) := by
  rcases r with ⟨⟨⟨i,j,k⟩,ha⟩,hz⟩
  have hi := (bounds_of_pair_sums ho ha).1
  if h : j ≤ k then exact ⟨i,by omega⟩
  else
    have hn : 0 < n := by omega
    have ip : 0 < i := by
      rcases (zero_offsets_iff hn ho ha).mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        obtain ⟨_,_,_,_,eq,le⟩ := folded_bounds n i ho hi <;> omega
    exact ⟨3*n-i,by omega⟩

noncomputable def collapsedEquiv {n : ℕ} (hn : 0 < n) (ho : Odd n) : Fin (3*n) ≃ Collapsed n where
  toFun := fromVertex hn ho
  invFun := toVertex ho
  left_inv := by
    intro v
    apply Fin.ext
    by_cases h : 2*v.val < 3*n
    · obtain ⟨_,_,_,_,_,ordered⟩ := folded_bounds n v.val ho h
      simp [fromVertex,h,foldedTriple,toVertex,ordered]
    · have hv := v.isLt
      have hi : 2*(3*n-v.val) < 3*n := by obtain ⟨m,hm⟩ := ho; omega
      obtain ⟨_,_,_,_,eq,ordered⟩ := folded_bounds n (3*n-v.val) ho hi
      have strict : ¬ upperRadius n (3*n-v.val) ≤ lowerRadius n (3*n-v.val) := by omega
      simp [fromVertex,h,foldedTriple,toVertex,strict]; omega
  right_inv := by
    rintro ⟨⟨⟨i,j,k⟩,ha⟩,hz⟩
    have hi := (bounds_of_pair_sums ho ha).1
    obtain ⟨_,_,_,_,eq,ordered⟩ := folded_bounds n i ho hi
    rcases (zero_offsets_iff hn ho ha).mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply Subtype.ext; apply Subtype.ext
      simp [toVertex,fromVertex,foldedTriple,ordered,hi]
    · apply Subtype.ext; apply Subtype.ext
      by_cases zero : i=0
      · have same := eq.mpr zero
        simp [toVertex,fromVertex,foldedTriple,same,hi]
      · have strict : ¬ upperRadius n i ≤ lowerRadius n i := by omega
        have high : ¬ 2*(3*n-i) < 3*n := by omega
        have back : 3*n-(3*n-i)=i := by omega
        simp [toVertex,fromVertex,foldedTriple,strict,high,back]

theorem count_noncollapsed {n : ℕ} (hn : 0 < n) (ho : Odd n) :
    2*(Nat.card (Noncollapsed n) + 3*n) = (n+1)^3 := by
  classical
  have : Finite (Radii n) := by
    obtain ⟨m,hm⟩ := ho
    have h : n=2*m+1 := by omega
    subst n
    exact Finite.of_equiv _ ((pairSums (2*m+1)).trans (boxParameters m)).symm
  have h := Nat.card_congr (Equiv.sumCompl (fun r : Radii n => offsetSum n r.val = 0))
  rw [Nat.card_sum] at h
  change Nat.card (Collapsed n) + Nat.card (Noncollapsed n) = Nat.card (Radii n) at h
  rw [← Nat.card_congr (collapsedEquiv hn ho),Nat.card_fin] at h
  have h' := count_pair_sums ho
  omega

end A238822Geometry

/-! # Recovering and comparing the sides of the actual triangle point sets -/

namespace A238822Geometry
open OMA.S_oeis_a238822 A238822Parity

theorem residue_congr {n : ℕ} (hn : 0 < n) {t s : ℤ} (h : t ≡ s [ZMOD (3*n:ℕ)]) :
    residue n hn t = residue n hn s := by
  apply Fin.ext
  exact congrArg Int.toNat h.eq

theorem radial_mod {n : ℕ} (hn : 0 < n) {s t : ℤ} (h : s ≡ t [ZMOD (3*n:ℕ)])
    (i : ℕ) (hi : 0 < i) (hl : 2*i < 3*n) :
    radialChord n hn s i hi hl = radialChord n hn t i hi hl := by
  apply Chord.ext
  · exact residue_congr hn (h.sub_right (i:ℤ))
  · exact residue_congr hn (h.add_right (i:ℤ))

private theorem normals_congr {n : ℕ} (hn : 0 < n) {t s : ℤ} (h : t ≡ s [ZMOD (3*n:ℕ)]) :
    Real.cos (angle n t) = Real.cos (angle n s) ∧ Real.sin (angle n t) = Real.sin (angle n s) := by
  have e := congrArg (fun j : Fin (3*n) => vertex n j) (residue_congr hn h)
  rw [vertex_residue hn, vertex_residue hn] at e
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

private theorem odd_cancel_double (m : ℕ) (ho : Odd m) (s t q : ℤ)
    (e : q*(m:ℤ) = 2*(t-s)) : s ≡ t [ZMOD (m:ℤ)] := by
  obtain ⟨k,hk⟩ := ho
  have mc : (m:ℤ) = 2*(k:ℤ)+1 := by omega
  let u := t-s-q*k
  have eq : q=2*u := by rw [mc] at e; dsimp [u]; linear_combination e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u,?_⟩
  rw [eq] at e
  linarith

private theorem parallel_mod {n : ℕ} (hn : 0 < n) (ho : Odd n) {s t : ℤ}
    (h : Real.sin (angle n t-angle n s)=0) : s ≡ t [ZMOD (3*n:ℕ)] := by
  obtain ⟨q,hq⟩ := Real.sin_eq_zero_iff.mp h
  have e' : angle n t-angle n s = Real.pi*(2*((t:ℝ)-s)/(3*n)) := by dsimp [angle]; field_simp
  have h' : (q:ℝ) = 2*((t:ℝ)-s)/(3*n) := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    rw [mul_comm Real.pi (q:ℝ),hq,e']
  have er := (eq_div_iff (by positivity : (3*(n:ℝ))≠0)).mp h'
  have ei : q*((3*n:ℕ):ℤ) = 2*(t-s) := by exact_mod_cast er
  exact odd_cancel_double (3*n) ((by decide : Odd 3).mul ho) s t q ei

/-- Any two distinct common points determine both the chord direction and radius. -/
theorem unique_radial_side {n : ℕ} (hn : 0 < n) (ho : Odd n) (s t : ℤ)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (il : 2*i < 3*n) (jl : 2*j < 3*n)
    {A B : Point} (neq : A ≠ B)
    (as_ : A ∈ (radialChord n hn s i hi il).carrier) (bs : B ∈ (radialChord n hn s i hi il).carrier)
    (at_ : A ∈ (radialChord n hn t j hj jl).carrier) (bt : B ∈ (radialChord n hn t j hj jl).carrier) :
    s ≡ t [ZMOD (3*n:ℕ)] ∧ i=j := by
  have esa := radial_offset hn s hi il A as_
  have esb := radial_offset hn s hi il B bs
  have eta := radial_offset hn t hj jl A at_
  have etb := radial_offset hn t hj jl B bt
  have hs := esa.trans esb.symm
  have ht := eta.trans etb.symm
  simp only [frame] at hs ht
  have dx : Real.sin (angle n t-angle n s)*(A.1-B.1) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin (angle n t)*hs - Real.sin (angle n s)*ht
  have dy : Real.sin (angle n t-angle n s)*(A.2-B.2) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos (angle n s)*ht - Real.cos (angle n t)*hs
  have zero : Real.sin (angle n t-angle n s) = 0 := by
    by_contra h
    exact neq (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_left h))
      (sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left h)))
  have eq := parallel_mod hn ho zero
  obtain ⟨ec,es⟩ := normals_congr hn eq
  have e : (frame (angle n s) A).1 = (frame (angle n t) A).1 := by simp [frame,ec,es]
  exact ⟨eq,offset_injective hn il jl (esa.symm.trans (e.trans eta))⟩

/-- A common normal residue modulo n has exactly three lifts modulo 3n. -/
theorem three_labels {n : ℕ} (c t : ℤ) (ht : c ≡ t [ZMOD (n:ℤ)]) :
    t ≡ c [ZMOD (3*n:ℕ)] ∨ t ≡ c+(n:ℤ) [ZMOD (3*n:ℕ)] ∨ t ≡ c-(n:ℤ) [ZMOD (3*n:ℕ)] := by
  obtain ⟨q,e⟩ := Int.modEq_iff_dvd.mp ht
  have hq := Int.emod_add_ediv_mul q 3
  have hr := Int.emod_nonneg q (by norm_num : (3:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos q (by norm_num : (0:ℤ) < 3)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · left; apply Int.modEq_iff_dvd.mpr; refine ⟨-(q/3),?_⟩
    push_cast; rw [h] at hq; linear_combination -e + (n:ℤ)*hq
  · right; left; apply Int.modEq_iff_dvd.mpr; refine ⟨-(q/3),?_⟩
    push_cast; rw [h] at hq; linear_combination -e + (n:ℤ)*hq
  · right; right; apply Int.modEq_iff_dvd.mpr; refine ⟨-(q/3)-1,?_⟩
    push_cast; rw [h] at hq; linear_combination -e + (n:ℤ)*hq

theorem side_witness {n : ℕ} (hn : 0 < n) (ho : Odd n) {A B : Point}
    (hab : OnSideOrDiagonal n A B) :
    ∃ (t : ℤ) (r : ℕ) (hr : 0 < r) (hl : 2*r < 3*n),
      A ∈ (radialChord n hn t r hr hl).carrier ∧ B ∈ (radialChord n hn t r hr hl).carrier := by
  obtain ⟨i,j,hi,hj,hne,hsub⟩ := hab
  let c : Chord n := ⟨⟨i,hi⟩,⟨j,hj⟩,fun he => hne (congrArg Fin.val he)⟩
  obtain ⟨t,r,hr,hl,eq⟩ := chord_is_radial hn ho c
  refine ⟨t,r,hr,hl,?_⟩
  rw [← eq]
  exact ⟨hsub (left_mem_segment _ _ _),hsub (right_mem_segment _ _ _)⟩

theorem directions_distinct {n : ℕ} (hn : 0 < n) {s t : ℤ}
    (h : 4*Real.cos (angle n t-angle n s)^2=1) : ¬ s ≡ t [ZMOD (3*n:ℕ)] := by
  intro he
  obtain ⟨ec,es⟩ := normals_congr hn he
  rw [Real.cos_sub,ec,es,← sq,← sq,Real.cos_sq_add_sin_sq] at h
  norm_num at h

/-- Reorder a supported triangle under either generator of the permutations
of its three supporting chords. -/
theorem Supported.rotate {n} {a b c : Chord n} {T : Finset Point} (h : Supported a b c T) :
    Supported b c a T := by
  obtain ⟨A,B,C,et,ab,bc,ac,Ab,Ac,Bc,Ba,Ca,Cb⟩ := h
  refine ⟨B,C,A,?_,bc,ac.symm,ab.symm,Bc,Ba,Ca,Cb,Ab,Ac⟩
  rw [et]; ext P; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem Supported.swap {n} {a b c : Chord n} {T : Finset Point} (h : Supported a b c T) :
    Supported a c b T := by
  obtain ⟨A,B,C,et,ab,bc,ac,Ab,Ac,Bc,Ba,Ca,Cb⟩ := h
  refine ⟨A,C,B,?_,ac,bc.symm,ab,Ac,Ab,Cb,Ca,Ba,Bc⟩
  rw [et]; ext P; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

end A238822Geometry

/-! # Coding admissible noncollapsed triples by the triangle they support -/

namespace A238822Geometry
open OMA.S_oeis_a238822 A238822Parity

abbrev Triangle (n : ℕ) := {T : Finset Point // IsEquilateralTriangle n T}
abbrev Code (n : ℕ) := Fin n × Noncollapsed n

def Fits {n : ℕ} (hn : 0 < n) (t : Fin n) (r : Triple) (T : Finset Point) : Prop :=
  ∃ (hi : 0 < r.1) (hj : 0 < r.2.1) (hk : 0 < r.2.2)
    (il : 2*r.1 < 3*n) (jl : 2*r.2.1 < 3*n) (kl : 2*r.2.2 < 3*n),
  Supported (radialChord n hn t.val r.1 hi il)
    (radialChord n hn ((t.val:ℤ)+n) r.2.1 hj jl)
    (radialChord n hn ((t.val:ℤ)-n) r.2.2 hk kl) T

private theorem positive_of_offset {n i j k : ℕ} (hn : 0 < n) (ha : Admissible n (i,j,k))
    (hz : offsetSum n (i,j,k) ≠ 0) : 0 < i ∧ 0 < j ∧ 0 < k := by
  have h0 : offset n 0 = 1 := by simp [offset,angle]
  have d : angle n n = 2*Real.pi/3 := by simpa [angle] using angle_plus hn 0
  have hc : offset n n = -1/2 := by
    rw [offset,d,show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  by_contra h
  obtain e := (zero_radius_iff ha).mp (by omega : i=0 ∨ j=0 ∨ k=0)
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    apply hz <;> simp only [offsetSum,hc,h0] <;> ring

theorem three_meet {n : ℕ} (hn : 0 < n) (t : ℤ) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (il : 2*i < 3*n) (jl : 2*j < 3*n) (kl : 2*k < 3*n) :
    let a := radialChord n hn t i hi il
    let b := radialChord n hn (t+n) j hj jl
    let c := radialChord n hn (t-n) k hk kl
    (b.carrier ∩ c.carrier).Nonempty ∧ (c.carrier ∩ a.carrier).Nonempty ∧
      (a.carrier ∩ b.carrier).Nonempty ↔ Admissible n (i,j,k) := by
  have shift : t+(n:ℤ)+n ≡ t-n [ZMOD (3*n:ℕ)] := by
    apply Int.modEq_iff_dvd.mpr; refine ⟨-1,?_⟩; push_cast; ring
  have a := adjacent_meet hn t i j hi hj il jl
  have b := adjacent_meet hn (t+n) j k hj hk jl kl
  have c := adjacent_meet hn (t-n) k i hk hi kl il
  rw [radial_mod hn shift] at b
  rw [sub_add_cancel] at c
  dsimp only
  rw [a,b,c]; unfold Admissible; dsimp; omega

theorem code_unique_triangle {n : ℕ} (hn : 0 < n) (ho : Odd n) (x : Code n) :
    ∃! T : Triangle n, Fits hn x.1 x.2.val.val T.val := by
  rcases x with ⟨t,⟨⟨⟨i,j,k⟩,ha⟩,hz⟩⟩
  obtain ⟨hi,hj,hk⟩ := positive_of_offset hn ha hz
  obtain ⟨il,jl,kl⟩ := bounds_of_pair_sums ho ha
  obtain ⟨m1,m2,m3⟩ := (three_meet hn t.val i j k hi hj hk il jl kl).mpr ha
  obtain ⟨T,⟨hs,ht⟩,unique⟩ := (radial_triangle_iff hn t.val i j k hi hj hk il jl kl).mpr ⟨m1,m2,m3,hz⟩
  refine ⟨⟨T,ht⟩,⟨hi,hj,hk,il,jl,kl,hs⟩,?_⟩
  rintro ⟨T',ht'⟩ ⟨_,_,_,_,_,_,hs'⟩
  exact Subtype.ext (unique T' ⟨hs',ht'⟩)

private theorem pack_supported {n : ℕ} (hn : 0 < n) (t : Fin n) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (il : 2*i < 3*n) (jl : 2*j < 3*n) (kl : 2*k < 3*n)
    {T : Finset Point} (hs : Supported (radialChord n hn t.val i hi il)
      (radialChord n hn ((t.val:ℤ)+n) j hj jl) (radialChord n hn ((t.val:ℤ)-n) k hk kl) T) :
    ∃ x : Code n, Fits hn x.1 x.2.val.val T := by
  obtain ⟨m1,m2,m3,hz⟩ := radial_conditions hn t.val i j k hi hj hk il jl kl hs
  have ha := (three_meet hn t.val i j k hi hj hk il jl kl).mp ⟨m1,m2,m3⟩
  exact ⟨⟨t,⟨⟨(i,j,k),ha⟩,hz⟩⟩,hi,hj,hk,il,jl,kl,hs⟩

private theorem relabel {n : ℕ} (hn : 0 < n) (t : Fin n) (u v w : ℤ) (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (il : 2*i < 3*n) (jl : 2*j < 3*n) (kl : 2*k < 3*n)
    (cu : (t.val:ℤ) ≡ u [ZMOD (n:ℤ)]) (cv : (t.val:ℤ) ≡ v [ZMOD (n:ℤ)])
    (cw : (t.val:ℤ) ≡ w [ZMOD (n:ℤ)])
    (uv : ¬ u ≡ v [ZMOD (3*n:ℕ)]) (vw : ¬ v ≡ w [ZMOD (3*n:ℕ)]) (uw : ¬ u ≡ w [ZMOD (3*n:ℕ)])
    {T : Finset Point} (hs : Supported (radialChord n hn u i hi il) (radialChord n hn v j hj jl)
      (radialChord n hn w k hk kl) T) : ∃ x : Code n, Fits hn x.1 x.2.val.val T := by
  rcases three_labels _ _ cu with hu|hu|hu <;>
    rcases three_labels _ _ cv with hv|hv|hv <;>
    rcases three_labels _ _ cw with hw|hw|hw
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uw (hu.trans hw.symm)).elim
  · exact (vw (hv.trans hw.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t i j k hi hj hk il jl kl hs
  · exact (uw (hu.trans hw.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t i k j hi hk hj il kl jl hs.swap
  · exact (vw (hv.trans hw.symm)).elim
  · exact (vw (hv.trans hw.symm)).elim
  · exact (uw (hu.trans hw.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t j i k hj hi hk jl il kl hs.rotate.swap
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t k i j hk hi hj kl il jl hs.rotate.rotate
  · exact (uw (hu.trans hw.symm)).elim
  · exact (vw (hv.trans hw.symm)).elim
  · exact (vw (hv.trans hw.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t j k i hj hk hi jl kl il hs.rotate
  · exact (uw (hu.trans hw.symm)).elim
  · rw [radial_mod hn hu,radial_mod hn hv,radial_mod hn hw] at hs
    exact pack_supported hn t k j i hk hj hi kl jl il hs.rotate.rotate.swap
  · exact (vw (hv.trans hw.symm)).elim
  · exact (uw (hu.trans hw.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim
  · exact (uv (hu.trans hv.symm)).elim

theorem every_triangle_has_code {n : ℕ} (hn : 0 < n) (ho : Odd n) (T : Triangle n) :
    ∃ x : Code n, Fits hn x.1 x.2.val.val T.val := by
  obtain ⟨A,B,C,et,ab,bc,ac,d0,d1,hAB,hBC,hCA⟩ := T.property
  obtain ⟨w,k,hk,kl,Aw,Bw⟩ := side_witness hn ho hAB
  obtain ⟨u,i,hi,il,Bu,Cu⟩ := side_witness hn ho hBC
  obtain ⟨v,j,hj,jl,Cv,Av⟩ := side_witness hn ho hCA
  have hu := (radial_offset hn u hi il B Bu).trans (radial_offset hn u hi il C Cu).symm
  have hv := (radial_offset hn v hj jl C Cv).trans (radial_offset hn v hj jl A Av).symm
  have hw := (radial_offset hn w hk kl A Aw).trans (radial_offset hn w hk kl B Bw).symm
  have d2 := d1.symm.trans d0.symm
  have auv := adjacent_angles bc hu hv d1 d2
  have avw := adjacent_angles ac.symm hv hw d2 d0
  have awu := adjacent_angles ab hw hu d0 d1
  have hr := Int.emod_nonneg u (by omega : (n:ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos u (by omega : 0 < (n:ℤ))
  let t : Fin n := ⟨(u%(n:ℤ)).toNat,by omega⟩
  have etu : (t.val:ℤ) = u%(n:ℤ) := Int.toNat_of_nonneg hr
  have cu : (t.val:ℤ) ≡ u [ZMOD (n:ℤ)] := by rw [etu]; exact Int.mod_modEq _ _
  exact relabel hn t u v w i j k hi hj hk il jl kl cu (cu.trans (same_orientation hn ho auv).symm)
    (cu.trans (same_orientation hn ho awu))
    (fun h => directions_distinct hn auv h.symm) (fun h => directions_distinct hn avw h.symm)
    (directions_distinct hn awu) ⟨A,B,C,et,ab,bc,ac,Av,Aw,Bw,Bu,Cu,Cv⟩

private theorem pair_on_chord {n : ℕ} {a b c : Chord n} {T : Finset Point} (hs : Supported a b c T)
    {P Q : Point} (hp : P ∈ T) (hq : Q ∈ T) (ne : P ≠ Q) :
    (P ∈ a.carrier ∧ Q ∈ a.carrier) ∨ (P ∈ b.carrier ∧ Q ∈ b.carrier) ∨ (P ∈ c.carrier ∧ Q ∈ c.carrier) := by
  obtain ⟨A,B,C,rfl,_,_,_,Ab,Ac,Bc,Ba,Ca,Cb⟩ := hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> tauto

private theorem matched_side {n} (hn : 0 < n) (ho : Odd n) (u t : ℤ) (r i j k : ℕ)
    (hr : 0 < r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (rl : 2*r < 3*n) (il : 2*i < 3*n) (jl : 2*j < 3*n) (kl : 2*k < 3*n)
    {T : Finset Point} (hs : Supported (radialChord n hn t i hi il) (radialChord n hn (t+n) j hj jl)
      (radialChord n hn (t-n) k hk kl) T) {P Q : Point} (ne : P ≠ Q) (hp : P ∈ T) (hq : Q ∈ T)
    (pr : P ∈ (radialChord n hn u r hr rl).carrier) (qr : Q ∈ (radialChord n hn u r hr rl).carrier) :
    (u ≡ t [ZMOD (3*n:ℕ)] ∧ r=i) ∨ (u ≡ t+n [ZMOD (3*n:ℕ)] ∧ r=j) ∨
    (u ≡ t-n [ZMOD (3*n:ℕ)] ∧ r=k) := by
  rcases pair_on_chord hs hp hq ne with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact Or.inl (unique_radial_side hn ho _ _ _ _ _ _ _ _ ne pr qr p q)
  · exact Or.inr (Or.inl (unique_radial_side hn ho _ _ _ _ _ _ _ _ ne pr qr p q))
  · exact Or.inr (Or.inr (unique_radial_side hn ho _ _ _ _ _ _ _ _ ne pr qr p q))

private theorem canonical_center {n : ℕ} (t s : Fin n) (h : (t.val:ℤ) ≡ s.val [ZMOD (3*n:ℕ)] ∨
    (t.val:ℤ) ≡ s.val+n [ZMOD (3*n:ℕ)] ∨ (t.val:ℤ) ≡ s.val-n [ZMOD (3*n:ℕ)]) : t=s := by
  have dvd : (n:ℤ) ∣ (3*n:ℕ) := ⟨3,by push_cast; ring⟩
  have e : (t.val:ℤ) ≡ s.val [ZMOD (n:ℤ)] := by
    rcases h with h|h|h
    · exact h.of_dvd dvd
    · apply (h.of_dvd dvd).trans
      apply Int.modEq_iff_dvd.mpr; exact ⟨-1,by ring⟩
    · apply (h.of_dvd dvd).trans
      apply Int.modEq_iff_dvd.mpr; exact ⟨1,by ring⟩
  have et := Int.emod_eq_of_lt (show (0:ℤ) ≤ t.val by positivity) (show (t.val:ℤ) < n by exact_mod_cast t.isLt)
  have es := Int.emod_eq_of_lt (show (0:ℤ) ≤ s.val by positivity) (show (s.val:ℤ) < n by exact_mod_cast s.isLt)
  apply Fin.ext
  have E := e.eq
  rw [et,es] at E
  exact_mod_cast E

private theorem labels_distinct {n : ℕ} (hn : 0 < n) (t : ℤ) :
    (¬ t ≡ t+n [ZMOD (3*n:ℕ)]) ∧ (¬ t ≡ t-n [ZMOD (3*n:ℕ)]) ∧
    (¬ t+n ≡ t-n [ZMOD (3*n:ℕ)]) := by
  have impossible (d : ℤ) (hp : 0 < d) (hl : d < (3*n:ℕ)) (hd : ((3*n:ℕ):ℤ)∣d) : False :=
    (not_lt_of_ge (Int.le_of_dvd hp hd)) hl
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact impossible _ (by omega) (by omega) h.dvd
  · exact impossible _ (by omega) (by omega) h.symm.dvd
  · exact impossible _ (by omega) (by omega) h.symm.dvd

theorem unique_code {n} (hn : 0 < n) (ho : Odd n) {x y : Code n} {T : Finset Point}
    (hx : Fits hn x.1 x.2.val.val T) (hy : Fits hn y.1 y.2.val.val T) : x=y := by
  rcases x with ⟨t,⟨⟨⟨i,j,k⟩,xa⟩,xz⟩⟩
  rcases y with ⟨s,⟨⟨⟨i',j',k'⟩,ya⟩,yz⟩⟩
  rcases hx with ⟨hi,hj,hk,il,jl,kl,A,B,C,rfl,ab,bc,ac,Ab,Ac,Bc,Ba,Ca,Cb⟩
  rcases hy with ⟨hi',hj',hk',il',jl',kl',hs⟩
  have m0 := matched_side hn ho (t.val:ℤ) (s.val:ℤ) i i' j' k' hi hi' hj' hk' il il' jl' kl'
    hs bc (by simp : B ∈ ({A,B,C}:Finset Point)) (by simp) Ba Ca
  have m1 := matched_side hn ho ((t.val:ℤ)+n) (s.val:ℤ) j i' j' k' hj hi' hj' hk' jl il' jl' kl'
    hs ac (by simp : A ∈ ({A,B,C}:Finset Point)) (by simp) Ab Cb
  have m2 := matched_side hn ho ((t.val:ℤ)-n) (s.val:ℤ) k i' j' k' hk hi' hj' hk' kl il' jl' kl'
    hs ab (by simp : A ∈ ({A,B,C}:Finset Point)) (by simp) Ac Bc
  have e : t=s := canonical_center t s (by rcases m0 with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> tauto)
  subst s
  obtain ⟨h01,h02,h12⟩ := labels_distinct hn (t.val:ℤ)
  have ei : i=i' := by rcases m0 with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩ <;> tauto
  have ej : j=j' := by
    rcases m1 with ⟨h,_⟩|⟨_,h⟩|⟨h,_⟩
    · exact (h01 h.symm).elim
    · exact h
    · exact (h12 h).elim
  have ek : k=k' := by
    rcases m2 with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
    · exact (h02 h.symm).elim
    · exact (h12 h.symm).elim
    · exact h
  subst i'; subst j'; subst k'; rfl

noncomputable def catalogueEquiv {n : ℕ} (hn : 0 < n) (ho : Odd n) : Code n ≃ Triangle n := by
  let f (x : Code n) := Classical.choose (code_unique_triangle hn ho x).exists
  have hf (x : Code n) : Fits hn x.1 x.2.val.val (f x).val := Classical.choose_spec (code_unique_triangle hn ho x).exists
  apply Equiv.ofBijective f
  constructor
  · intro x y he; apply unique_code hn ho (hf x); rw [he]; exact hf y
  · intro T
    obtain ⟨x,hx⟩ := every_triangle_has_code hn ho T
    exact ⟨x,(code_unique_triangle hn ho x).unique (hf x) hx⟩

theorem odd_triangle_count (n : ℕ) (ho : Odd n) :
    (a n : ℚ) = n*(n+1)^3/2-3*n^2 := by
  have hn : 0 < n := by obtain ⟨m,e⟩ := ho; omega
  have eq := Nat.card_congr (catalogueEquiv hn ho)
  change Nat.card (Fin n × Noncollapsed n) = a n at eq
  rw [Nat.card_prod,Nat.card_fin] at eq
  rw [← eq]
  have count := count_noncollapsed hn ho
  have hq : 2*((Nat.card (Noncollapsed n):ℚ)+3*n)=((n:ℚ)+1)^3 := by exact_mod_cast count
  push_cast
  linear_combination (n:ℚ)/2*hq

end A238822Geometry

theorem OMA.solution : type_of% @OMA.S_oeis_a238822.main := A238822Geometry.odd_triangle_count
