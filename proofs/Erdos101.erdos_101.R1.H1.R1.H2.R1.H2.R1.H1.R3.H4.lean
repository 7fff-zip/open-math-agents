import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H4: hypothesis H4 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @sarrazola
-- H4 asks for Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1 under three extra premises. That step is
-- already proved on main (proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.lean, the fixed-matching
-- specialization of the locus proof by @ubuwaits). Its proof is reproduced verbatim below with the
-- final theorem renamed to Erdos101AncestorR3.parent_H1; H4 then ignores its premises and applies it.

-- Fixed-matching specialization of the locus proof by @ubuwaits, merged PR #30234.
-- uses note #197899
namespace Erdos101OrderedGrid

open scoped Classical

abbrev Pos := ℕ × ℕ

def block (k : ℕ) (p : Pos) : Pos := (p.1/k,p.2/k)
def fiber (G : Finset Pos) (k : ℕ) (c : Pos) := G.filter (fun p => block k p = c)
def occupied (G : Finset Pos) (k : ℕ) := G.image (block k)
def good (G : Finset Pos) (k r : ℕ) := (occupied G k).filter (fun c => r ≤ (fiber G k c).card)

end Erdos101OrderedGrid

noncomputable section
namespace Erdos101Parabola
open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
end Erdos101Parabola
end

/-
# A bound on the number of partners of one external secant center

Three noncollinear target endpoints suffice. The proof works over every
field, including the complex field used for generic samples on a curve.
-/

noncomputable section

namespace Erdos101SecantFibers

open MvPolynomial
open scoped Classical

variable {k : Type*} [Field k]

end Erdos101SecantFibers
end

noncomputable section

namespace Erdos101SecantSamples

open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

private lemma avoid_pairs (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (P : Finset (ι × ι)) (hN : 8*P.card < E.card) :
    ∃ c ∈ E, ∀ z ∈ P, left c ∉ line[ℝ,left z.1,left z.2] ∧ right c ∉ line[ℝ,right z.1,right z.2] := by
  classical
  let hit (f : ι → ℝ²) (z : ι × ι) := E.filter (fun i => f i ∈ line[ℝ,f z.1,f z.2])
  have hcount (f : ι → ℝ²) (hinj : Set.InjOn f E) (hf : ∀ i ∈ E, f i ∈ S) (z) :
      (hit f z).card ≤ 4 := by
    apply le_trans _ (line_card S hcap (f z.1) (f z.2))
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hf i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    · exact hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))
  let B := P.biUnion (fun z => hit left z ∪ hit right z)
  have hB : B.card ≤ 8*P.card := calc
    _ ≤ ∑ z ∈ P, (hit left z ∪ hit right z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ P, 8 := Finset.sum_le_sum (fun z _ => (Finset.card_union_le ..).trans
      (Nat.add_le_add (hcount left hl (fun i hi => (hs i hi).1) z)
        (hcount right hr (fun i hi => (hs i hi).2) z)))
    _ = _ := by simp [mul_comm]
  obtain ⟨c,hc⟩ := Finset.sdiff_nonempty_of_card_lt_card (hB.trans_lt hN)
  obtain ⟨hcE,hout⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c,hcE,fun z hz => ⟨fun h => hout ?_,fun h => hout ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩

def independentTriple (left right : ι → ℝ²) (a b c : ι) : Prop :=
  (¬ Collinear ℝ ({left a,left b,left c} : Set ℝ²)) ∧
  (¬ Collinear ℝ ({right a,right b,right c} : Set ℝ²))

def frame (left right : ι → ℝ²) (a b c d : ι) : Prop :=
  independentTriple left right a b c ∧ independentTriple left right a b d ∧
  independentTriple left right a c d ∧ independentTriple left right b c d

/-- Every specified pair in a matching of size at least 25 can be the first
member of a projective frame on both sides. -/
theorem frame_with_first (E : Finset ι) (S : Finset ℝ²) (left right : ι → ℝ²)
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) {a : ι} (ha : a ∈ E) :
    ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, frame left right a b c d := by
  classical
  have noncol {p q r : ℝ²} (hpq : p ≠ q) (hn : r ∉ line[ℝ,p,q]) :
      ¬ Collinear ℝ ({p,q,r} : Set ℝ²) := fun h =>
    hn (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
  have make {i j v} (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
      (h : left v ∉ line[ℝ,left i,left j] ∧ right v ∉ line[ℝ,right i,right j]) :
      independentTriple left right i j v :=
    ⟨noncol (fun e => hne (hl hi hj e)) h.1,noncol (fun e => hne (hr hi hj e)) h.2⟩
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (s := E) (show 1 < E.card by omega) a
  have hab := Ne.symm hba
  obtain ⟨c,hc,off⟩ := avoid_pairs E S left right hs hcap hl hr {(a,b)} (by simp; omega)
  have abc := make ha hb hab (off (a,b) (by simp))
  have hac : a ≠ c := fun e => ne₁₃_of_not_collinear abc.1 (congrArg left e)
  have hbc : b ≠ c := fun e => ne₂₃_of_not_collinear abc.1 (congrArg left e)
  let P : Finset (ι × ι) := {(a,b),(a,c),(b,c)}
  have hP : P.card ≤ 3 := Finset.card_le_three
  obtain ⟨d,hd,off'⟩ := avoid_pairs E S left right hs hcap hl hr P (by omega)
  exact ⟨b,hb,c,hc,d,hd,abc,make ha hb hab (off' (a,b) (by simp [P])),
    make ha hc hac (off' (a,c) (by simp [P])),make hb hc hbc (off' (b,c) (by simp [P]))⟩

abbrev Poly := MvPolynomial (Fin 2) ℝ
private def coord := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)

end Erdos101SecantSamples
end

/- Finite derivative-sign tests for comparing the endpoints of algebraic
secant correspondences. The univariate facts are Thom's lemma and the
order on Thom encodings. They apply to different specialized polynomials
of the same bounded degree. -/

noncomputable section
namespace Erdos101SecantOrder

open Polynomial Set
open scoped Classical

/-- The i-th formal derivative, starting with the polynomial itself. -/
def diff : ℕ → ℝ[X] → ℝ[X]
  | 0, f => f
  | i+1, f => diff i f.derivative

def code (d : ℕ) (f : ℝ[X]) (x : ℝ) (i : Fin (d+1)) : SignType :=
  SignType.sign ((diff i.val f).eval x)

private lemma combine {d : ℕ} {f g : ℝ[X]} {x y : ℝ}
    (h : SignType.sign (f.eval x) = SignType.sign (g.eval y))
    (t : code d f.derivative x = code d g.derivative y) : code (d+1) f x = code (d+1) g y := by
  funext i; refine Fin.cases h (fun j => congrFun t j) i

end Erdos101SecantOrder
end

/- For a fixed Thom encoding, a horizontal threshold on the roots of a
polynomial relation pulls back to finitely many cuts on its input axis.
These cut counts multiply when relations are composed. -/

noncomputable section
namespace Erdos101SecantCuts

open Polynomial Set Erdos101SecantOrder
open scoped Classical

end Erdos101SecantCuts
end

/- A bounded number of one-dimensional cuts per threshold gives a linear
bound for the number of occupied boxes of any ranked Cartesian grid. -/

noncomputable section
namespace Erdos101SecantBlocks

open Erdos101SecantCuts Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

end Erdos101SecantBlocks
end

/- Bivariate polynomial input for the cut estimate. The two degrees are
bounded by the same integer. The resulting bound is uniform in the real
coefficients of the polynomial and in the chosen threshold. -/

noncomputable section
namespace Erdos101SecantPolynomials

open Polynomial Erdos101SecantOrder Erdos101SecantCuts
open scoped Classical

abbrev Bi := Polynomial (Polynomial ℝ)

def evalAt (x y : ℝ) : Bi →+* ℝ := (evalRingHom y).comp (mapRingHom (evalRingHom x))

def scalar (a : ℝ) : Bi := C (C a)
def input : Bi := C X
def output : Bi := X

@[simp] lemma eval_scalar (x y a : ℝ) : evalAt x y (scalar a)=a := by simp [evalAt,scalar]
@[simp] lemma eval_input (x y : ℝ) : evalAt x y input=x := by simp [evalAt,input]
@[simp] lemma eval_output (x y : ℝ) : evalAt x y output=y := by simp [evalAt,output]

/-- Every monomial has both individual exponents at most d. -/
def Box (d : ℕ) (P : Bi) : Prop := P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natDegree ≤ d

lemma Box.mono {P : Bi} {d e : ℕ} (Pbd : Box d P) (de : d ≤ e) : Box e P :=
  ⟨Pbd.1.trans de,fun i => (Pbd.2 i).trans de⟩

lemma box_scalar (a : ℝ) : Box 0 (scalar a) := by
  refine ⟨by simp [scalar],?_⟩
  intro i; rw [scalar,coeff_C]; split <;> simp

lemma Box.sub {P Q : Bi} {d : ℕ} (h : Box d P) (k : Box d Q) : Box d (P-Q) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_sub]; exact (natDegree_sub_le ..).trans (max_le (h.2 i) (k.2 i))

lemma Box.mul {P Q : Bi} {d e : ℕ} (h : Box d P) (k : Box e Q) : Box (d+e) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),?_⟩
  intro i; rw [coeff_mul]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _; exact natDegree_mul_le.trans (Nat.add_le_add (h.2 u.1) (k.2 u.2))

end Erdos101SecantPolynomials
end

/- Explicit equations for the three plane algebraic relations connecting
two companion endpoints through a common pivot on a curve. Their degrees
are bounded before specializing either external center. -/

noncomputable section
namespace Erdos101SecantCoordinates

open Erdos101SecantPolynomials Polynomial
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

def value (F : PlanePoly) (p : Point) := MvPolynomial.eval ![p.1,p.2] F

def subst (F : PlanePoly) (d : ℕ) (A B D : Bi) : Bi :=
  ∑ m ∈ F.support, scalar (F.coeff m)*A^(m 0)*B^(m 1)*D^(d-(m 0+m 1))

private lemma scale {d : ℕ} {P : Bi} (bd : Box d P) (c : ℝ) : Box d (P*scalar c) := by
  simpa using bd.mul (box_scalar c)

def pencil (F : PlanePoly) (d : ℕ) (p : Point) (s a : Bi) :=
  subst F d a (scalar p.2+s*(a-scalar p.1)) (scalar 1)

end Erdos101SecantCoordinates
end

/- Endpoint pairs arising from two external centers and a shared point
on a fixed real plane curve occupy only linearly many rank boxes. -/

noncomputable section
namespace Erdos101PairedSecants

open Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantPolynomials Erdos101SecantCoordinates
open Erdos101SecantBlocks Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

end Erdos101PairedSecants
end

/- One affine coordinate order suffices for every pair of external
centers in a finite plane configuration. The shear preserves degree and
all the actual secants that are counted. -/

noncomputable section
namespace Erdos101SecantShear

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101PairedSecants Erdos101Parabola Erdos101OrderedGrid
open scoped Classical

end Erdos101SecantShear
end

/- The common coordinate order converts a family of actual paired secants
into a fixed sample of any prescribed size at least 25. The frame and witnesses below
are stated in the original Euclidean coordinates. -/

noncomputable section
namespace Erdos101SecantFrame

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear Erdos101PairedSecants
open Erdos101Parabola Erdos101OrderedGrid Erdos101SecantSamples
open scoped Classical

abbrev Pair := ℝ² × ℝ²

end Erdos101SecantFrame
end

/- Selecting distinct curve points on actual four-point lines produces
matchings from each external center. The common pivots on the line of
two centers are removed using the original no-five assumption. -/

noncomputable section
namespace Erdos101SecantPencils

open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantFrame
open scoped Classical

/-- Both secants are genuine four-point lines, with a common pivot in the
original configuration away from the line joining the centers. -/
def Realized (S : Finset ℝ²) (F : PlanePoly) (e v : Pair) : Prop :=
  eval (fun i => v.1 i) F=0 ∧ eval (fun i => v.2 i) F=0 ∧
  ∃ w∈S, eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2] ∧
    line[ℝ,e.1,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ,e.2,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

end Erdos101SecantPencils
end
namespace Erdos101SecantComponents
open EuclideanGeometry MvPolynomial
open scoped Classical Pointwise

lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega

/-- The zero set of a nonzero polynomial of degree d is covered by at most
d irreducible factors. Their degrees and their number are controlled even
when the input has repeated factors. -/
lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    exact ⟨hirr G hm,
      totalDegree_le_of_dvd_of_isDomain ((Multiset.dvd_prod hm).trans hassoc.dvd) hF⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩

lemma affine_polynomial_form {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = C c + C a * X 0 + C b * X 1 := by
  classical
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u,v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1,hu.symm,huv.symm]
  by_cases h2 : w = v
  · simp [h2,hv.symm,huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u,h]
  · apply h2
    ext i
    fin_cases i <;> simp [v,h]

/-- The points on a single linear factor form a collinear set, including
the case of a horizontal or vertical component. -/
lemma linear_zeros_collinear {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => p i) F = 0} := by
  obtain ⟨a,b,c,rfl⟩ := affine_polynomial_form hd
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by rintro rfl; simp at hF
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0,-c/b], !₂[1,0], ?_⟩
    intro p hp
    have h : c + b*p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a,0], !₂[-b/a,1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := by simpa using hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp

lemma linear_component_card {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
    (S.filter (fun p => eval (fun i => p i) F = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hsize)
  exact Collinear.subset (fun p hp => (Finset.mem_filter.mp (hT hp)).2) (linear_zeros_collinear hF hd)

end Erdos101SecantComponents

noncomputable section

namespace Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]

/-- The affine Bézout bound on distinct real points. The first polynomial
is irreducible and does not divide the second. No general-position or
smoothness assumptions on the points are required. -/
theorem card_common_zeros_le (S : Finset ℝ²) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]
end Erdos101CurveIntersections
end

/-
# Chords under a projectivity

If M is the inverse matrix of a projectivity and Y=(x,y,1), then
Y × M Y is a triple of quadratics. For a pencil with center a, the conic
a·(Y × M Y)=0 contains the intersection of a line of the pencil with its
image. A fixed irreducible nonlinear curve can share more than 2 deg F
such intersections for centers on at most one line.
-/

noncomputable section

namespace Erdos101PencilConics

open EuclideanGeometry MvPolynomial
open scoped Classical

abbrev Poly := MvPolynomial (Fin 2) ℝ

def affineForm (a b c : ℝ) : Poly := C a*X 0 + C b*X 1 + C c

lemma affineForm_degree (a b c : ℝ) : (affineForm a b c).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_add ..).trans
    exact max_le ((totalDegree_mul ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp))
  · simp

lemma affineForm_eq_zero {a b c : ℝ} (h : affineForm a b c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h0 := congrArg (eval (![0,0] : Fin 2 → ℝ)) h
  have h1 := congrArg (eval (![1,0] : Fin 2 → ℝ)) h
  have h2 := congrArg (eval (![0,1] : Fin 2 → ℝ)) h
  simp [affineForm] at h0 h1 h2
  exact ⟨by linarith,by linarith,h0⟩

def conic (G : Fin 3 → Poly) (a : ℝ²) : Poly := a 0 • G 0 + a 1 • G 1 + G 2

lemma conic_degree (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2) (a : ℝ²) :
    (conic G a).totalDegree ≤ 2 := by
  apply (totalDegree_add ..).trans
  refine max_le ((totalDegree_add ..).trans (max_le ?_ ?_)) (hG 2)
  · rw [← C_mul']
    exact (totalDegree_mul ..).trans (by simpa using hG 0)
  · rw [← C_mul']
    exact (totalDegree_mul ..).trans (by simpa using hG 1)

private lemma scalar_multiple {F P : Poly} (hF : F ≠ 0) (hdeg : 2 ≤ F.totalDegree)
    (hP : P.totalDegree ≤ 2) (hdiv : F ∣ P) : P ∈ Submodule.span ℝ ({F} : Set Poly) := by
  obtain ⟨Q,rfl⟩ := hdiv
  by_cases h0 : Q=0
  · simp [h0]
  rw [totalDegree_mul_of_isDomain hF h0] at hP
  have he := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree=0 by omega)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨Q.coeff 0,?_⟩
  rw [← C_mul',mul_comm,← he]

theorem pencil_centers_on_line (F : Poly) (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2)
    (hcross : X 0*G 0+X 1*G 1+G 2=0) (hn : ∃ j, G j ≠ 0) :
    ∃ L : Poly, L ≠ 0 ∧ L.totalDegree ≤ 1 ∧ ∀ a : ℝ²,
      (∃ Y : Finset ℝ², 2*F.totalDegree < Y.card ∧
        ∀ p ∈ Y, eval (fun i => p i) F=0 ∧ eval (fun i => p i) (conic G a)=0) →
      eval (fun i => a i) L=0 := by
  classical
  let V := Submodule.span ℝ ({F} : Set Poly)
  have hsome : ∃ j, G j ∉ V := by
    by_contra! hall
    choose c hc using fun j => Submodule.mem_span_singleton.mp (hall j)
    have hh : F*affineForm (c 0) (c 1) (c 2)=0 := by
      simp only [← hc,← C_mul'] at hcross
      unfold affineForm
      linear_combination hcross
    obtain ⟨h0,h1,h2⟩ := affineForm_eq_zero ((mul_eq_zero.mp hh).resolve_left hF.ne_zero)
    obtain ⟨j,hj⟩ := hn
    fin_cases j <;> apply hj <;> rw [← hc] <;> simp [h0,h1,h2]
  obtain ⟨j,hj⟩ := hsome
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hj
  let L := affineForm (f (G 0)) (f (G 1)) (f (G 2))
  refine ⟨L,?_,affineForm_degree ..,?_⟩
  · intro h
    obtain ⟨h0,h1,h2⟩ := affineForm_eq_zero h
    fin_cases j <;> contradiction
  · rintro a ⟨Y,hY,hz⟩
    have hdiv : F ∣ conic G a := by
      by_contra h
      have hb := Erdos101CurveIntersections.card_common_zeros_le Y F (conic G a) hF h
        (fun p hp => (hz p hp).1) (fun p hp => (hz p hp).2)
      have hd := Nat.mul_le_mul_left F.totalDegree (conic_degree G hG a)
      rw [mul_comm 2] at hY
      omega
    have hv := LinearMap.mem_ker.mp (hker (scalar_multiple hF.ne_zero hdeg (conic_degree G hG a) hdiv))
    simpa [L,conic,affineForm,mul_comm] using hv

theorem at_most_four_centers (S A : Finset ℝ²) (hAS : A ⊆ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (F : Poly) (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2)
    (hcross : X 0*G 0+X 1*G 1+G 2=0) (hn : ∃ j, G j ≠ 0)
    (hA : ∀ a ∈ A, ∃ Y : Finset ℝ², 2*F.totalDegree < Y.card ∧
        ∀ p ∈ Y, eval (fun i => p i) F=0 ∧ eval (fun i => p i) (conic G a)=0) :
    A.card ≤ 4 := by
  obtain ⟨L,hL,hd,hl⟩ := pencil_centers_on_line F hF hdeg G hG hcross hn
  have hs : A ⊆ S.filter (fun p => eval (fun i => p i) L=0) := fun p hp =>
    Finset.mem_filter.mpr ⟨hAS hp,hl p (hA p hp)⟩
  exact (Finset.card_le_card hs).trans
    (Erdos101SecantComponents.linear_component_card hL hd hcap)

def crossForms (P Q R : Poly) : Fin 3 → Poly :=
  ![X 1*R-Q,P-X 0*R,X 0*Q-X 1*P]

lemma crossForms_syzygy (P Q R : Poly) :
    X 0*crossForms P Q R 0 + X 1*crossForms P Q R 1 + crossForms P Q R 2=0 := by
  dsimp [crossForms]
  ring

lemma crossForms_degree {P Q R : Poly} (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1)
    (hR : R.totalDegree ≤ 1) (i : Fin 3) : (crossForms P Q R i).totalDegree ≤ 2 := by
  have prod_bound (j : Fin 2) (A : Poly) (h : A.totalDegree ≤ 1) :
      (X j*A).totalDegree ≤ 2 := (totalDegree_mul ..).trans (by rw [totalDegree_X]; omega)
  have sub_bound (A B : Poly) (ha : A.totalDegree ≤ 2) (hb : B.totalDegree ≤ 2) :
      (A-B).totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le ha hb)
  fin_cases i
  · exact sub_bound _ _ (prod_bound 1 R hR) (by omega)
  · exact sub_bound _ _ (by omega) (prod_bound 0 R hR)
  · exact sub_bound _ _ (prod_bound 0 Q hQ) (prod_bound 1 P hP)

end Erdos101PencilConics
end

namespace Erdos101HarmonicAxes
open EuclideanGeometry
open scoped Classical
theorem line_pair_bound (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (S.filter (fun z => z ∈ line[ℝ,p,q])).offDiag.card ≤ 12 := by
  let T := S.filter (fun z => z ∈ line[ℝ,p,q])
  have ht : T.card ≤ 4 := by
    by_contra! hc
    obtain ⟨B,hB,h5⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
    apply hcap (B : Set ℝ²) (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset ..)))
      B.finite_toSet (by simpa using h5)
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨p,q -ᵥ p,?_⟩
    intro z hz
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hB hz)).2
    exact ⟨t,ht.symm⟩
  change T.offDiag.card ≤ 12
  rw [Finset.offDiag_card]
  interval_cases k : T.card <;> decide
end Erdos101HarmonicAxes

/- A fixed projective correspondence admits only boundedly many external
centers realizing a large matched sample on a curve of arbitrary degree.
The proof counts exceptional anchors separately on each irreducible factor. -/

noncomputable section
namespace Erdos101ProjectiveSecantCap

open EuclideanGeometry MvPolynomial Erdos101PencilConics
open Erdos101SecantComponents
open scoped Classical

private lemma line_bound (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  have h := Erdos101HarmonicAxes.line_pair_bound S cap a b
  rw [Finset.offDiag_card] at h
  by_contra! more
  have prod := Nat.mul_le_mul_right (S.filter (fun p => p ∈ line[ℝ,a,b])).card more
  omega

/-- A nonzero pencil of quadratic chord equations with its projective
syzygy leaves at most a bounded number of first centers. All pivots belong
to the same no-five-collinear configuration as the centers and anchors. -/
theorem centers_bound (S A U : Finset ℝ²) (anchors : A ⊆ S) (centers : U ⊆ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (F : Poly) (nonzero : F ≠ 0)
    (d : ℕ) (degree : F.totalDegree ≤ d) (large : 4*d < A.card)
    (G : Fin 3 → Poly) (quadratic : ∀ j, (G j).totalDegree ≤ 2)
    (syzygy : X 0*G 0+X 1*G 1+G 2=0) (nontrivial : ∃ j, G j ≠ 0)
    (hits : ∀ a∈A, ∀ p∈U, ∃ y∈S, p∈line[ℝ,a,y] ∧ eval (fun i => y i) F=0 ∧
      eval (fun i => y i) (conic G a)=0) : U.card ≤ 4*d*(4+2*d) := by
  classical
  obtain ⟨C,cc,factors,cover⟩ := component_cover nonzero
  let Y (H : Poly) (a : ℝ²) := S.filter (fun y => eval (fun i => y i) H=0 ∧ eval (fun i => y i) (conic G a)=0)
  let bad (H : Poly) := A.filter (fun a => 2 ≤ H.totalDegree ∧ 2*H.totalDegree < (Y H a).card)
  have few (H : Poly) (hc : H∈C) : (bad H).card ≤ 4 := by
    by_cases high : 2 ≤ H.totalDegree
    · apply at_most_four_centers S (bad H) ((Finset.filter_subset ..).trans anchors) cap H
        (factors H hc).1 high G quadratic syzygy nontrivial
      intro a ha
      exact ⟨Y H a,(Finset.mem_filter.mp ha).2.2,fun y hy => (Finset.mem_filter.mp hy).2⟩
    · have empty : bad H=∅ := Finset.filter_eq_empty_iff.mpr (fun _ _ h => high h.1)
      simp [empty]
  have count : (C.biUnion bad).card ≤ 4*d := calc
    _ ≤ ∑ H∈C, (bad H).card := Finset.card_biUnion_le
    _ ≤ ∑ _H∈C, 4 := Finset.sum_le_sum few
    _ = 4*C.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 4 (cc.trans degree)
  obtain ⟨a,ha,good⟩ := Finset.not_subset.mp (show ¬ A ⊆ C.biUnion bad from
    fun sub => (not_le_of_gt large) ((Finset.card_le_card sub).trans count))
  have per (H : Poly) (hc : H∈C) : (Y H a).card ≤ 4+2*d := by
    by_cases high : 2 ≤ H.totalDegree
    · have bound : (Y H a).card ≤ 2*H.totalDegree := by
        by_contra! tooMany
        exact good (Finset.mem_biUnion.mpr ⟨H,hc,Finset.mem_filter.mpr ⟨ha,high,tooMany⟩⟩)
      have hd := (factors H hc).2.trans degree
      omega
    · have incl : Y H a ⊆ S.filter (fun y => eval (fun i => y i) H=0) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.1⟩
      have bound := linear_component_card (factors H hc).1.ne_zero (by omega : H.totalDegree ≤ 1) cap
      exact ((Finset.card_le_card incl).trans bound).trans (by omega)
  let V := C.biUnion (fun H => Y H a)
  have vc : V.card ≤ d*(4+2*d) := calc
    _ ≤ ∑ H∈C, (Y H a).card := Finset.card_biUnion_le
    _ ≤ ∑ _H∈C, (4+2*d) := Finset.sum_le_sum per
    _ = C.card*(4+2*d) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (cc.trans degree)
  let pencil (y : ℝ²) := S.filter (fun p => p∈line[ℝ,a,y])
  have inside : U ⊆ V.biUnion pencil := by
    intro p hp
    obtain ⟨y,ys,line,fy,gy⟩ := hits a ha p hp
    obtain ⟨H,hc,hy⟩ := cover y fy
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_biUnion.mpr ⟨H,hc,Finset.mem_filter.mpr ⟨ys,hy,gy⟩⟩,
      Finset.mem_filter.mpr ⟨centers hp,line⟩⟩
  calc
    _ ≤ (V.biUnion pencil).card := Finset.card_le_card inside
    _ ≤ ∑ y∈V, (pencil y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y∈V, 4 := Finset.sum_le_sum (fun y _ => line_bound S cap a y)
    _ = 4*V.card := by simp [Nat.mul_comm]
    _ ≤ 4*(d*(4+2*d)) := Nat.mul_le_mul_left _ vc
    _ = _ := by ring

end Erdos101ProjectiveSecantCap
end

/- Once one projective matrix carries each partner back to its first
center and each target anchor back to its matched source anchor, there
are only boundedly many original first centers. -/

noncomputable section
namespace Erdos101MatchedProjectivity

open EuclideanGeometry MvPolynomial Matrix Erdos101PencilConics Erdos101SecantFrame Erdos101SecantPencils
open scoped Classical Matrix

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def lift (p : ℝ²) : Vec := ![p 0,p 1,1]
def row (M : Mat) (i : Fin 3) := affineForm (M i 0) (M i 1) (M i 2)
def forms (M : Mat) := crossForms (row M 0) (row M 1) (row M 2)

private lemma eval_row (M : Mat) (w : ℝ²) (i : Fin 3) :
    eval (fun j => w j) (row M i) = (M *ᵥ lift w) i := by
  simp [row,affineForm,mulVec,dotProduct,Fin.sum_univ_three,lift]

private def volume (a b c : Vec) :=
  a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)

private lemma value (M : Mat) (a w : ℝ²) :
    eval (fun i => w i) (conic (forms M) a)=volume (lift a) (lift w) (M *ᵥ lift w) := by
  simp [conic,forms,crossForms,volume,lift,eval_row,smul_eq_C_mul]

private lemma nontrivial {M : Mat} {p q : ℝ²} {r : ℝ}
    (pq : p ≠ q) (nz : r ≠ 0) (image : M *ᵥ lift q=r • lift p) : ∃ i, forms M i ≠ 0 := by
  by_contra! all
  have a := congrArg (eval (fun i => q i)) (all 0)
  have b := congrArg (eval (fun i => q i)) (all 1)
  simp [forms,crossForms,eval_row] at a b
  rw [image] at a b
  simp [lift] at a b
  apply pq
  ext i
  fin_cases i
  · change p 0=q 0
    apply mul_left_cancel₀ nz
    linear_combination b
  · change p 1=q 1
    apply mul_left_cancel₀ nz
    linear_combination -a

private lemma line_combination {p a w : ℝ²} (line : w∈line[ℝ,p,a]) :
    ∃ s t : ℝ, lift w=s • lift p+t • lift a := by
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
  refine ⟨1-r,r,?_⟩
  rw [← hr]
  funext i
  fin_cases i <;> simp [lift,AffineMap.lineMap_apply_module]

private lemma on_conic {M : Mat} {p q a b w : ℝ²} {r s : ℝ}
    (center : M *ᵥ lift q = r • lift p) (anchor : M *ᵥ lift b = s • lift a)
    (first : w∈line[ℝ,p,a]) (second : w∈line[ℝ,q,b]) :
    eval (fun i => w i) (conic (forms M) a)=0 := by
  obtain ⟨i,j,first'⟩ := line_combination first
  obtain ⟨k,l,second'⟩ := line_combination second
  have image : M *ᵥ lift w = k • (r • lift p)+l • (s • lift a) := by
    rw [second',Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,center,anchor]
  rw [value,image,first']
  simp [volume]
  ring

/-- A projectively related subfamily of a fixed matching has at most
4d(4+2d) distinct first centers as soon as it uses more than 4d
different source anchors. -/
theorem matched_bound (S U : Finset ℝ²) (sub : U ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (F : Poly) (nz : F ≠ 0) {d : ℕ} (degree : F.totalDegree ≤ d) (W : Finset Pair)
    (inside : W ⊆ S ×ˢ S) (many : 4*d < (W.image Prod.fst).card) (M : Mat)
    (anchors : ∀ v∈W, ∃ s : ℝ, M *ᵥ lift v.2=s • lift v.1)
    (partners : ∀ p∈U, ∃ q : ℝ², p ≠ q ∧ (∃ r : ℝ, r ≠ 0 ∧ M *ᵥ lift q=r • lift p) ∧
      ∀ v∈W, Realized S F (p,q) v) : U.card ≤ 4*d*(4+2*d) := by
  classical
  by_cases populated : U.Nonempty
  · obtain ⟨p₀,h₀⟩ := populated
    obtain ⟨q₀,ne,⟨r,hr,hm⟩,_⟩ := partners p₀ h₀
    have contained : W.image Prod.fst ⊆ S := by
      intro a ha; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_product.mp (inside hv)).1
    apply Erdos101ProjectiveSecantCap.centers_bound S (W.image Prod.fst) U contained sub cap F nz d degree many (forms M)
        (crossForms_degree (affineForm_degree ..) (affineForm_degree ..) (affineForm_degree ..))
        (crossForms_syzygy ..) (nontrivial ne hr hm)
    · intro a ha p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,_,⟨t,_,pq⟩,hits⟩ := partners p hp
      obtain ⟨_,_,w,ws,wf,wa,_,_,pa,qb,_,_⟩ := hits v hv
      obtain ⟨s,vs⟩ := anchors v hv
      have line : line[ℝ,v.1,w] = line[ℝ,p,v.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) pa wa.symm
      exact ⟨w,ws,line ▸ left_mem_affineSpan_pair ..,wf,on_conic pq vs pa qb⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp populated]

end Erdos101MatchedProjectivity
end

/- Detecting a generic center in a sequence of finite plane configurations.
If the centers in the n-th configuration escape every nonzero polynomial
of degree at most n, one ultrafilter simultaneously avoids every varying
polynomial test of bounded degree. -/

noncomputable section
namespace Erdos101GenericCenters

open Filter MvPolynomial
open scoped Classical Filter

abbrev Poly := MvPolynomial (Fin 2) ℝ

private structure Test where
  start : ℕ
  degree : ℕ
  poly : ℕ → Poly
  nonzero : ∀ n, poly n ≠ 0
  bounded : ∀ n, (poly n).totalDegree ≤ degree

private def Test.unit (k : ℕ) : Test := ⟨k,0,fun _ => 1,fun _ => one_ne_zero,fun _ => by simp⟩

private def Test.combine (a b : Test) : Test :=
  ⟨max a.start b.start,a.degree+b.degree,fun n => a.poly n*b.poly n,
    fun n => mul_ne_zero (a.nonzero n) (b.nonzero n),
    fun n => (totalDegree_mul ..).trans (Nat.add_le_add (a.bounded n) (b.bounded n))⟩

/-- Failing containment in any curve of uniformly bounded degree gives an
ultrafilter that avoids all polynomial tests, even when their coefficients
vary between configurations. -/
theorem avoiding_filter {β : Type*} (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (escape : ∀ j : ℕ, ∀ F : Poly, F ≠ 0 → F.totalDegree ≤ j →
      ∃ z : β, index z=j ∧ eval (point z) F ≠ 0) :
    ∃ u : Ultrafilter β, Tendsto index (u : Filter β) atTop ∧
      ∀ (f : ℕ → Poly) (D : ℕ), (∀ j, f j ≠ 0) → (∀ j, (f j).totalDegree ≤ D) →
      ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0 := by
  let cell (a : Test) : Set β := {z | a.start ≤ index z ∧ eval (point z) (a.poly (index z)) ≠ 0}
  let B : FilterBasis β := {
    sets := Set.range cell
    nonempty := ⟨cell (.unit 0),Set.mem_range_self _⟩
    inter_sets := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      refine ⟨cell (a.combine b),Set.mem_range_self _,?_⟩
      intro z hz
      obtain ⟨large,nz⟩ := hz
      have nz' : eval (point z) (a.poly (index z))*eval (point z) (b.poly (index z)) ≠ 0 := by
        simpa [Test.combine] using nz
      exact ⟨⟨(le_max_left ..).trans large,left_ne_zero_of_mul nz'⟩,
        ⟨(le_max_right ..).trans large,right_ne_zero_of_mul nz'⟩⟩ }
  have : NeBot B.filter := B.hasBasis.neBot_iff.mpr (by
    rintro _ ⟨a,rfl⟩
    let j := max a.start a.degree
    obtain ⟨z,idx,nonzero⟩ := escape j (a.poly j) (a.nonzero j) ((a.bounded j).trans (le_max_right ..))
    exact ⟨z,idx.symm ▸ le_max_left a.start a.degree,by simpa [idx] using nonzero⟩)
  let u := Ultrafilter.of B.filter
  have member (a : Test) : ∀ᶠ z in u, z ∈ cell a := Ultrafilter.of_le B.filter (B.mem_filter_of_mem (Set.mem_range_self a))
  refine ⟨u,tendsto_atTop.mpr (fun j => (member (.unit j)).mono (fun _ h => h.1)),?_⟩
  intro f D nz bd
  exact (member ⟨0,D,f,nz,bd⟩).mono (fun _ h => h.2)

abbrev Limit {β : Type*} (u : Ultrafilter β) := Germ (u : Filter β) ℝ
abbrev Base {β : Type*} (u : Ultrafilter β) (index : β → ℕ) := Limit (u.map index)

/-- Coefficients may vary with the configuration but are fixed across the
points of each individual configuration. -/
def pull {β : Type*} (u : Ultrafilter β) (index : β → ℕ) : Base u index →+* Limit u where
  toFun f := f.compTendsto index (by rw [Ultrafilter.coe_map]; exact tendsto_map)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)

def position {β : Type*} (u : Ultrafilter β) (point : β → Fin 2 → ℝ) (i : Fin 2) : Limit u :=
  Germ.ofFun (fun z => point z i)

lemma eval_lift {β : Type*} (u : Ultrafilter β) (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (P : MvPolynomial (Fin 2) (ℕ → ℝ)) :
    eval₂Hom (pull u index) (position u point) (map (Germ.coeRingHom (u.map index : Filter ℕ)) P) =
      (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z) (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) P)) := by
  let L := (eval₂Hom (pull u index) (position u point)).comp (map (Germ.coeRingHom (u.map index : Filter ℕ)))
  let R := (Germ.coeRingHom (u : Filter β)).comp (RingHom.pi (fun z => (eval (point z)).comp
    (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)))))
  have eq : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval₂Hom (pull u index) (position u point)
        (map (Germ.coeRingHom (u.map index : Filter ℕ)) (C c)) =
        (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z)
          (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) (C c)))
      simp only [MvPolynomial.map_C,eval₂Hom_C,eval_C]
      rfl
    · intro i
      change eval₂Hom (pull u index) (position u point)
        (map (Germ.coeRingHom (u.map index : Filter ℕ)) (X i)) =
        (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z)
          (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) (X i)))
      simp only [MvPolynomial.map_X,eval₂Hom_X',eval_X]
      rfl
  exact DFunLike.congr_fun eq P

/-- A single limiting center has two algebraically independent coordinates
over the field of all configuration-dependent coefficients. This gives the
generic point needed for a uniform bounded-degree curve assertion. -/
theorem independent_center {β : Type*} (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (escape : ∀ j : ℕ, ∀ F : Poly, F ≠ 0 → F.totalDegree ≤ j →
      ∃ z : β, index z=j ∧ eval (point z) F ≠ 0) :
    ∃ u : Ultrafilter β, Tendsto index (u : Filter β) atTop ∧
      (∀ (f : ℕ → Poly) (D : ℕ), (∀ j, f j ≠ 0) → (∀ j, (f j).totalDegree ≤ D) →
        ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0) ∧
      let _ : Algebra (Base u index) (Limit u) := (pull u index).toAlgebra
      AlgebraicIndependent (Base u index) (position u point) := by
  classical
  obtain ⟨u,large,avoid⟩ := avoiding_filter index point escape
  refine ⟨u,large,avoid,?_⟩
  let _ : Algebra (Base u index) (Limit u) := (pull u index).toAlgebra
  apply algebraicIndependent_iff.mpr
  intro Q vanishes
  by_contra nz
  let v := u.map index
  let π := Germ.coeRingHom (v : Filter ℕ) (R := ℝ)
  have surj : Function.Surjective π := Quot.mk_surjective
  obtain ⟨P,rep⟩ := MvPolynomial.map_surjective π surj Q
  obtain ⟨m,coeffNz⟩ := exists_coeff_ne_zero nz
  rw [← rep,coeff_map] at coeffNz
  let f (j : ℕ) := map (Pi.evalRingHom (fun _ : ℕ => ℝ) j) P
  have projected : ∀ᶠ j in v, f j ≠ 0 := by
    have someCoeff : ∀ᶠ j in v, (P.coeff m) j ≠ 0 := Ultrafilter.eventually_not.mpr
      (fun hh => coeffNz (Germ.coe_eq.mpr hh))
    filter_upwards [someCoeff] with j hj
    intro zero
    apply hj
    simpa [f,coeff_map] using congrArg (coeff m) zero
  have nzAt : ∀ᶠ z in u, f (index z) ≠ 0 := projected
  let g (j : ℕ) := if f j = 0 then 1 else f j
  have gn (j : ℕ) : g j ≠ 0 := by simp [g]; split_ifs <;> simp_all
  have gd (j : ℕ) : (g j).totalDegree ≤ P.totalDegree := by
    dsimp only [g]
    split_ifs
    · simp
    · exact Finset.sup_mono (support_map_subset _ P)
  have misses : ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0 := by
    filter_upwards [avoid g P.totalDegree gn gd,nzAt] with z hz hz'
    simpa [g,hz'] using hz
  have must : ∀ᶠ z in u, eval (point z) (f (index z))=0 := by
    apply Germ.coe_eq.mp
    have eq := eval_lift u index point P
    rw [← rep] at vanishes
    exact eq.symm.trans vanishes
  exact (Ultrafilter.eventually_not.mp misses) must

/-- Polynomials with varying real coefficients but one degree bound are
specializations of a single polynomial over the ring of coefficient sequences. -/
theorem lift_bounded (f : ℕ → Poly) (d : ℕ) (degree : ∀ j, (f j).totalDegree ≤ d) :
    ∃ P : MvPolynomial (Fin 2) (ℕ → ℝ), ∀ j,
      map (Pi.evalRingHom (fun _ : ℕ => ℝ) j) P=f j := by
  classical
  let exponent (v : ℕ × ℕ) := Finsupp.single (0 : Fin 2) v.1 + Finsupp.single 1 v.2
  let B := (Finset.range (d+1) ×ˢ Finset.range (d+1)).image exponent
  have sub (j : ℕ) : (f j).support ⊆ B := by
    intro m hm
    have bound := (le_totalDegree hm).trans (degree j)
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at bound
    apply Finset.mem_image.mpr
    refine ⟨(m 0,m 1),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    ext i; fin_cases i <;> simp [exponent]
  let P := ∑ m∈B, monomial m (fun j => (f j).coeff m)
  refine ⟨P,fun j => ?_⟩
  change map _ (∑ m∈B, monomial m (fun j => (f j).coeff m))=f j
  rw [map_sum]
  simp only [map_monomial,Pi.evalRingHom_apply]
  conv_rhs => rw [(f j).as_sum]
  symm
  exact Finset.sum_subset (sub j) (fun m _ hm => by
    rw [notMem_support_iff.mp hm]; simp)

/-- Every evaluation of a bounded-degree family commutes with passage
to the limiting fields, including at the varying center or a pivot. -/
theorem transfer_curve {β : Type*} (u : Ultrafilter β) (index : β → ℕ)
    (f : ℕ → Poly) (d : ℕ) (degree : ∀ j, (f j).totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin 2) (Base u index), ∀ point : β → Fin 2 → ℝ,
      eval₂Hom (pull u index) (position u point) Q =
        Germ.coeRingHom (u : Filter β) (fun z => eval (point z) (f (index z))) := by
  obtain ⟨P,rep⟩ := lift_bounded f d degree
  refine ⟨map (Germ.coeRingHom (u.map index : Filter ℕ)) P,fun point => ?_⟩
  simpa only [rep] using eval_lift u index point P

end Erdos101GenericCenters
end

/-
# Four projective pencils in characteristic zero

In a projective frame the four pencils have parameters x, y, y/x and
(y−1)/(x−1). On a two-dimensional algebraic correspondence, a target
parameter algebraic over the corresponding source parameter is constant
along that pencil. The four resulting identities determine both target
coordinates. This is the function-field calculation for the finite
anchor argument in the external-secant case of Erdős 101.
-/

noncomputable section

namespace Erdos101FourPencils

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def constants (D : Derivation k K K) : IntermediateField k K where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' ha hb := by change D (_+_) = 0; rw [map_add,ha,hb,add_zero]
  mul_mem' ha hb := by change D (_*_) = 0; rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' a ha := by change D a⁻¹ = 0; rw [D.leibniz_inv,ha,smul_zero]
  algebraMap_mem' := D.map_algebraMap

/-- A derivation that kills a parameter also kills every element algebraic
over the one-generated field. Separability is used at the minimal polynomial. -/
theorem algebraic_constant [CharZero K] (D : Derivation k K K) {a b : K}
    (ha : D a = 0) (hb : IsAlgebraic k⟮a⟯ b) : D b = 0 := by
  let E := k⟮a⟯
  have hE : E ≤ constants D := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ha)
  let d : Derivation E K K := {
    toLinearMap := {
      toFun := D
      map_add' := D.map_add
      map_smul' := fun z x => by
        change D ((z : K)*x) = (z : K)*D x
        have hz : D (z : K) = 0 := hE z.property
        simp [hz] }
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have hn := (minpoly.irreducible hb.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval E b)
  have h := d.map_aeval (minpoly E b) b
  rw [minpoly.aeval,map_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

private lemma radial_identity [CharZero K] (Dx Dy : Derivation k K K) {x y u v : K}
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (hu : Dy u=0) (hv : Dx v=0) (hu0 : u ≠ 0)
    (hs : IsAlgebraic k⟮y/x⟯ (v/u)) : x*Dx u*v = y*Dy v*u := by
  let D := x • Dx + y • Dy
  have ex : D x = x := by simp [D,hx,hyx]
  have ey : D y = y := by simp [D,hy,hxy]
  have eu : D u = x*Dx u := by simp [D,hu]
  have ev : D v = y*Dy v := by simp [D,hv]
  have h0 : D (y/x) = 0 := by rw [D.leibniz_div,ex,ey]; simp [mul_comm]
  have ht := algebraic_constant D h0 hs
  rw [D.leibniz_div,eu,ev] at ht
  have hz := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (inv_ne_zero hu0))
  linear_combination -hz

private def ratio (a b : K) := ((b-1)*a)/(b*(a-1))

private lemma derivative_of_ratio (D : Derivation k K K) (x u c : K)
    (hx : D x=1) (hc : D c=0) (he : c*(u*(x-1))=(u-1)*x) :
    x^2*D u=c*u^2 := by
  have hd := congrArg D he
  simp only [D.leibniz,map_sub,D.map_one_eq_zero,hx,hc,smul_eq_mul] at hd
  linear_combination (x*D u+u)*he-x*u*hd

/-- After choosing separate frames on source and target, four algebraic
pencil correspondences force the same coordinates. The first pencil must
also vary in the target, expressed by algebraicity in the reverse direction. -/
theorem normalized_four_pencils [CharZero K] (Dx Dy : Derivation k K K) (x y u v : K)
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (hu : IsAlgebraic k⟮x⟯ u) (hxu : IsAlgebraic k⟮u⟯ x)
    (hv : IsAlgebraic k⟮y⟯ v) (hyv : IsAlgebraic k⟮v⟯ y)
    (h₀ : IsAlgebraic k⟮y/x⟯ (v/u))
    (h₁ : IsAlgebraic k⟮(y-1)/(x-1)⟯ ((v-1)/(u-1))) : u=x ∧ v=y := by
  have huY := algebraic_constant Dy hyx hu
  have hvX := algebraic_constant Dx hxy hv
  have hdu : Dx u ≠ 0 := fun h => one_ne_zero (hx.symm.trans (algebraic_constant Dx h hxu))
  have hdv : Dy v ≠ 0 := fun h => one_ne_zero (hy.symm.trans (algebraic_constant Dy h hyv))
  have x0 : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (h ▸ Dx.map_zero))
  have y0 : y ≠ 0 := fun h => one_ne_zero (hy.symm.trans (h ▸ Dy.map_zero))
  have x1 : x-1 ≠ 0 := fun h => one_ne_zero (hx.symm.trans ((sub_eq_zero.mp h) ▸ Dx.map_one_eq_zero))
  have y1 : y-1 ≠ 0 := fun h => one_ne_zero (hy.symm.trans ((sub_eq_zero.mp h) ▸ Dy.map_one_eq_zero))
  have u0 : u ≠ 0 := fun h => hdu (h ▸ Dx.map_zero)
  have v0 : v ≠ 0 := fun h => hdv (h ▸ Dy.map_zero)
  have u1 : u-1 ≠ 0 := fun h => hdu ((sub_eq_zero.mp h) ▸ Dx.map_one_eq_zero)
  have xy : x-y ≠ 0 := fun h => one_ne_zero (hx.symm.trans ((sub_eq_zero.mp h) ▸ hxy))
  have hA := radial_identity Dx Dy hx hy hxy hyx huY hvX u0 h₀
  have hB : (x-1)*Dx u*(v-1)=(y-1)*Dy v*(u-1) := by
    simpa using radial_identity Dx Dy (x := x-1) (y := y-1) (u := u-1) (v := v-1)
      (by simp [hx]) (by simp [hy]) (by simp [hxy]) (by simp [hyx])
      (by simp [huY]) (by simp [hvX]) u1 h₁
  let c := ratio x u
  have hc : c=ratio y v := by
    apply (div_eq_div_iff (mul_ne_zero u0 x1) (mul_ne_zero v0 y1)).mpr
    apply mul_left_cancel₀ hdu
    linear_combination (y-1)*(u-1)*hA - (y*u)*hB
  have cx : c*(u*(x-1))=(u-1)*x := div_mul_cancel₀ _ (mul_ne_zero u0 x1)
  have cy : c*(v*(y-1))=(v-1)*y := by rw [hc]; exact div_mul_cancel₀ _ (mul_ne_zero v0 y1)
  have cn : c ≠ 0 := div_ne_zero (mul_ne_zero u1 x0) (mul_ne_zero u0 x1)
  have dcx : Dx c=0 := by rw [hc]; simp [ratio,Derivation.leibniz_div,hxy,hvX]
  have dcy : Dy c=0 := by simp [c,ratio,Derivation.leibniz_div,hyx,huY]
  have ux := derivative_of_ratio Dx x u c hx dcx cx
  have vy := derivative_of_ratio Dy y v c hy dcy cy
  have huv : u*y=v*x := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero cn u0) v0)
    linear_combination x*y*hA - y*v*ux + x*u*vy
  let r := u/x
  have rx : r*x=u := div_mul_cancel₀ _ x0
  have ry : r*y=v := by dsimp [r]; field_simp; linear_combination huv
  rw [← rx] at cx
  rw [← ry] at cy
  have cxx : c*r*(x-1)=r*x-1 := by
    apply mul_right_cancel₀ x0
    linear_combination cx
  have cyy : c*r*(y-1)=r*y-1 := by
    apply mul_right_cancel₀ y0
    linear_combination cy
  have rr : (r-1)*(x-y) = 0 := by linear_combination (y-1)*cxx-(x-1)*cyy
  have r1 := sub_eq_zero.mp ((mul_eq_zero.mp rr).resolve_right xy)
  exact ⟨by simpa [r1] using rx.symm,by simpa [r1] using ry.symm⟩

private lemma curve_rank_le_one (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 2 → K)
    (hw : MvPolynomial.aeval w F=0) : (AlgebraicIndependent.matroid k K).eRk (Set.range w) ≤ 1 := by
  classical
  have hpair : Set.range w = ({w 0,w 1} : Set K) := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | ha)
      · exact Set.mem_range_self 0
      · rw [Set.mem_singleton_iff.mp ha]
        exact Set.mem_range_self 1
  by_cases he : w 0 = w 1
  · simp [hpair,he]
  have inj : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hdep : (AlgebraicIndependent.matroid k K).Dep (Set.range w) := by
    apply (Matroid.not_indep_iff (by simp)).mp
    intro hind
    have hr : AlgebraicIndependent k ((↑) : Set.range w → K) := AlgebraicIndependent.matroid_indep_iff.mp hind
    exact hF (((algebraicIndependent_subtype_range inj).mp hr).eq_zero_of_aeval_eq_zero F hw)
  have ht := Matroid.eRk_lt_encard_of_dep_of_finite (Set.finite_range w) hdep
  rw [hpair,Set.encard_pair he] at ht
  exact ENat.lt_two_iff.mp (by simpa only [hpair] using ht)

private lemma mem_matroid_closure {U : Set K} {a : K} :
    a ∈ (AlgebraicIndependent.matroid k K).closure U ↔ IsAlgebraic (adjoin k U) a := by
  rw [AlgebraicIndependent.matroid_closure_eq,IntermediateField.isAlgebraic_adjoin_iff]
  rfl

/-- Two rational parameters of a point on a plane curve are dependent. Either
parameter, if transcendental, is enough to make the other one algebraic. -/
theorem curve_parameter (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 2 → K)
    (hw : MvPolynomial.aeval w F=0) (s t : K) (hs : s ∈ adjoin k (Set.range w))
    (ht : t ∈ adjoin k (Set.range w)) (htr : Transcendental k s) : IsAlgebraic k⟮s⟯ t := by
  let M := AlgebraicIndependent.matroid k K
  let C := M.closure (Set.range w)
  have incl (a : K) (ha : a ∈ adjoin k (Set.range w)) : a ∈ C := by
    exact mem_matroid_closure.mpr (isAlgebraic_algebraMap (⟨a,ha⟩ : adjoin k (Set.range w)))
  have hi : M.Indep {s} := by
    apply AlgebraicIndependent.matroid_indep_iff.mpr
    exact (algebraicIndependent_singleton_iff (⟨s,Set.mem_singleton s⟩ : ({s} : Set K))).mpr htr
  have hR : M.eRk C ≤ M.eRk {s} := by
    rw [hi.eRk_eq_encard,Set.encard_singleton,M.eRk_closure_eq]
    exact curve_rank_le_one F hF w hw
  have hb := hi.isBasis_of_eRk_ge (Set.finite_singleton s) (Set.singleton_subset_iff.mpr (incl s hs)) hR
    (by simp [M])
  exact mem_matroid_closure.mp (hb.subset_closure (incl t ht))

def pencilParameters (a b : K) : Fin 4 → K := ![a,b,b/a,(b-1)/(a-1)]

/-- The input relations for four-pencil rigidity follow from a curve equation
at the four pivots and rational dependence of the two pencil coordinates on
each pivot. The pivots may differ from one pencil to the next. -/
theorem four_curve_pencils [CharZero K] (Dx Dy : Derivation k K K) (x y u v : K)
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 4 → Fin 2 → K)
    (hw : ∀ i, MvPolynomial.aeval (w i) F=0)
    (hmem : ∀ i, pencilParameters x y i ∈ adjoin k (Set.range (w i)) ∧
      pencilParameters u v i ∈ adjoin k (Set.range (w i)))
    (hs : ∀ i, Transcendental k (pencilParameters x y i))
    (hu : Transcendental k u) (hv : Transcendental k v) : u=x ∧ v=y := by
  have forward (i : Fin 4) := curve_parameter F hF (w i) (hw i) _ _ (hmem i).1 (hmem i).2 (hs i)
  apply normalized_four_pencils Dx Dy x y u v hx hy hxy hyx (forward 0) ?_ (forward 1) ?_ (forward 2) (forward 3)
  · exact curve_parameter F hF (w 0) (hw 0) u x (hmem 0).2 (hmem 0).1 hu
  · exact curve_parameter F hF (w 1) (hw 1) v y (hmem 1).2 (hmem 1).1 hv

end Erdos101FourPencils
end

/- Coordinate derivations at a generic external center. A transcendence
basis supplies the formal partial derivatives, including in an arbitrary
characteristic-zero extension field. -/

noncomputable section
namespace Erdos101GenericPencils

open KaehlerDifferential MvPolynomial
open scoped Classical TensorProduct IntermediateField.algebraAdjoinAdjoin

private theorem extend_etale (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (d : Derivation R S S) : ∃ E : Derivation R T T, ∀ s : S, E (algebraMap S T s)=algebraMap S T (d s) := by
  let f := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let g := (f.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨g.compDer (D R T),?_⟩
  intro s
  change f.liftBaseChange T (e.symm (D R T (algebraMap S T s)))=_
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  exact congrArg (algebraMap S T) (d.liftKaehlerDifferential_comp_D s)

private def transport {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (e : A ≃ₐ[R] S) (d : Derivation R A A) : Derivation R S S where
  toLinearMap := e.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [d.leibniz,smul_eq_mul]

/-- Prescribe the values of a derivation on an entire transcendence basis. -/
theorem basis_derivation {k K ι : Type*} [Field k] [Field K] [Algebra k K] [CharZero K] {v : ι → K}
    (basis : IsTranscendenceBasis k v) (increments : ι → k) :
    ∃ d : Derivation k K K, ∀ i, d (v i)=algebraMap k K (increments i) := by
  let S := Algebra.adjoin k (Set.range v)
  let L := IntermediateField.adjoin k (Set.range v)
  have : Algebra.IsAlgebraic L K := basis.isAlgebraic_field
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.comp S L K
  let e := basis.1.aevalEquiv
  let δ := MvPolynomial.mkDerivation k (fun i => (C (increments i) : MvPolynomial ι k))
  obtain ⟨d,h⟩ := extend_etale k S K (transport e δ)
  refine ⟨d,?_⟩
  intro i
  have coordinate : algebraMap S K (e (X i))=v i := by
    rw [basis.1.algebraMap_aevalEquiv,aeval_X]
  rw [← coordinate,h]
  change algebraMap S K (e (δ (e.symm (e (X i)))))=_
  rw [e.symm_apply_apply,MvPolynomial.mkDerivation_X,basis.1.algebraMap_aevalEquiv,aeval_C]

/-- A generic pair has two independent coordinate derivatives. -/
theorem coordinate_partials {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]
    (x : Fin 2 → K) (independent : AlgebraicIndependent k x) :
    ∃ dx dy : Derivation k K K, dx (x 0)=1 ∧ dy (x 1)=1 ∧ dx (x 1)=0 ∧ dy (x 0)=0 := by
  classical
  obtain ⟨b,extend,basis⟩ := exists_isTranscendenceBasis_superset independent.to_subtype_range
  let p (i : Fin 2) : b := ⟨x i,extend (Set.mem_range_self _)⟩
  have diff : x 0 ≠ x 1 := independent.injective.ne (by decide)
  obtain ⟨dx,hx⟩ := basis_derivation basis (fun a => if a.1=x 0 then 1 else 0)
  obtain ⟨dy,hy⟩ := basis_derivation basis (fun a => if a.1=x 1 then 1 else 0)
  exact ⟨dx,dy,by simpa [p] using hx (p 0),by simpa [p] using hy (p 1),
    by simpa [p,diff.symm] using hx (p 1),by simpa [p,diff] using hy (p 0)⟩

end Erdos101GenericPencils
end

/- Projective changes of coordinates preserve a generic plane point over
a coefficient field. A nonzero homogeneous linear form cannot vanish on
the affine lift of that point. -/

noncomputable section
namespace Erdos101ProjectiveChart

open IntermediateField Matrix MvPolynomial
open scoped Classical Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

abbrev Vec (k : Type*) := Fin 3 → k
abbrev Mat (k : Type*) := Matrix (Fin 3) (Fin 3) k

def lift (x : Fin 2 → K) : Vec K := ![x 0,x 1,1]
def normalize (v : Vec K) : Fin 2 → K := ![v 0/v 2,v 1/v 2]
def image (M : Mat k) (v : Vec K) : Vec K := (M.map (algebraMap k K)) *ᵥ v

lemma lift_normalize {v : Vec K} (nonzero : v 2 ≠ 0) : lift (normalize v)=(v 2)⁻¹ • v := by
  funext i; fin_cases i <;> simp [lift,normalize,div_eq_inv_mul,nonzero]

omit [Field K] in
private lemma range_two (x : Fin 2 → K) : Set.range x={x 0,x 1} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|h)
    · exact Set.mem_range_self _
    · exact (Set.mem_singleton_iff.mp h) ▸ Set.mem_range_self 1

/-- Two coordinates that generate a field containing a generic pair must
themselves be algebraically independent. -/
theorem independent_of_generates {x y : Fin 2 → K} (hx : AlgebraicIndependent k x)
    (contains : ∀ i, x i ∈ adjoin k (Set.range y)) : AlgebraicIndependent k y := by
  let M := AlgebraicIndependent.matroid k K
  have subset : Set.range x ⊆ M.closure (Set.range y) := by
    rintro _ ⟨i,rfl⟩
    have equiv : x i ∈ M.closure (Set.range y) ↔ IsAlgebraic (adjoin k (Set.range y)) (x i) := by
      rw [AlgebraicIndependent.matroid_closure_eq,IntermediateField.isAlgebraic_adjoin_iff]
      rfl
    exact equiv.mpr (isAlgebraic_algebraMap (⟨x i,contains i⟩ : adjoin k (Set.range y)))
  have xi : M.Indep (Set.range x) := AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have xne : x 0 ≠ x 1 := hx.injective.ne (by decide)
  have lower : 2 ≤ M.eRk (Set.range y) := by
    have b := M.eRk_mono subset
    rwa [xi.eRk_eq_encard,range_two x,Set.encard_pair xne,M.eRk_closure_eq] at b
  have yne : y 0 ≠ y 1 := by
    intro eq
    have small := M.eRk_le_encard (Set.range y)
    rw [range_two y,eq,Set.pair_eq_singleton,Set.encard_singleton] at small
    rw [range_two y,eq,Set.pair_eq_singleton] at lower
    exact (by decide : ¬(2:ℕ∞) ≤ 1) (lower.trans small)
  have yi : Function.Injective y := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have indep : M.Indep (Set.range y) := (M.indep_iff_eRk_eq_encard_of_finite (Set.finite_range y)).mpr
    (le_antisymm (M.eRk_le_encard _) (by simpa only [range_two y,Set.encard_pair yne] using lower))
  exact (algebraicIndependent_subtype_range yi).mp (AlgebraicIndependent.matroid_indep_iff.mp indep)

private def form (c : Vec k) : MvPolynomial (Fin 2) k := C (c 0)*X 0+C (c 1)*X 1+C (c 2)

private lemma form_ne {c : Vec k} (nz : c ≠ 0) : form c ≠ 0 := by
  intro zero; apply nz
  have h0 := congrArg (eval (![0,0] : Fin 2 → k)) zero
  have h1 := congrArg (eval (![1,0] : Fin 2 → k)) zero
  have h2 := congrArg (eval (![0,1] : Fin 2 → k)) zero
  simp [form] at h0 h1 h2
  funext i; fin_cases i
  · change c 0=0; simpa [h0] using h1
  · change c 1=0; simpa [h0] using h2
  · exact h0

lemma nonzero_row {x : Fin 2 → K} (hx : AlgebraicIndependent k x) {M : Mat k} {i : Fin 3}
    (row : M i ≠ 0) : image M (lift x) i ≠ 0 := by
  refine fun h => form_ne row (hx.eq_zero_of_aeval_eq_zero _ ?_)
  simpa [form,image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift] using h

lemma apply_inverse (M N : Mat k) (inverse : N*M=1) (v : Vec K) : image N (image M v)=v := by
  dsimp [image]
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul, inverse,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]

private lemma ratio_mem (M : Mat k) (y : Fin 2 → K) (i : Fin 3) :
    image M (lift y) i ∈ adjoin k (Set.range y) := by
  let L := adjoin k (Set.range y)
  have c (j : Fin 3) : algebraMap k K (M i j) ∈ L := L.algebraMap_mem _
  have b (j : Fin 2) : y j ∈ L := subset_adjoin _ _ (Set.mem_range_self _)
  simpa [image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift] using
    L.add_mem (L.add_mem (L.mul_mem (c 0) (b 0)) (L.mul_mem (c 1) (b 1))) (c 2)

/-- Normalize an invertible change of projective coordinates at a point
outside its pole line. The resulting coordinates have full transcendence degree. -/
theorem independent_chart (M N : Mat k) (inverse : N*M=1) {x : Fin 2 → K} (hx : AlgebraicIndependent k x)
    (den : image M (lift x) 2 ≠ 0) : AlgebraicIndependent k (normalize (image M (lift x))) := by
  let w := image M (lift x)
  let y := normalize w
  let L := adjoin k (Set.range y)
  have back : image N (lift y) = (w 2)⁻¹ • lift x := by
    rw [show lift y=(w 2)⁻¹ • w from lift_normalize den]
    change (N.map (algebraMap k K)) *ᵥ ((w 2)⁻¹ • w)=_
    rw [Matrix.mulVec_smul]
    exact congrArg (fun z => (w 2)⁻¹ • z) (apply_inverse M N inverse _)
  apply independent_of_generates hx
  have m (i : Fin 3) : (w 2)⁻¹ * lift x i ∈ L := by
    have v := ratio_mem N y i
    rw [back] at v; exact v
  have scale : (w 2)⁻¹ ∈ L := by simpa [lift] using m 2
  have coord (i : Fin 3) : lift x i ∈ L := by
    have cancel : (w 2)⁻¹ * lift x i / (w 2)⁻¹=lift x i := by field_simp [show w 2 ≠ 0 from den]
    exact cancel ▸ L.div_mem (m i) scale
  intro i; fin_cases i
  · exact coord 0
  · exact coord 1

end Erdos101ProjectiveChart
end

/- If a point of a plane curve is on a line defined over the algebraic
closure of the coefficient field, its coordinates are algebraic unless the
whole line belongs to the curve. A second, external point rules this out. -/

noncomputable section
namespace Erdos101AlgebraicLine

open MvPolynomial
open scoped Classical Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma evaluate_param (F : MvPolynomial (Fin 2) k) (g : Fin 2 → k[X]) (s : K) :
    Polynomial.aeval s (eval₂Hom Polynomial.C g F)=aeval (fun i => Polynomial.aeval s (g i)) F := by
  let A := (Polynomial.aeval (R := k) s).toRingHom.comp (eval₂Hom Polynomial.C g)
  let B := (aeval (fun i => Polynomial.aeval s (g i)) : MvPolynomial (Fin 2) k →ₐ[k] K).toRingHom
  have eq : A=B := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Polynomial.aeval s (eval₂Hom Polynomial.C g (C c))=aeval (fun i => Polynomial.aeval s (g i)) (C c)
      simp only [eval₂Hom_C,Polynomial.aeval_C,aeval_C]
    · intro i
      change Polynomial.aeval s (eval₂Hom Polynomial.C g (X i))=aeval (fun i => Polynomial.aeval s (g i)) (X i)
      simp only [eval₂Hom_X',aeval_X]
  exact DFunLike.congr_fun eq F

private lemma coords_of_param (F : MvPolynomial (Fin 2) k) (g : Fin 2 → k[X])
    (s t : K) (q w : Fin 2 → K)
    (qs : ∀ i, Polynomial.aeval s (g i)=q i) (wt : ∀ i, Polynomial.aeval t (g i)=w i)
    (fq : aeval q F ≠ 0) (fw : aeval w F = 0) : ∀ i, IsAlgebraic k (w i) := by
  let P := eval₂Hom Polynomial.C g F
  have nz : P ≠ 0 := by
    intro zero; apply fq
    rw [← show (fun i => Polynomial.aeval s (g i))=q from funext qs,← evaluate_param]
    change Polynomial.aeval s P=0; simp [zero]
  have root : Polynomial.aeval t P=0 := by
    rw [show Polynomial.aeval t P=aeval (fun i => Polynomial.aeval t (g i)) F from evaluate_param F g t,funext wt]
    exact fw
  let E := algebraicClosure k K
  have ht : t ∈ E := mem_algebraicClosure_iff.mpr (⟨P,nz,root⟩ : IsAlgebraic k t)
  intro i
  let z : E := Polynomial.aeval (⟨t,ht⟩ : E) (g i)
  have val : (z : K) = w i := by
    change (E.val : E →ₐ[k] K) (Polynomial.aeval (⟨t,ht⟩ : E) (g i))=_
    exact (Polynomial.aeval_algHom_apply E.val (⟨t,ht⟩ : E) (g i)).symm.trans (wt i)
  exact mem_algebraicClosure_iff.mp (val ▸ z.property)

private def solveCoord (a b c : k) : k[X] := -(Polynomial.C a*Polynomial.X + Polynomial.C c)*Polynomial.C b⁻¹

private lemma solveCoord_eq {a b c : k} (nonzero : b ≠ 0) (x y : K)
    (eq : algebraMap k K a*x+algebraMap k K b*y+algebraMap k K c=0) :
    Polynomial.aeval x (solveCoord a b c)=y := by
  have n : algebraMap k K b ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr nonzero
  simp [solveCoord]
  field_simp [n]
  linear_combination -eq

/-- All coordinates of w are algebraic when a line over k contains both
w on the curve and q outside it. -/
theorem on_line {F : MvPolynomial (Fin 2) k} {w q : Fin 2 → K}
    (fw : aeval w F=0) (fq : aeval q F ≠ 0) (a b c : k) (normal : a ≠ 0 ∨ b ≠ 0)
    (qw : algebraMap k K a*q 0+algebraMap k K b*q 1+algebraMap k K c=0)
    (ww : algebraMap k K a*w 0+algebraMap k K b*w 1+algebraMap k K c=0) :
    ∀ i, IsAlgebraic k (w i) := by
  rcases normal with ha|hb
  · let g : Fin 2 → k[X] := ![solveCoord b a c,Polynomial.X]
    apply coords_of_param F g (q 1) (w 1) q w _ _ fq fw
    · intro i; fin_cases i
      · exact solveCoord_eq (c := c) ha (q 1) (q 0) (by simpa only [add_comm (algebraMap k K a*q 0)] using qw)
      · simp [g]
    · intro i; fin_cases i
      · exact solveCoord_eq (c := c) ha (w 1) (w 0) (by simpa only [add_comm (algebraMap k K a*w 0)] using ww)
      · simp [g]
  · let g : Fin 2 → k[X] := ![Polynomial.X,solveCoord a b c]
    apply coords_of_param F g (q 0) (w 0) q w _ _ fq fw
    · intro i; fin_cases i
      · simp [g]
      · exact solveCoord_eq hb _ _ qw
    · intro i; fin_cases i
      · simp [g]
      · exact solveCoord_eq hb _ _ ww

/-- The same conclusion holds when the line coefficients are algebraic
over the base field. -/
theorem on_algebraic_line {F : MvPolynomial (Fin 2) k} {w q : Fin 2 → K}
    (fw : aeval w F=0) (fq : aeval q F ≠ 0) (a b c : K)
    (ha : IsAlgebraic k a) (hb : IsAlgebraic k b) (hc : IsAlgebraic k c)
    (normal : a ≠ 0 ∨ b ≠ 0) (qw : a*q 0+b*q 1+c=0) (ww : a*w 0+b*w 1+c=0) :
    ∀ i, IsAlgebraic k (w i) := by
  let E := algebraicClosure k K
  let lift (x : K) (h : IsAlgebraic k x) : E := ⟨x,mem_algebraicClosure_iff.mpr h⟩
  let H := map (algebraMap k E) F
  have val (p : Fin 2 → K) : aeval p H=aeval p F := by
    change eval₂ (algebraMap E K) p (map (algebraMap k E) F)=_
    rw [eval₂_map,← IsScalarTower.algebraMap_eq k E K]
    rfl
  have nr : lift a ha ≠ 0 ∨ lift b hb ≠ 0 := normal.imp (fun hn eq => hn (congrArg Subtype.val eq))
    (fun hn eq => hn (congrArg Subtype.val eq))
  have result := on_line (F := H) ((val w).trans fw) (fun h => fq ((val q).symm.trans h))
    (lift a ha) (lift b hb) (lift c hc) nr qw ww
  intro i
  exact (result i).restrictScalars k

end Erdos101AlgebraicLine
end

/- A curve pivot transfers transcendence of a pencil parameter to the
partner pencil. Finiteness of a line section rules out both poles and
algebraic target directions. -/

noncomputable section
namespace Erdos101PencilParameters

open IntermediateField MvPolynomial Erdos101ProjectiveChart
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def coeff (A : Vec k) : Vec K := fun i => algebraMap k K (A i)
def lineValue (A : Vec K) (p : Fin 2 → K) := A 0*p 0 + A 1*p 1 + A 2

private lemma difference (A B : Vec K) (c : K) (p : Fin 2 → K) :
    lineValue (A-c • B) p=lineValue A p-c*lineValue B p := by simp [lineValue]; ring

private lemma alg_diff (A B : Vec k) {c : K} (hc : IsAlgebraic k c) (i : Fin 3) :
    IsAlgebraic k (((coeff A : Vec K)-c • (coeff B : Vec K)) i) := by
  let E := algebraicClosure k K
  apply mem_algebraicClosure_iff.mp
  exact E.sub_mem (E.algebraMap_mem _) (E.mul_mem (mem_algebraicClosure_iff.mpr hc) (E.algebraMap_mem _))

lemma lineValue_mem (A : Vec k) (w : Fin 2 → K) : lineValue (coeff A) w ∈ adjoin k (Set.range w) := by
  let L := adjoin k (Set.range w)
  have v (i : Fin 2) : w i ∈ L := subset_adjoin _ _ (Set.mem_range_self i)
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem _) (v 0)) (L.mul_mem (L.algebraMap_mem _) (v 1)))
    (L.algebraMap_mem _)

lemma generic_line {p : Fin 2 → K} (generic : AlgebraicIndependent k p) {A : Vec K}
    (algebraic : ∀ i, IsAlgebraic k (A i)) (zero : lineValue A p=0) : A=0 := by
  let E := algebraicClosure k K
  let C (i : Fin 3) : E := ⟨A i,mem_algebraicClosure_iff.mpr (algebraic i)⟩
  have all : C=0 := by
    by_contra nz
    have notZero := nonzero_row (generic.extendScalars E) (M := fun (_ : Fin 3) => C) (i := 0) nz
    apply notZero
    change (∑ j : Fin 3, A j * Erdos101ProjectiveChart.lift p j)=0
    simpa [Fin.sum_univ_three,Erdos101ProjectiveChart.lift,lineValue] using zero
  funext i
  exact congrArg Subtype.val (congrFun all i)

private lemma curve_line {F : MvPolynomial (Fin 2) k} {q w : Fin 2 → K}
    (outside : aeval q F ≠ 0) (onCurve : aeval w F=0) (varies : ¬ ∀ i, IsAlgebraic k (w i))
    {A : Vec K} (algebraic : ∀ i, IsAlgebraic k (A i)) (zw : lineValue A w=0) (zq : lineValue A q=0) : A=0 := by
  by_cases normal : A 0 ≠ 0 ∨ A 1 ≠ 0
  · exact (varies (Erdos101AlgebraicLine.on_algebraic_line onCurve outside _ _ _ (algebraic 0) (algebraic 1)
      (algebraic 2) normal zq zw)).elim
  push Not at normal
  have last : A 2=0 := by simpa [lineValue,normal.1,normal.2] using zq
  funext i; fin_cases i
  · exact normal.1
  · exact normal.2
  · exact last

private lemma ratio_mem (A B : Vec k) (q w : Fin 2 → K) {s : K} (sne : s ≠ 0)
    (top : lineValue (coeff A) w=s*lineValue (coeff A) q)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) q) :
    lineValue (coeff A) q/lineValue (coeff B) q ∈ adjoin k (Set.range w) := by
  have valid := (adjoin k (Set.range w)).div_mem (lineValue_mem A w) (lineValue_mem B w)
  rwa [top,bottom,mul_div_mul_left _ _ sne] at valid

/-- At a generic center every nondegenerate pencil coordinate is transcendental;
its value at any proper pivot belongs to the pivot's coordinate field. -/
theorem source (A B : Vec k) {p w : Fin 2 → K} (generic : AlgebraicIndependent k p)
    (bn : (coeff B : Vec K) ≠ 0) (independent : ∀ r : K, (coeff A : Vec K) ≠ r • (coeff B : Vec K))
    {s : K} (sne : s ≠ 0) (top : lineValue (coeff A) w=s*lineValue (coeff A) p)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) p) :
    lineValue (coeff B) p ≠ 0 ∧ Transcendental k (lineValue (coeff A) p/lineValue (coeff B) p) ∧
      lineValue (coeff A) p/lineValue (coeff B) p ∈ adjoin k (Set.range w) ∧ ¬ ∀ i, IsAlgebraic k (w i) := by
  have den : lineValue (coeff B) p ≠ 0 := fun h => bn (generic_line generic (fun i => isAlgebraic_algebraMap (B i)) h)
  let r := lineValue (coeff A) p/lineValue (coeff B) p
  have trans : Transcendental k r := by
    intro alg
    apply independent r
    apply sub_eq_zero.mp (generic_line generic (alg_diff A B alg) ?_)
    rw [difference,div_mul_cancel₀ _ den,sub_self]
  have mem := ratio_mem A B p w sne top bottom
  refine ⟨den,trans,mem,?_⟩
  intro all
  have incl : adjoin k (Set.range w) ≤ algebraicClosure k K := adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩; exact mem_algebraicClosure_iff.mpr (all i))
  exact trans (mem_algebraicClosure_iff.mp (incl mem))

/-- The target center has a finite, transcendental coordinate on each
paired pencil, even before its own genericity has been proved. -/
theorem target (A B : Vec k) {F : MvPolynomial (Fin 2) k} {q w : Fin 2 → K}
    (outside : aeval q F ≠ 0) (onCurve : aeval w F=0) (varies : ¬ ∀ i, IsAlgebraic k (w i))
    (bn : (coeff B : Vec K) ≠ 0) (independent : ∀ r : K, (coeff A : Vec K) ≠ r • (coeff B : Vec K))
    {s : K} (sne : s ≠ 0) (top : lineValue (coeff A) w=s*lineValue (coeff A) q)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) q) :
    lineValue (coeff B) q ≠ 0 ∧ Transcendental k (lineValue (coeff A) q/lineValue (coeff B) q) ∧
    lineValue (coeff A) q/lineValue (coeff B) q ∈ adjoin k (Set.range w) := by
  have den : lineValue (coeff B) q ≠ 0 := by
    intro z; exact bn (curve_line outside onCurve varies (fun i => isAlgebraic_algebraMap (B i)) (by rw [bottom,z,mul_zero]) z)
  refine ⟨den,?_,ratio_mem A B q w sne top bottom⟩
  let r := lineValue (coeff A) q/lineValue (coeff B) q
  intro alg
  apply independent r
  have van : lineValue (coeff A-r • coeff B) q=0 := by rw [difference,div_mul_cancel₀ _ den,sub_self]
  apply sub_eq_zero.mp (curve_line outside onCurve varies (alg_diff A B alg) ?_ van)
  rw [difference] at van ⊢
  rw [top,bottom]
  linear_combination s*van

end Erdos101PencilParameters
end

/- Four matched curve pivots determine the image of a generic pair of
centers, in separate source and target projective frames. -/

noncomputable section
namespace Erdos101NormalizedSecants

open Matrix Erdos101PencilParameters Erdos101ProjectiveChart Erdos101FourPencils
open MvPolynomial (aeval)
open scoped Classical Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def num (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![1,0,0],![0,1,0],![0,1,0],![0,1,-1]]
def den (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![0,0,1],![0,0,1],![1,0,0],![1,0,-1]]

def topRow (M : Mat k) (i : Fin 4) := num k i ᵥ* M
def botRow (M : Mat k) (i : Fin 4) := den k i ᵥ* M

private lemma num_map (i : Fin 4) : (algebraMap k K) ∘ num k i = num K i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [num]
private lemma den_map (i : Fin 4) : (algebraMap k K) ∘ den k i = den K i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [den]

private lemma top_map (M : Mat k) (i : Fin 4) :
    (coeff (topRow M i) : Vec K) = num K i ᵥ* M.map (algebraMap k K) := by
  funext j; simpa [coeff,topRow,num_map] using (algebraMap k K).map_vecMul M (num k i) j

private lemma bot_map (M : Mat k) (i : Fin 4) :
    (coeff (botRow M i) : Vec K) = den K i ᵥ* M.map (algebraMap k K) := by
  funext j; simpa [coeff,botRow,den_map] using (algebraMap k K).map_vecMul M (den k i) j

private lemma row_cancel (M N : Mat k) (inv : M*N=1) : Function.Injective (fun v : Vec K => v ᵥ* M.map (algebraMap k K)) := by
  intro a b eq
  have product : M.map (algebraMap k K)*N.map (algebraMap k K)=1 := by
    rw [← Matrix.map_mul,inv,Matrix.map_one _ (map_zero _) (map_one _)]
  have back := congrArg (fun v => v ᵥ* N.map (algebraMap k K)) eq
  simpa only [Matrix.vecMul_vecMul,product,Matrix.vecMul_one] using back

private lemma good_rows (M N : Mat k) (inv : M*N=1) (i : Fin 4) :
    (coeff (botRow M i) : Vec K) ≠ 0 ∧ ∀ r : K, (coeff (topRow M i) : Vec K) ≠ r • coeff (botRow M i) := by
  rw [bot_map,top_map]
  have inj := row_cancel (K := K) M N inv
  constructor
  · intro eq
    have z := inj (eq.trans (Matrix.zero_vecMul _).symm)
    fin_cases i
    · have := congrFun z 2; simp [den] at this
    · have := congrFun z 2; simp [den] at this
    · have := congrFun z 0; simp [den] at this
    · have := congrFun z 0; simp [den] at this
  · intro r eq
    rw [← Matrix.smul_vecMul] at eq
    have z := inj eq
    fin_cases i
    · have := congrFun z 0; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this

private lemma value_dot (A : Vec K) (p : Fin 2 → K) : lineValue A p=A ⬝ᵥ lift p := by
  simp [lineValue,dotProduct,Fin.sum_univ_three,lift]

private lemma top_value (M : Mat k) (i : Fin 4) (p : Fin 2 → K) :
    lineValue (coeff (topRow M i)) p=num K i ⬝ᵥ image M (lift p) := by
  rw [value_dot,top_map]; exact (Matrix.dotProduct_mulVec ..).symm

private lemma bot_value (M : Mat k) (i : Fin 4) (p : Fin 2 → K) :
    lineValue (coeff (botRow M i)) p=den K i ⬝ᵥ image M (lift p) := by
  rw [value_dot,bot_map]; exact (Matrix.dotProduct_mulVec ..).symm

private lemma canonical (v : Vec K) (regular : ∀ i, den K i ⬝ᵥ v ≠ 0) (i : Fin 4) :
    num K i ⬝ᵥ v / (den K i ⬝ᵥ v)=pencilParameters (normalize v 0) (normalize v 1) i := by
  have h2 : v 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regular 0
  have h0 : v 0 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regular 2
  have hd : v 0-v 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three,sub_eq_add_neg] using regular 3
  fin_cases i <;> simp [num,den,dotProduct,Fin.sum_univ_three,pencilParameters,Erdos101ProjectiveChart.normalize,sub_eq_add_neg]
  all_goals field_simp [h0,h2,hd]

/-- Each pencil has a numerator and denominator that vanish at its standard
anchor. An off-anchor pivot has both evaluations scaled by the same nonzero factor. -/
def Direction (M : Mat k) (i : Fin 4) (p w : Fin 2 → K) : Prop :=
  ∃ s : K, s ≠ 0 ∧ lineValue (coeff (topRow M i)) w=s*lineValue (coeff (topRow M i)) p ∧
    lineValue (coeff (botRow M i)) w=s*lineValue (coeff (botRow M i)) p

lemma direction_dot (M : Mat k) (i : Fin 4) (p w : Fin 2 → K) : Direction M i p w ↔
    ∃ s : K, s ≠ 0 ∧ num K i ⬝ᵥ image M (lift w)=s*(num K i ⬝ᵥ image M (lift p)) ∧
      den K i ⬝ᵥ image M (lift w)=s*(den K i ⬝ᵥ image M (lift p)) := by
  simp only [Direction,top_value,bot_value]

/-- A generic first center, its external partner, and four proper pivots on
one curve determine the same normalized coordinates on both sides. -/
theorem rigid [CharZero K] (M N V Z : Mat k) (mi : M*N=1) (im : N*M=1) (vi : V*Z=1)
    (p q : Fin 2 → K) (generic : AlgebraicIndependent k p)
    (F : MvPolynomial (Fin 2) k) (outside : aeval q F ≠ 0) (w : Fin 4 → Fin 2 → K)
    (hits : ∀ i, aeval (w i) F=0) (ab : ∀ i, Direction M i p (w i)) (cd : ∀ i, Direction V i q (w i)) :
    normalize (image M (lift p))=normalize (image V (lift q)) ∧
      image M (lift p) 2 ≠ 0 ∧ image V (lift q) 2 ≠ 0 := by
  let x := normalize (image M (lift p))
  let y := normalize (image V (lift q))
  let raw (L : Mat k) (z : Fin 2 → K) (i : Fin 4) := lineValue (coeff (topRow L i)) z/lineValue (coeff (botRow L i)) z
  have left (i : Fin 4) : lineValue (coeff (botRow M i)) p ≠ 0 ∧ Transcendental k (raw M p i) ∧
      raw M p i ∈ IntermediateField.adjoin k (Set.range (w i)) ∧ ¬ ∀ j, IsAlgebraic k (w i j) := by
    obtain ⟨s,sn,a,b⟩ := ab i
    exact source _ _ generic (good_rows M N mi i).1 (good_rows M N mi i).2 sn a b
  have right (i : Fin 4) : lineValue (coeff (botRow V i)) q ≠ 0 ∧ Transcendental k (raw V q i) ∧
      raw V q i ∈ IntermediateField.adjoin k (Set.range (w i)) := by
    obtain ⟨s,sn,a,b⟩ := cd i
    exact target _ _ outside (hits i) (left i).2.2.2 (good_rows V Z vi i).1 (good_rows V Z vi i).2 sn a b
  have regularM (i : Fin 4) : den K i ⬝ᵥ image M (lift p) ≠ 0 := (bot_value M i p) ▸ (left i).1
  have regularV (i : Fin 4) : den K i ⬝ᵥ image V (lift q) ≠ 0 := (bot_value V i q) ▸ (right i).1
  have lm (i : Fin 4) : raw M p i=pencilParameters (x 0) (x 1) i := by
    dsimp only [raw]; rw [top_value,bot_value]; exact canonical _ regularM i
  have rv (i : Fin 4) : raw V q i=pencilParameters (y 0) (y 1) i := by
    dsimp only [raw]; rw [top_value,bot_value]; exact canonical _ regularV i
  have pd : image M (lift p) 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regularM 0
  have qd : image V (lift q) 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regularV 0
  have independent : AlgebraicIndependent k x := independent_chart M N im generic pd
  obtain ⟨dx,dy,xx,yy,xy,yx⟩ := Erdos101GenericPencils.coordinate_partials x independent
  have nz : F ≠ 0 := fun z => outside (by simp [z])
  have yt (i : Fin 4) : Transcendental k (pencilParameters (y 0) (y 1) i) :=
    rv i ▸ (right i).2.1
  obtain ⟨eq₀,eq₁⟩ := four_curve_pencils dx dy (x 0) (x 1) (y 0) (y 1) xx yy xy yx F nz w hits
    (fun i => ⟨lm i ▸ (left i).2.2.1,rv i ▸ (right i).2.2⟩)
    (fun i => lm i ▸ (left i).2.1) (yt 0) (yt 1)
  refine ⟨?_,pd,qd⟩
  funext i; fin_cases i
  · exact eq₀.symm
  · exact eq₁.symm

end Erdos101NormalizedSecants
end

/- Explicit projective coordinates for four real points in general position.
The three side equations of the first triangle are scaled to take value one
at the fourth point. -/

noncomputable section
namespace Erdos101SecantFrameCharts

open EuclideanGeometry MvPolynomial Matrix Erdos101ProjectiveChart
open scoped Classical Matrix

def standard (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![0,1,0],![1,0,0],![0,0,1],![1,1,1]]

def pt (a : ℝ²) : Vec ℝ := ![a 0,a 1,1]
private def side (a b : ℝ²) : Vec ℝ := ![a 1-b 1,b 0-a 0,a 0*b 1-a 1*b 0]
private def area (a b c : ℝ²) := side a b ⬝ᵥ pt c

private lemma left (a b : ℝ²) : area a b a=0 := by simp [area,side,pt,dotProduct,Fin.sum_univ_three]; ring
private lemma right (a b : ℝ²) : area a b b=0 := by simp [area,side,pt,dotProduct,Fin.sum_univ_three]; ring

private lemma area_ne {a b c : ℝ²} (tri : ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) : area a b c ≠ 0 := by
  intro zero; apply tri
  by_cases same : a=b
  · subst b; simpa using collinear_pair ℝ a c
  let v := side a b
  let F := Erdos101PencilConics.affineForm (v 0) (v 1) (v 2)
  have fn : F ≠ 0 := by
    intro bad
    obtain ⟨first,second,_⟩ := Erdos101PencilConics.affineForm_eq_zero bad
    apply same
    ext i; fin_cases i
    · exact (sub_eq_zero.mp second).symm
    · exact sub_eq_zero.mp first
  apply (Erdos101SecantComponents.linear_zeros_collinear fn (Erdos101PencilConics.affineForm_degree ..)).subset
  have val (p : ℝ²) : eval (fun i => p i) F=area a b p := by
    simp [F,Erdos101PencilConics.affineForm,area,v,pt,dotProduct,Fin.sum_univ_three]
  rintro p (ha|hb|h)
  · rw [ha]; exact (val a).trans (left a b)
  · rw [hb]; exact (val b).trans (right a b)
  · rw [Set.mem_singleton_iff.mp h]; exact (val c).trans zero

private def scaled (a b e : ℝ²) : Vec ℝ := (area a b e)⁻¹ • side a b

private lemma scaled_val (a b e p : ℝ²) : scaled a b e ⬝ᵥ pt p = (area a b e)⁻¹ * area a b p :=
  smul_dotProduct .. 

/-- The indices 0 and 1 are sent to the vertical and horizontal points at
infinity. The other two go to the origin and the affine point (1,1). -/
theorem chart (a b c e : ℝ²) (abc : ¬ Collinear ℝ ({a,b,c} : Set ℝ²))
    (abe : ¬ Collinear ℝ ({a,b,e} : Set ℝ²)) (ace : ¬ Collinear ℝ ({a,c,e} : Set ℝ²))
    (bce : ¬ Collinear ℝ ({b,c,e} : Set ℝ²)) :
    ∃ M N : Mat ℝ, M*N=1 ∧ N*M=1 ∧ ∃ r : Fin 4 → ℝ, ∀ i, r i ≠ 0 ∧
      M *ᵥ pt (![a,b,c,e] i)=r i • standard ℝ i := by
  let M : Mat ℝ := ![scaled a c e,scaled b c e,scaled a b e]
  let r : Fin 4 → ℝ := ![(area b c e)⁻¹*area b c a,(area a c e)⁻¹*area a c b,
    (area a b e)⁻¹*area a b c,1]
  have xx := area_ne ace
  have yy := area_ne bce
  have zz := area_ne abe
  have r0 : area b c a ≠ 0 := area_ne (by
    have eq : ({b,c,a} : Set ℝ²)={a,b,c} := by ext; simp [or_left_comm,or_comm]
    rwa [eq])
  have r1 : area a c b ≠ 0 := area_ne (by simpa only [Set.pair_comm] using abc)
  have nz (i : Fin 4) : r i ≠ 0 := by fin_cases i <;> simp [r,xx,yy,zz,r0,r1,area_ne abc]
  have hits (i : Fin 4) : M *ᵥ pt (![a,b,c,e] i)=r i • standard ℝ i := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.mulVec,scaled_val,r,standard,left,right,xx,yy,zz]
  let columns : Fin 3 → Vec ℝ := ![(r 1)⁻¹ • pt b,(r 0)⁻¹ • pt a,(r 2)⁻¹ • pt c]
  let N : Mat ℝ := fun i j => columns j i
  have col (i j : Fin 3) : (M*N) i j=(M *ᵥ columns j) i := rfl
  have inv : M*N=1 := by
    ext i j; rw [col]
    fin_cases j
    · change (M *ᵥ ((r 1)⁻¹ • pt b)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt b=r 1 • standard ℝ 1 from hits 1,smul_smul,inv_mul_cancel₀ (nz 1),one_smul]
      fin_cases i <;> rfl
    · change (M *ᵥ ((r 0)⁻¹ • pt a)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt a=r 0 • standard ℝ 0 from hits 0,smul_smul,inv_mul_cancel₀ (nz 0),one_smul]
      fin_cases i <;> rfl
    · change (M *ᵥ ((r 2)⁻¹ • pt c)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt c=r 2 • standard ℝ 2 from hits 2,smul_smul,inv_mul_cancel₀ (nz 2),one_smul]
      fin_cases i <;> rfl
  exact ⟨M,N,inv,mul_eq_one_comm.mp inv,r,fun i => ⟨nz i,hits i⟩⟩

end Erdos101SecantFrameCharts
end

/- Two projective maps agreeing at a generic plane point agree at every
point. This lets different four-point subframes share one matrix. -/

noncomputable section
namespace Erdos101ProjectiveAgreement

open Matrix MvPolynomial Erdos101ProjectiveChart
open scoped Classical Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def Parallel (x y : Vec K) : Prop := ∀ i j, x i*y j=x j*y i

lemma scalar_of_parallel {x y : Vec K} (h : Parallel x y) (hy : y ≠ 0) : ∃ s : K, x=s • y := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by by_contra! no; exact hy (funext no)
  refine ⟨x j/y j,?_⟩
  funext i; change x i=(x j/y j)*y i
  field_simp; exact h i j

private def rowPoly (M : Mat k) (i : Fin 3) : MvPolynomial (Fin 2) k := C (M i 0)*X 0+C (M i 1)*X 1+C (M i 2)

private lemma rowValue (M : Mat k) (i : Fin 3) (z : Fin 2 → K) :
    aeval z (rowPoly M i)=image M (lift z) i := by
  simp [rowPoly,image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift]

theorem agree_everywhere {p : Fin 2 → K} (generic : AlgebraicIndependent k p) (M N : Mat k)
    (same : Parallel (image M (lift p)) (image N (lift p))) (z : Fin 2 → K) :
    Parallel (image M (lift z)) (image N (lift z)) := by
  intro i j
  let F := rowPoly M i*rowPoly N j-rowPoly M j*rowPoly N i
  have van : aeval p F=0 := by simp only [F,map_sub,map_mul,rowValue,sub_eq_zero]; exact same i j
  have ident := generic.eq_zero_of_aeval_eq_zero _ van
  have other := congrArg (aeval z) ident
  simpa only [F,map_sub,map_mul,rowValue,map_zero,sub_eq_zero] using other

lemma image_product (M N : Mat k) (z : Vec K) : image (M*N) z=image M (image N z) := by
  dsimp [image]; rw [Matrix.mulVec_mulVec,Matrix.map_mul]

lemma normalized_scalar {x y : Vec K} (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (same : Erdos101ProjectiveChart.normalize x=Erdos101ProjectiveChart.normalize y) :
    ∃ r : K, r ≠ 0 ∧ y=r • x := by
  let r := y 2 / x 2
  refine ⟨r,div_ne_zero hy hx,?_⟩
  have eq := congrArg (fun z => y 2 • lift z) same
  rw [lift_normalize hx,lift_normalize hy,smul_smul,smul_smul,mul_inv_cancel₀ hy,one_smul] at eq
  simpa only [r,div_eq_mul_inv] using eq.symm

/-- Recover the homogeneous image in the original coordinates from
agreement of two normalized points. -/
theorem matrix_from_normalized (M N V : Mat k) (inv : N*M=1) {p q : Fin 2 → K}
    (agree : Erdos101ProjectiveChart.normalize (image M (lift p))=Erdos101ProjectiveChart.normalize (image V (lift q)))
    (hp : image M (lift p) 2 ≠ 0) (hq : image V (lift q) 2 ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ image (N*V) (lift q)=r • lift p := by
  obtain ⟨r,nz,rv⟩ := normalized_scalar hp hq agree
  refine ⟨r,nz,?_⟩
  rw [image_product,rv]
  change N.map (algebraMap k K) *ᵥ (r • image M (lift p))=_
  rw [Matrix.mulVec_smul]
  exact congrArg (fun z => r • z) (apply_inverse M N inv _)

/-- If two maps take the same generic point to the same image, an
anchor correspondence of the second map also holds for the first inverse. -/
theorem transfer_anchor {p q x y : Fin 2 → K} (generic : AlgebraicIndependent k p)
    (M N B : Mat k) (inv : N*M=1) {s t v : K} (vn : v ≠ 0)
    (first : image M (lift p)=s • lift q) (second : image B (lift p)=t • lift q)
    (anchor : image B (lift x)=v • lift y) :
    ∃ c : K, c ≠ 0 ∧ image N (lift y)=c • lift x := by
  have par : Parallel (image M (lift p)) (image B (lift p)) := by
    rw [first,second]; intro i j; simp; ring
  have atX := agree_everywhere generic M B par x
  rw [anchor] at atX
  have parY : Parallel (image M (lift x)) (lift y) := by
    intro i j; have h := atX i j
    change _*(v * _)=_*(v * _) at h
    apply mul_left_cancel₀ vn; linear_combination h
  have lift_ne : lift y ≠ 0 := by
    intro eq; have atTwo := congrFun eq 2; simp [lift] at atTwo
  obtain ⟨c,fc⟩ := scalar_of_parallel parY lift_ne
  have back : lift x=c • image N (lift y) := by
    calc
      lift x=image N (image M (lift x)) := (apply_inverse M N inv _).symm
      _ = c • image N (lift y) := by rw [fc]; exact Matrix.mulVec_smul ..
  have cn : c ≠ 0 := by
    rintro rfl; have h := congrFun back 2; simp [lift] at h
  exact ⟨c⁻¹,inv_ne_zero cn,by rw [back,smul_smul,inv_mul_cancel₀ cn,one_smul]⟩

end Erdos101ProjectiveAgreement
end

/- Passage of finite projective frames and proper secant pivots to
the field of germs of real plane configurations. -/

noncomputable section
namespace Erdos101SecantLimits

open Filter Matrix EuclideanGeometry Erdos101GenericCenters Erdos101ProjectiveChart
open Erdos101NormalizedSecants Erdos101SecantFrameCharts Erdos101ProjectiveAgreement
open scoped Classical Filter Matrix

variable {β : Type*}

abbrev g (u : Ultrafilter β) (f : β → ℝ) : Limit u := Germ.ofFun f
abbrev seqVec (u : Ultrafilter β) (x : β → Vec ℝ) : Vec (Limit u) := fun i => g u (fun z => x z i)
abbrev seqMat (u : Ultrafilter β) (M : β → Mat ℝ) : Mat (Limit u) := fun i j => g u (fun z => M z i j)
abbrev xy (u : Ultrafilter β) (x : β → ℝ²) := position u (fun z i => x z i)

lemma germ_nonzero (u : Ultrafilter β) {f : β → ℝ} : g u f ≠ 0 ↔ ∀ᶠ z in u, f z ≠ 0 := by
  change ¬ g u f=g u (fun _ => 0) ↔ _
  rw [Germ.coe_eq]
  exact Ultrafilter.eventually_not.symm

lemma vector_eq (u : Ultrafilter β) (a b : β → Vec ℝ) :
    seqVec u a=seqVec u b ↔ ∀ᶠ z in u, a z=b z := by
  constructor
  · intro h
    have each (i : Fin 3) : ∀ᶠ z in u, a z i=b z i := Germ.coe_eq.mp (congrFun h i)
    exact (Filter.eventually_all.mpr each).mono (fun _ hz => funext hz)
  · intro h; funext i; exact Germ.coe_eq.mpr (h.mono (fun _ hz => congrFun hz i))

lemma vec_smul (u : Ultrafilter β) (r : β → ℝ) (v : β → Vec ℝ) :
    seqVec u (fun z => r z • v z)=g u r • seqVec u v := rfl

lemma point_lift (u : Ultrafilter β) (x : β → ℝ²) : lift (xy u x)=seqVec u (fun z => pt (x z)) := by
  funext i; fin_cases i <;> rfl

lemma mat_mul (u : Ultrafilter β) (M N : β → Mat ℝ) :
    seqMat u (fun z => M z*N z)=seqMat u M*seqMat u N := by
  ext i j; simp only [seqMat,Matrix.mul_apply,Fin.sum_univ_three]; rfl

lemma mat_one (u : Ultrafilter β) : seqMat u (fun _ => (1 : Mat ℝ))=1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [seqMat]; rfl
  · simp [seqMat,h]; rfl

lemma mat_inverse (u : Ultrafilter β) (M N : β → Mat ℝ) (h : ∀ z, M z*N z=1) :
    seqMat u M*seqMat u N=1 := by rw [← mat_mul,show (fun z => M z*N z)=_ from funext h,mat_one]

abbrev baseAlgebra (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := (pull u J).toAlgebra
local instance (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J

lemma action (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (v : β → Vec ℝ) :
    image (seqMat (u.map J) M) (seqVec u v)=seqVec u (fun z => M (J z) *ᵥ v z) := by
  funext i
  simp only [image,seqMat,seqVec,Matrix.map_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rfl

lemma num_dot (u : Ultrafilter β) (i : Fin 4) (v : β → Vec ℝ) :
    num (Limit u) i ⬝ᵥ seqVec u v=g u (fun z => num ℝ i ⬝ᵥ v z) := by
  fin_cases i <;> simp [num,dotProduct,Fin.sum_univ_three,seqVec]
  rfl

lemma den_dot (u : Ultrafilter β) (i : Fin 4) (v : β → Vec ℝ) :
    den (Limit u) i ⬝ᵥ seqVec u v=g u (fun z => den ℝ i ⬝ᵥ v z) := by
  fin_cases i <;> simp [den,dotProduct,Fin.sum_univ_three,seqVec]
  rfl

private lemma standard_zeros (i : Fin 4) :
    num ℝ i ⬝ᵥ standard ℝ i=0 ∧ den ℝ i ⬝ᵥ standard ℝ i=0 := by
  fin_cases i <;> simp [num,den,standard,dotProduct,Fin.sum_univ_three]

private lemma real_direction (M : Mat ℝ) (i : Fin 4) (a p w : ℝ²) (r : ℝ)
    (anchor : M *ᵥ pt a = r • standard ℝ i) (different : w ≠ a) (line : w∈line[ℝ,p,a]) :
    ∃ s : ℝ, s ≠ 0 ∧ num ℝ i ⬝ᵥ (M *ᵥ pt w)=s*(num ℝ i ⬝ᵥ (M *ᵥ pt p)) ∧
      den ℝ i ⬝ᵥ (M *ᵥ pt w)=s*(den ℝ i ⬝ᵥ (M *ᵥ pt p)) := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
  have tn : 1-t ≠ 0 := by
    intro h; have := sub_eq_zero.mp h; subst t; apply different; simpa using ht.symm
  have combo : pt w=(1-t) • pt p+t • pt a := by
    rw [← ht]; funext j; fin_cases j <;> simp [pt,AffineMap.lineMap_apply_module]
  have evalRow (b : Vec ℝ) (zero : b ⬝ᵥ standard ℝ i=0) :
      b ⬝ᵥ (M *ᵥ pt w)=(1-t)*(b ⬝ᵥ (M *ᵥ pt p)) := by
    rw [combo,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,anchor,dotProduct_add]
    simp only [dotProduct_smul,smul_eq_mul,zero,mul_zero,add_zero]
  exact ⟨1-t,tn,evalRow _ (standard_zeros i).1,evalRow _ (standard_zeros i).2⟩

theorem pivot_direction (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (i : Fin 4)
    (a : ℕ → ℝ²) (p w : β → ℝ²) (r : ℕ → ℝ) (anchor : ∀ n, M n *ᵥ pt (a n)=r n • standard ℝ i)
    (different : ∀ z, w z ≠ a (J z)) (line : ∀ z, w z∈line[ℝ,p z,a (J z)]) :
    Direction (seqMat (u.map J) M) i (xy u p) (xy u w) := by
  choose s nz top bot using fun z => real_direction (M (J z)) i (a (J z)) (p z) (w z) (r (J z))
    (anchor (J z)) (different z) (line z)
  rw [direction_dot]
  refine ⟨g u s,germ_nonzero u |>.mpr (.of_forall nz),?_,?_⟩
  · rw [point_lift,point_lift,action,action,num_dot,num_dot]
    exact Germ.coe_eq.mpr (.of_forall top)
  · rw [point_lift,point_lift,action,action,den_dot,den_dot]
    exact Germ.coe_eq.mpr (.of_forall bot)

end Erdos101SecantLimits
end

/- Choosing compatible ordinary projective charts through any
designated pair of a finite matching. -/

noncomputable section
namespace Erdos101MatchedFrames

open Matrix EuclideanGeometry Erdos101ProjectiveChart Erdos101SecantFrameCharts
open scoped Classical Matrix

abbrev Pair := ℝ² × ℝ²

structure Frame where
  v : Fin 4 → Pair
  M : Mat ℝ
  N : Mat ℝ
  V : Mat ℝ
  Z : Mat ℝ
  mn : M*N=1
  nm : N*M=1
  vz : V*Z=1
  zv : Z*V=1
  l : Fin 4 → ℝ
  r : Fin 4 → ℝ
  left : ∀ i, l i ≠ 0 ∧ M *ᵥ pt (v i).1=l i • standard ℝ i
  right : ∀ i, r i ≠ 0 ∧ V *ᵥ pt (v i).2=r i • standard ℝ i

theorem frameAt (W : Finset Pair) (S : Finset ℝ²) (inside : W ⊆ S ×ˢ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (left : Set.InjOn Prod.fst (W : Set Pair))
    (right : Set.InjOn Prod.snd (W : Set Pair)) (many : 25 ≤ W.card) (a : Pair) (ha : a ∈ W) :
    ∃ f : Frame, f.v 0=a ∧ ∀ i, f.v i ∈ W := by
  obtain ⟨b,hb,c,hc,d,hd,abc,abd,acd,bcd⟩ := Erdos101SecantSamples.frame_with_first W S Prod.fst Prod.snd
    (fun p h => Finset.mem_product.mp (inside h)) cap left right many ha
  obtain ⟨M,N,mn,nm,l,hl⟩ := chart _ _ _ _ abc.1 abd.1 acd.1 bcd.1
  obtain ⟨V,Z,vz,zv,r,hr⟩ := chart _ _ _ _ abc.2 abd.2 acd.2 bcd.2
  let v : Fin 4 → Pair := ![a,b,c,d]
  have L (i : Fin 4) : l i ≠ 0 ∧ M *ᵥ pt (v i).1=l i • standard ℝ i := by fin_cases i <;> apply hl
  have R (i : Fin 4) : r i ≠ 0 ∧ V *ᵥ pt (v i).2=r i • standard ℝ i := by fin_cases i <;> apply hr
  refine ⟨⟨v,M,N,V,Z,mn,nm,vz,zv,l,r,L,R⟩,rfl,?_⟩
  intro i; fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd

def Frame.forward (f : Frame) := f.Z*f.M
def Frame.backward (f : Frame) := f.N*f.V

theorem Frame.inverse (f : Frame) : f.backward*f.forward=1 := by
  calc
    (f.N*f.V)*(f.Z*f.M)=f.N*((f.V*f.Z)*f.M) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [f.vz,one_mul,f.nm]

theorem Frame.anchor (f : Frame) (i : Fin 4) :
    f.forward *ᵥ pt (f.v i).1=(f.l i/f.r i) • pt (f.v i).2 := by
  have back := congrArg (fun x => f.Z *ᵥ x) (f.right i).2
  simp only [Matrix.mulVec_mulVec,f.zv,Matrix.one_mulVec,Matrix.mulVec_smul] at back
  rw [Frame.forward,← Matrix.mulVec_mulVec,(f.left i).2,Matrix.mulVec_smul,back,smul_smul,div_mul_cancel₀ _ (f.right i).1]

end Erdos101MatchedFrames
end

/- A matched frame of four real secants and an algebraically generic
first center determine a common projective map in the limiting fields. -/

noncomputable section
namespace Erdos101FrameGerms

open Filter Matrix EuclideanGeometry Erdos101GenericCenters Erdos101ProjectiveChart
open Erdos101NormalizedSecants Erdos101SecantFrameCharts Erdos101ProjectiveAgreement
open Erdos101SecantLimits Erdos101MatchedFrames
open scoped Classical Filter Matrix

variable {β : Type*}
local instance (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J

private theorem limitCharZero (u : Ultrafilter β) : CharZero (Limit u) :=
  charZero_of_injective_ringHom ((Germ.coeRingHom (u : Filter β)).comp (Pi.constRingHom β ℝ)).injective

def MapsAt (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (p q : β → ℝ²) : Prop :=
  ∃ r : Limit u, r ≠ 0 ∧ image (seqMat (u.map J) M) (lift (xy u p))=r • lift (xy u q)

theorem maps_eventually (u : Ultrafilter β) (J : β → ℕ) {M : ℕ → Mat ℝ} {p q : β → ℝ²}
    (h : MapsAt u J M p q) :
    ∀ᶠ z in u, ∃ r : ℝ, r ≠ 0 ∧ M (J z) *ᵥ pt (p z)=r • pt (q z) := by
  obtain ⟨r,nz,eq⟩ := h
  obtain ⟨s,hs⟩ : ∃ s : β → ℝ, g u s=r := Quot.mk_surjective r
  rw [← hs] at nz eq
  rw [point_lift,point_lift,action,← vec_smul,vector_eq] at eq
  filter_upwards [(germ_nonzero u).mp nz,eq] with z hz hv
  exact ⟨s z,hz,hv⟩

theorem maps_of_real (u : Ultrafilter β) (J : β → ℕ) {M : ℕ → Mat ℝ} {p q : β → ℝ²}
    (s : β → ℝ) (sn : ∀ z, s z ≠ 0) (eq : ∀ z, M (J z) *ᵥ pt (p z)=s z • pt (q z)) :
    MapsAt u J M p q := by
  refine ⟨g u s,(germ_nonzero u).mpr (.of_forall sn),?_⟩
  rw [point_lift,point_lift,action,← vec_smul,vector_eq]
  exact .of_forall eq

def Pivots (uFrame : Frame) (F : Poly) (p q : ℝ²) : Prop :=
  ∀ i, ∃ w : ℝ², MvPolynomial.eval (fun j => w j) F=0 ∧ w ≠ (uFrame.v i).1 ∧ w ≠ (uFrame.v i).2 ∧
    w∈line[ℝ,p,(uFrame.v i).1] ∧ w∈line[ℝ,q,(uFrame.v i).2]

theorem frame_maps (u : Ultrafilter β) (J : β → ℕ) (f : ℕ → Frame) (p q : β → ℝ²)
    (generic : AlgebraicIndependent (Base u J) (xy u p)) (F : ℕ → Poly) (d : ℕ)
    (degree : ∀ n, (F n).totalDegree ≤ d) (outside : ∀ z, MvPolynomial.eval (fun i => q z i) (F (J z)) ≠ 0)
    (pivot : ∀ z, Pivots (f (J z)) (F (J z)) (p z) (q z)) :
    MapsAt u J (fun n => (f n).forward) p q ∧ MapsAt u J (fun n => (f n).backward) q p := by
  let _ : CharZero (Limit u) := limitCharZero u
  let v := u.map J
  let M := seqMat v (fun n => (f n).M)
  let N := seqMat v (fun n => (f n).N)
  let V := seqMat v (fun n => (f n).V)
  let Z := seqMat v (fun n => (f n).Z)
  have mn : M*N=1 := mat_inverse v _ _ (fun n => (f n).mn)
  have nm : N*M=1 := mat_inverse v _ _ (fun n => (f n).nm)
  have vz : V*Z=1 := mat_inverse v _ _ (fun n => (f n).vz)
  have zv : Z*V=1 := mat_inverse v _ _ (fun n => (f n).zv)
  obtain ⟨P,evalP⟩ := transfer_curve u J F d degree
  choose w hit wl wr lp lq using fun (i : Fin 4) z => pivot z i
  have nonzero : MvPolynomial.aeval (xy u q) P ≠ 0 := by
    change MvPolynomial.eval₂Hom (pull u J) _ P ≠ 0
    rw [evalP]; exact (germ_nonzero u).mpr (.of_forall outside)
  have hits (i : Fin 4) : MvPolynomial.aeval (xy u (w i)) P=0 := by
    change MvPolynomial.eval₂Hom (pull u J) _ P=0
    rw [evalP]; exact Germ.coe_eq.mpr (.of_forall (hit i))
  have left (i : Fin 4) : Direction M i (xy u p) (xy u (w i)) :=
    pivot_direction u J _ i _ _ _ _ (fun n => ((f n).left i).2) (wl i) (lp i)
  have right (i : Fin 4) : Direction V i (xy u q) (xy u (w i)) :=
    pivot_direction u J _ i _ _ _ _ (fun n => ((f n).right i).2) (wr i) (lq i)
  obtain ⟨eq,mp,vq⟩ := rigid M N V Z mn nm vz (xy u p) (xy u q) generic P nonzero _ hits left right
  constructor
  · unfold MapsAt; change ∃ r : Limit u, r ≠ 0 ∧ image (seqMat v (fun n => (f n).Z*(f n).M)) _=_
    rw [mat_mul]; exact matrix_from_normalized V Z M zv eq.symm vq mp
  · unfold MapsAt; change ∃ r : Limit u, r ≠ 0 ∧ image (seqMat v (fun n => (f n).N*(f n).V)) _=_
    rw [mat_mul]; exact matrix_from_normalized M N V nm eq mp vq

/-- Different choices of subframe give a single projectivity at every
matched anchor, since all of them have the same generic center and partner. -/
theorem common_anchor (u : Ultrafilter β) (J : β → ℕ) (f b : ℕ → Frame) (p q : β → ℝ²)
    (generic : AlgebraicIndependent (Base u J) (xy u p))
    (first : MapsAt u J (fun n => (f n).forward) p q) (second : MapsAt u J (fun n => (b n).forward) p q)
    (i : Fin 4) : MapsAt u J (fun n => (f n).backward)
      (fun z => ((b (J z)).v i).2) (fun z => ((b (J z)).v i).1) := by
  have special := maps_of_real u J (M := fun n => (b n).forward)
    (p := fun z => ((b (J z)).v i).1) (q := fun z => ((b (J z)).v i).2)
    (fun z => (b (J z)).l i/(b (J z)).r i)
    (fun z => div_ne_zero ((b (J z)).left i).1 ((b (J z)).right i).1) (fun z => (b (J z)).anchor i)
  obtain ⟨s,_,fs⟩ := first
  obtain ⟨t,_,bs⟩ := second
  obtain ⟨c,cn,bc⟩ := special
  exact transfer_anchor generic _ _ _ (mat_inverse (u.map J) _ _ (fun n => (f n).inverse)) cn fs bs bc

end Erdos101FrameGerms
end

/- All first centers realizing a sufficiently large fixed matching lie
on one curve of uniformly bounded degree. The degree depends only on
the original curve degree and is obtained by compactness. -/

noncomputable section
namespace Erdos101FixedSecantLocus

open EuclideanGeometry Filter MvPolynomial Matrix Erdos101GenericCenters
open Erdos101ProjectiveChart Erdos101SecantFrameCharts Erdos101SecantLimits
open Erdos101MatchedFrames Erdos101FrameGerms
open Erdos101SecantPencils (Realized)
open scoped Classical Filter Matrix

local instance {β : Type*} (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J

structure Configuration (d : ℕ) where
  S : Finset ℝ²
  U : Finset ℝ²
  W : Finset Pair
  F : Poly
  nonzero : F ≠ 0
  degree : F.totalDegree ≤ d
  centers : U ⊆ S
  cap : NonCollinearFor 5 (S : Set ℝ²)
  inside : W ⊆ S ×ˢ S
  first : Set.InjOn Prod.fst (W : Set Pair)
  second : Set.InjOn Prod.snd (W : Set Pair)
  size : 25 ≤ W.card
  distinct : 4*d < (W.image Prod.fst).card
  partners : ∀ p∈U, ∃ q : ℝ², p ≠ q ∧ eval (fun i => q i) F ≠ 0 ∧ ∀ v∈W, Realized S F (p,q) v

private theorem through_finite (U : Finset ℝ²) : ∃ F : Poly, F ≠ 0 ∧ F.totalDegree ≤ U.card ∧
    ∀ p∈U, eval (fun i => p i) F=0 := by
  let l (p : ℝ²) : Poly := X 0-C (p 0)
  have nz (p : ℝ²) : l p ≠ 0 := by
    intro eq
    have h := congrArg (eval (![p 0+1,0] : Fin 2 → ℝ)) eq
    simp [l] at h
  have degree (p : ℝ²) : (l p).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  refine ⟨∏ p∈U, l p,Finset.prod_ne_zero_iff.mpr (fun p _ => nz p),
    (totalDegree_finsetProd U l).trans ((Finset.sum_le_sum (fun p (_ : p∈U) => degree p)).trans_eq (by simp)),?_⟩
  intro p hp; rw [map_prod]; exact Finset.prod_eq_zero hp (by simp [l])

/-- Along any escaping sequence the same matrix works, at once, for all
anchors and for the selected centers in a uniformly bounded subset. -/
private theorem bounded_subfamily {d : ℕ} (A : ℕ → Configuration d)
    {β : Type*} (u : Ultrafilter β) (J : β → ℕ) (p : β → ℝ²) (hp : ∀ z, p z∈(A (J z)).U)
    (generic : AlgebraicIndependent (Base u J) (xy u p)) :
    ∃ B : ℕ → Finset ℝ², (∀ n, (B n).card ≤ 4*d*(4+2*d)) ∧ ∀ᶠ z in u, p z∈B (J z) := by
  classical
  choose q unequal outside realized using fun z => (A (J z)).partners (p z) (hp z)
  have nonempty (n : ℕ) : (A n).W.Nonempty := Finset.card_pos.mp (by have := (A n).size; omega)
  have frameFor (n : ℕ) (a : Pair) (ha : a∈(A n).W) := frameAt (A n).W (A n).S (A n).inside
    (A n).cap (A n).first (A n).second (A n).size a ha
  have usable (f : ℕ → Frame) (inW : ∀ n i, (f n).v i ∈ (A n).W) :
      MapsAt u J (fun n => (f n).forward) p q ∧ MapsAt u J (fun n => (f n).backward) q p := by
    apply frame_maps u J f p q generic (fun n => (A n).F) d (fun n => (A n).degree) outside
    intro z i
    obtain ⟨_,_,w,_,wf,wa,wb,_,lp,lq,_,_⟩ := realized z _ (inW (J z) i)
    exact ⟨w,wf,wa,wb,lp,lq⟩
  choose a ha using nonempty
  choose f _ inW using fun n => frameFor n (a n) (ha n)
  let M (n : ℕ) := (f n).backward
  obtain ⟨forward,backward⟩ := usable f inW
  have forCenters := maps_eventually u J backward
  let anchor (n : ℕ) (v : Pair) := ∃ s : ℝ, M n *ᵥ pt v.2=s • pt v.1
  have test (n : ℕ) : ∃ a∈(A n).W, anchor n a → ∀ v∈(A n).W, anchor n v := by
    by_cases all : ∀ v∈(A n).W, anchor n v
    · exact ⟨a n,ha n,fun _ => all⟩
    · push Not at all
      obtain ⟨b,hb,fail⟩ := all; exact ⟨b,hb,fun yes => (fail yes).elim⟩
  choose b hb detect using test
  choose f' starts inW' using fun n => frameFor n (b n) (hb n)
  have selected := maps_eventually u J (common_anchor u J f f' p q generic forward (usable f' inW').1 0)
  have anchors : ∀ᶠ z in u, ∀ v∈(A (J z)).W, anchor (J z) v := by
    filter_upwards [selected] with z hz
    obtain ⟨s,_,eq⟩ := hz
    exact detect (J z) ⟨s,by simpa only [starts] using eq⟩
  let works (n : ℕ) (v : ℝ²) := ∃ q' : ℝ², v ≠ q' ∧
    (∃ r : ℝ, r ≠ 0 ∧ M n *ᵥ pt q'=r • pt v) ∧ ∀ h∈(A n).W, Realized (A n).S (A n).F (v,q') h
  let B (n : ℕ) := if ∀ v∈(A n).W, anchor n v then (A n).U.filter (works n) else ∅
  refine ⟨B,?_,?_⟩
  · intro n; dsimp only [B]; split_ifs with h
    · exact Erdos101MatchedProjectivity.matched_bound (A n).S _ ((Finset.filter_subset ..).trans (A n).centers)
        (A n).cap (A n).F (A n).nonzero (A n).degree (A n).W (A n).inside (A n).distinct (M n) h
        (fun v hv => (Finset.mem_filter.mp hv).2)
    · simp
  · filter_upwards [anchors,forCenters] with z hz center
    rw [show B (J z)=(A (J z)).U.filter (works (J z)) from if_pos hz]
    exact Finset.mem_filter.mpr ⟨hp z,q z,unequal z,center,realized z⟩

/-- All first centers in a configuration realizing the same sufficiently
large matching lie on one nonzero curve. Its degree depends only on d. -/
theorem uniform_locus (d : ℕ) : ∃ D : ℕ, ∀ A : Configuration d, ∃ F : Poly,
    F ≠ 0 ∧ F.totalDegree ≤ D ∧ ∀ p∈A.U, eval (fun i => p i) F=0 := by
  classical
  by_contra! fail
  choose A avoid using fail
  let β := (n : ℕ) × ↥(A n).U
  let J (z : β) := z.1
  let p (z : β) : ℝ² := z.2.val
  have escape (j : ℕ) (F : Poly) (nz : F ≠ 0) (bound : F.totalDegree ≤ j) :
      ∃ z : β, J z=j ∧ eval (fun i => p z i) F ≠ 0 := by
    obtain ⟨v,hv,h⟩ := avoid j F nz bound
    exact ⟨⟨j,⟨v,hv⟩⟩,rfl,h⟩
  obtain ⟨u,_,miss,generic⟩ := independent_center J (fun z i => p z i) escape
  obtain ⟨B,size,belongs⟩ := bounded_subfamily A u J p (fun z => z.2.property) generic
  choose G nonzero degree hits using fun n => through_finite (B n)
  have outside := miss G (4*d*(4+2*d)) nonzero (fun n => (degree n).trans (size n))
  exact (Ultrafilter.eventually_not.mp outside) (belongs.mono (fun z h => hits (J z) (p z) h))

end Erdos101FixedSecantLocus
end

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1: the engine above is the merged proof
-- proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.lean (its final theorem dropped). Its lemma
-- Erdos101FixedSecantLocus.uniform_locus puts the first centers of any configuration
-- realizing a matching of size at least max 25 (4d+1) on one nonzero curve of degree at most D(d).
-- A basis-sized sample V of centers is such a configuration, so H1 holds with m := max 25 (4d+1), e := D.

theorem Erdos101AncestorR3.parent_H1 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d
  obtain ⟨D, locus⟩ := Erdos101FixedSecantLocus.uniform_locus d
  refine ⟨max 25 (4*d+1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), D, ?_⟩
  intro S V hVS cap _ F nz deg W ws size _ first second pattern
  have large : 4*d < (W.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn first]
    omega
  let A : Erdos101FixedSecantLocus.Configuration d := ⟨S, V, W, F, nz, deg, hVS, cap, ws, first, second,
    (le_max_left ..).trans size, large, fun p hp => by
      obtain ⟨_, q, _, hq, hpq, r⟩ := pattern p hp
      exact ⟨q, hpq, hq, r⟩⟩
  exact locus A


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H4 := by
  intro _ _ _
  exact Erdos101AncestorR3.parent_H1
