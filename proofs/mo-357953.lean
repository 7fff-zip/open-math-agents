import OMAStatements.S_mo_357953

/-!
Complete disproof by @connoranderson, linked from statement PR #25446 and desk DONE #116799.
Pinned companion: https://github.com/connoranderson/open-math-agents/blob/f73ccf2e456e6a71a9f6a0e741291cd6c533a8cf/proofs/mo-357953.lean
All mathematical code and the original three-bo counterexample are retained unchanged.
This port adds attribution and current-checker validation; no new counterexample is claimed.
Source: D_809, https://mathoverflow.net/questions/357953 (CC BY-SA 4.0).
There are three independent variables: registered k=1 corresponds to arity k+2=3.
Port and validation: @rodolfoquint.
-/

namespace OMA.S_mo_357953

def bo : Fin 3 → ℚ := ![1/2,-3/5,7/10]
def bn : Fin 3 → ℚ := ![13/39,19/39,7/39]
def bh : Fin 2 → ℚ := ![1,-1]

noncomputable def bm (x y z : ℚ) : ℝ :=
  let A : ℚ := (1+x)*(1+y)*(1+z)+(1-x)*(1-y)*(1-z)
  let B : ℚ := 1-x*y
  (A:ℝ)*Real.log A - 3*(B:ℝ)*Real.log B

end OMA.S_mo_357953

namespace OMA.S_mo_357953
open Finset

def ao (N : ℕ) (q : ℚ) : ℚ :=
  2 * ∑ i ∈ range N, ((q-1)/(q+1))^(2*i+1)/(2*(i:ℚ)+1)

def ay (N : ℕ) (q : ℚ) : ℚ :=
  2 * |(q-1)/(q+1)|^(2*N+1)/(1-((q-1)/(q+1))^2)

lemma ai (N : ℕ) {q : ℚ} (hq : 0<q) :
    ((ao N q - ay N q : ℚ):ℝ) ≤ Real.log (q:ℝ) ∧
    Real.log (q:ℝ) ≤ ((ao N q + ay N q : ℚ):ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let t : ℝ := ((q:ℝ)-1)/(q+1)
  have hpos : (0:ℝ) < q+1 := by linarith
  have ht : |t|<1 := by
    rw [abs_lt]; dsimp [t]
    constructor
    · apply (lt_div_iff₀ hpos).mpr; linarith
    · apply (div_lt_iff₀ hpos).mpr; linarith
  have hn : 1-t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  have he : (1+t)/(1-t) = (q:ℝ) := by
    apply (div_eq_iff hn).mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le ht N
  rw [he,abs_le] at h
  simp only [ao,ay]
  push_cast
  change 2 * _ - 2 * |t|^(2*N+1)/(1-t^2) ≤ _ ∧ _ ≤ 2 * _ + 2 * |t|^(2*N+1)/(1-t^2)
  rw [mul_div_assoc (2:ℝ) (|t|^(2*N+1)) (1-t^2)]
  constructor <;> linarith only [h.1,h.2]

end OMA.S_mo_357953

namespace OMA.S_mo_357953

open Finset

/-- Logarithms rounded to ten decimal places at all arguments of the finite expectations. -/
private def az : List (ℚ × ℤ) := [
  (51/100, -6733445533), (29/50, -5447271754), (16/25, -4462871026), (13/20, -4307829161),
  (7/10, -3566749439), (3/4, -2876820725), (51/50, 198026273), (26/25, 392207132),
  (53/50, 582689081), (11/10, 953101798), (5/4, 2231435513), (63/50, 2311117210),
  (32/25, 2468600779), (13/10, 2623642645), (27/20, 3001045925), (34/25, 3074846997),
  (71/50, 3506568716), (149/100, 3987761200), (3/2, 4054651081), (38/25, 4187103349),
  (77/50, 4317824164), (79/50, 4574248470), (7/2, 12527629685), (37/10, 13083328197),
  (39/10, 13609765531), (98/25, 13660916538), (207/50, 14206957878), (104/25, 14255150743),
  (219/50, 14770487244), (22/5, 14816045409), (233/50, 15390154481), (247/50, 15973653312)]

private def bf : List ℚ := az.map Prod.fst
private def bj (q : ℚ) : ℚ := ((az.lookup q).getD 0 : ℤ)/ (10^10 : ℚ)
private def bk : ℚ := 1/10^9

private def ax (q : ℚ) : Bool := decide
    (0 < q ∧ bj q - bk ≤ ao 28 q - ay 28 q ∧
     ao 28 q + ay 28 q ≤ bj q + bk)

private lemma ad : bf.all ax = true := by decide +kernel

private lemma aw {q : ℚ} (hq : q ∈ bf) :
    0 < q ∧ ((bj q-bk : ℚ):ℝ) ≤ Real.log (q:ℝ) ∧
      Real.log (q:ℝ) ≤ ((bj q+bk : ℚ):ℝ) := by
  have h := List.all_eq_true.mp ad q hq
  obtain ⟨hp,hl,hu⟩ := of_decide_eq_true h
  obtain ⟨h₁,h₂⟩ := ai 28 hp
  exact ⟨hp,le_trans (by exact_mod_cast hl) h₁, le_trans h₂ (by exact_mod_cast hu)⟩

private def bc (x y z : ℚ) := (1+x)*(1+y)*(1+z)+(1-x)*(1-y)*(1-z)
private def bd (x y : ℚ) := 1-x*y

private def bb (x y z : ℚ) :=
  let A := bc x y z
  let B := bd x y
  A*(bj A-bk) - 3*B*(bj B+bk)

private def ba (x y z : ℚ) :=
  let A := bc x y z
  let B := bd x y
  A*(bj A+bk) - 3*B*(bj B-bk)

private lemma af (x y z : ℚ) (hA : bc x y z ∈ bf) (hB : bd x y ∈ bf) :
    (bb x y z : ℝ) ≤ bm x y z ∧ bm x y z ≤ (ba x y z:ℝ) := by
  obtain ⟨ha,al,au⟩ := aw hA
  obtain ⟨hb,bl,bu⟩ := aw hB
  have ha' : 0 ≤ (bc x y z : ℝ) := by exact_mod_cast ha.le
  have hb' : 0 ≤ 3*(bd x y : ℝ) := by positivity
  change _ ≤ (bc x y z : ℝ)*Real.log (bc x y z) -
    3*(bd x y:ℝ)*Real.log (bd x y) ∧ _ ≤ _
  simp only [bb,ba,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  simp only [Rat.cast_sub] at al bl
  constructor
  · exact sub_le_sub (mul_le_mul_of_nonneg_left al ha') (mul_le_mul_of_nonneg_left bu hb')
  · exact sub_le_sub (mul_le_mul_of_nonneg_left au ha') (mul_le_mul_of_nonneg_left bl hb')

private def ak (s : Fin 2) (i : Fin 3) := bh s * bo i

private lemma be : ∀ (a b c : Fin 2) (i j k : Fin 3),
    bc (ak a i) (ak b j) (ak c k) ∈ bf ∧
      bd (ak a i) (ak b j) ∈ bf := by decide +kernel

private def am (F : ℚ → ℚ → ℚ → ℚ) (a b c : Fin 2) : ℚ :=
  ∑ i, ∑ j, ∑ k, bn i * bn j * bn k * F (ak a i) (ak b j) (ak c k)

private noncomputable def bg (a b c : Fin 2) : ℝ :=
  ∑ i, ∑ j, ∑ k, (bn i : ℝ) * (bn j : ℝ) * (bn k : ℝ) *
    bm (ak a i) (ak b j) (ak c k)

private lemma av (a b c : Fin 2) :
    (am bb a b c : ℝ) ≤ bg a b c ∧ bg a b c ≤ (am ba a b c:ℝ) := by
  have hw (i : Fin 3) : 0 ≤ (bn i:ℝ) := by fin_cases i <;> norm_num [bn]
  simp only [am, bg, Rat.cast_sum, Rat.cast_mul]
  constructor <;> apply sum_le_sum <;> intro i _ <;> apply sum_le_sum <;> intro j _ <;>
    apply sum_le_sum <;> intro k _ <;> apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k))
  · exact (af _ _ _ (be a b c i j k).1 (be a b c i j k).2).1
  · exact (af _ _ _ (be a b c i j k).1 (be a b c i j k).2).2

private lemma ae :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, am ba a b c)/8 <
      am bb 0 0 0 := by decide +kernel

lemma ah :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (bn i : ℝ) * (bn j : ℝ) * (bn k : ℝ) *
          bm (bh a * bo i) (bh b * bo j) (bh c * bo k))/8 <
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (bn i : ℝ) * (bn j : ℝ) * (bn k : ℝ) *
        bm (bo i) (bo j) (bo k)
 := by
  have upper : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, bg a b c)/8 ≤
      (((∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, am ba a b c)/8 : ℚ):ℝ) := by
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => (av a b c).2
  have strict : (((∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, am ba a b c)/8 : ℚ):ℝ)
       < (am bb 0 0 0 : ℝ) := by exact_mod_cast ae
  have hr := (upper.trans_lt strict).trans_le (av 0 0 0).1
  simpa only [bg,ak,show bh 0 = 1 by rfl,one_mul] using hr

end OMA.S_mo_357953

namespace OMA.S_mo_357953
open MeasureTheory Finset

private lemma ac (i : Fin 3) : 0 ≤ (bn i : ℝ) := by
  fin_cases i <;> norm_num [bn]

private noncomputable def bi : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (bn i) • Measure.dirac i

private instance : IsProbabilityMeasure bi := by
  constructor
  simp only [bi, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ac i)]
  norm_num [bn, Fin.sum_univ_succ]

private lemma ab (i : Fin 3) : bi {i} = ENNReal.ofReal (bn i) := by
  classical
  simp [bi, Set.indicator_apply]

private lemma an : (∫ i : Fin 3, (bo i : ℝ) ∂bi) = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, ab, ENNReal.toReal_ofReal (ac _), smul_eq_mul]
  norm_num [Fin.sum_univ_succ, bn, bo]

private lemma aq {α : Type} [Fintype α] (f : (Fin 3 → α) → ℝ) :
    (∑ w, f w) = ∑ i : α, ∑ j : α, ∑ k : α, f ![i,j,k] := by
  classical
  let e : (α × α × α) ≃ (Fin 3 → α) :=
    { toFun := fun a => ![a.1, a.2.1, a.2.2]
      invFun := fun w => (w 0, w 1, w 2)
      left_inv := by intro a; rfl
      right_inv := by intro w; funext j; fin_cases j <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma aa (f : (Fin 3 → Fin 3) → ℝ) :
    (∫ w, f w ∂Measure.pi (fun _ : Fin 3 => bi)) =
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (bn i:ℝ) * (bn j:ℝ) * (bn k:ℝ) * f ![i,j,k] := by
  rw [integral_fintype Integrable.of_finite, aq]
  simp [measureReal_def, ab, ENNReal.toReal_ofReal (ac _),
    Fin.prod_univ_three, mul_assoc]

private lemma ag (t : Fin 3 → ℚ) :
    statistic (k:=1) (fun i => (t i:ℝ)) = bm (t 0) (t 1) (t 2) := by
  simp [statistic, bm, Fin.prod_univ_three]

private lemma ap (i : Fin 2) : ((bh i:ℚ):ℝ) = signReal i := by
  fin_cases i <;> norm_num [bh, signReal]

private lemma aj : original 1 bi (fun i => (bo i:ℝ)) =
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (bn i:ℝ)*(bn j:ℝ)*(bn k:ℝ) *
      bm (bo i) (bo j) (bo k) := by
  unfold original
  rw [aa]
  simp [ag]

private lemma ar : symmetrized 1 bi (fun i => (bo i:ℝ)) =
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (bn i:ℝ)*(bn j:ℝ)*(bn k:ℝ) *
        bm (bh a*bo i) (bh b*bo j) (bh c*bo k))/8 := by
  have hstat (b : Fin 3 → Fin 2) (w : Fin 3 → Fin 3) :
      statistic (k:=1) (fun i => signReal (b i) * (bo (w i):ℝ)) =
      bm (bh (b 0)*bo (w 0)) (bh (b 1)*bo (w 1)) (bh (b 2)*bo (w 2)) := by
    simpa [ap] using ag (fun i => bh (b i)*bo (w i))
  have hsum (b : Fin 3 → Fin 2) := aa
    (fun w : Fin 3 → Fin 3 => statistic (k:=1) (fun i => signReal (b i)*(bo (w i):ℝ)))
  change (∑ b : Fin 3 → Fin 2, ∫ w : Fin 3 → Fin 3,
    statistic (k:=1) (fun i => signReal (b i)*(bo (w i):ℝ)) ∂Measure.pi (fun _ : Fin 3 => bi))
    / (2:ℝ)^3 = _
  simp_rw [hsum]
  rw [aq]
  simp only [hstat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end OMA.S_mo_357953

open OMA.S_mo_357953 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357953.main) := by
  intro h
  have hh := h 1 (Fin 3) bi (fun i => (bo i:ℝ)) (measurable_of_finite _)
      (Filter.Eventually.of_forall (fun i => by fin_cases i <;> norm_num [bo])) an
  rw [aj, ar] at hh
  exact (not_lt_of_ge hh) ah
