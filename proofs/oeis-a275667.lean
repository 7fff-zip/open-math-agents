import OMAStatements.S_oeis_a275667
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OpenMath.A275667

open OMA.S_oeis_a275667

noncomputable section

private def ch : Point →+ Point where
  toFun p := (2 * p.1, 2 * p.2)
  map_zero' := by decide
  map_add' p q := by ext <;> simp [mul_add]

private theorem ak : Function.Injective ch := by
  intro p q h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change 2 * p.1 = 2 * q.1 at hx
    omega
  · have hy := congrArg Prod.snd h
    change 2 * p.2 = 2 * q.2 at hy
    omega

private def co : Config →+* Config :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) ch

private theorem aq (p : Config) : co p = p ^ 2 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single p c =>
    have hc : c * c = c := by
      have h0 : (0 : ZMod 2) * 0 = 0 := zero_mul _
      have h1 : (1 : ZMod 2) * 1 = 1 := one_mul _
      fin_cases c <;> first | exact h0 | exact h1
    rw [pow_two, AddMonoidAlgebra.single_mul_single, hc]
    change AddMonoidAlgebra.mapDomain ch (AddMonoidAlgebra.single p c) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    ext <;> simp [ch, two_mul]
  | add p q hp hq =>
    have h₂ : (2 : Config) = 0 := by
      let i : ZMod 2 →+* Config := AddMonoidAlgebra.singleZeroRingHom
      calc
        (2 : Config) = i 2 := (map_ofNat i 2).symm
        _ = i 0 := congrArg i (show (2 : ZMod 2) = 0 by decide)
        _ = 0 := map_zero i
    rw [map_add, hp, hq]
    calc
      p ^ 2 + q ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q := by simp [h₂]
      _ = (p + q) ^ 2 := by ring

private theorem bm (p : Config) :
    (co p).coeff.support = p.coeff.support.image ch :=
  Finsupp.mapDomain_support_of_injective ak p.coeff

private theorem ad (p : Config) (v : Point) :
    (monomial v * co p).coeff.support = (p.coeff.support.image ch).image (v + ·) := by
  rw [monomial, AddMonoidAlgebra.support_coeff_single_mul_eq_image _ (fun _ => by rw [one_mul]) (.all v),
    bm]

private theorem am (p : Config) (v : Point) :
    (monomial v * co p).coeff.support.card = p.coeff.support.card := by
  rw [ad, Finset.card_image_of_injective _ (add_right_injective v),
    Finset.card_image_of_injective _ ak]

private theorem aa (p : Config) (v w : Point)
    (h : (v.1 % 2, v.2 % 2) ≠ (w.1 % 2, w.2 % 2)) :
    Disjoint (monomial v * co p).coeff.support (monomial w * co p).coeff.support := by
  rw [ad, ad, Finset.disjoint_left]
  intro r hr hs
  rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hs with ⟨b, hb, hab⟩
  rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
  apply h
  have hx := congrArg Prod.fst hab
  have hy := congrArg Prod.snd hab
  change w.1 + 2 * y.1 = v.1 + 2 * x.1 at hx
  change w.2 + 2 * y.2 = v.2 + 2 * x.2 at hy
  exact Prod.ext (by omega) (by omega)

private theorem ah (p : Config) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (stencil s * p ^ 2).coeff.support.card = 3 * p.coeff.support.card := by
  rw [← aq, stencil, add_mul, add_mul]
  have h01 : ((0 : ℤ) % 2, (0 : ℤ) % 2) ≠ (s % 2, 0 % 2) := by
    rcases hs with rfl | rfl <;> decide
  have h02 : ((0 : ℤ) % 2, (0 : ℤ) % 2) ≠ (0 % 2, s % 2) := by
    rcases hs with rfl | rfl <;> decide
  have h12 : (s % 2, (0 : ℤ) % 2) ≠ (0 % 2, s % 2) := by
    rcases hs with rfl | rfl <;> decide
  have d01 := aa p (0, 0) (s, 0) h01
  have d02 := aa p (0, 0) (0, s) h02
  have d12 := aa p (s, 0) (0, s) h12
  simp only [AddMonoidAlgebra.coeff_add]
  have dUnion := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  have hFirst := Finsupp.support_add_eq d01
  have dLast : Disjoint
      ((monomial (0, 0) * co p).coeff + (monomial (s, 0) * co p).coeff).support
      (monomial (0, s) * co p).coeff.support := hFirst.symm ▸ dUnion
  rw [Finsupp.support_add_eq dLast, hFirst, Finset.card_union_of_disjoint dUnion,
    Finset.card_union_of_disjoint d01, am, am, am]
  omega

private def ck : Config := stencil 1 * stencil (-1)

private theorem bc (n : ℕ) : generation (2 * n) = ck ^ n := by
  induction n with
  | zero => simp [generation]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [generation, generation, if_neg (by omega), if_pos (by omega), ih, pow_succ]
    unfold ck
    ring

private theorem bg (n : ℕ) :
    generation (2 * n + 1) = stencil 1 * ck ^ n := by
  rw [generation, if_pos (by omega), bc]

theorem cg : population 0 = 1 ∧ ∀ n : ℕ, population (2 * n + 1) = 3 * population n := by
  constructor
  · simp [population, generation]
  intro n
  rcases (show ∃ k, n = 2 * k ∨ n = 2 * k + 1 from ⟨n / 2, by omega⟩) with
    ⟨k, rfl | rfl⟩
  · have hshape : generation (2 * (2 * k) + 1) = stencil 1 * generation (2 * k) ^ 2 := by
      rw [bg, bc, show 2 * k = k * 2 by omega, pow_mul]
    simpa only [population, hshape] using ah (generation (2 * k)) 1 (Or.inl rfl)
  · have hshape : generation (2 * (2 * k + 1) + 1) = stencil (-1) * generation (2 * k + 1) ^ 2 := by
      rw [bg (2 * k + 1), bg k, pow_succ,
        show 2 * k = k * 2 by omega, pow_mul, mul_pow]
      unfold ck
      ring
    simpa only [population, hshape] using ah (generation (2 * k + 1)) (-1) (Or.inr rfl)


private def bu (k : ℤ) (v : Point) : Point := (v.1 % k, v.2 % k)

private def cb (wide : Bool) : ℤ := if wide then 4 else 2

private def cm (wide : Bool) : Config →+* Config :=
  if wide then co.comp co else co

private def cd (q : Config) : Finset Point := q.coeff.support

private def cl (q : Config) : ℕ := (cd q).card

private abbrev cp := Point × Option Point

private def aj (p : Config) (dir : Option Point) : Config :=
  match dir with
  | none => p
  | some d => p + monomial d * p

private def bv (wide : Bool) (p : Config) (b : cp) : Config :=
  monomial b.1 * cm wide (aj p b.2)

private theorem ab (wide : Bool) (p : Config) (v : Point) :
    cd (monomial v * cm wide p) =
      (cd p).image (fun q => v + (cb wide * q.1, cb wide * q.2)) := by
  rw [cd, monomial, AddMonoidAlgebra.support_coeff_single_mul_eq_image _ (fun _ => by rw [one_mul]) (.all v)]
  cases wide
  · simp [cm, cb, bm, cd, Finset.image_image, ch, Function.comp_def]
  · change ((co (co p)).coeff.support).image (v + ·) = _
    simp [bm, Finset.image_image, cd, ch, cb, Function.comp_def]
    congr 1
    funext q
    exact congrArg (v + ·) (Prod.ext (by omega) (by omega))

private theorem bn (wide : Bool) (p : Config) (b : cp) {q : Point}
    (hq : q ∈ cd (bv wide p b)) :
    bu (cb wide) q = bu (cb wide) b.1 := by
  unfold bv at hq
  rw [ab] at hq
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
  cases wide <;> apply Prod.ext <;> simp [bu, cb, Int.add_emod]

private theorem cc (wide : Bool) (p : Config) (b : cp) :
    cl (bv wide p b) = cl (aj p b.2) := by
  rw [cl, bv, ab]
  apply Finset.card_image_of_injective
  intro q r h
  have h' := add_left_cancel h
  have hx := congrArg Prod.fst h'
  have hy := congrArg Prod.snd h'
  cases wide <;> simp only [cb, Bool.false_eq_true, if_false, if_true] at hx hy
  all_goals exact Prod.ext (by omega) (by omega)

private theorem an (p q : Config) :
    cd (p + q) ⊆ cd p ∪ cd q := by
  change (p + q).coeff.support ⊆ _
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.support_add

private theorem bw (p q : Config) (h : Disjoint (cd p) (cd q)) :
    cl (p + q) = cl p + cl q := by
  change (p+q).coeff.support.card = _
  change Disjoint p.coeff.support q.coeff.support at h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.support_add_eq h, Finset.card_union_of_disjoint h]
  rfl

private theorem br (wide : Bool) (p : Config) (L : List cp) {q : Point}
    (hq : q ∈ cd ((L.map (bv wide p)).sum)) :
    ∃ b ∈ L, q ∈ cd (bv wide p b) := by
  induction L with
  | nil => simp [cd] at hq
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons] at hq
    rcases Finset.mem_union.mp (an _ _ hq) with hb | hs
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨b', hL, ht⟩ := ih hs
      exact ⟨b', List.mem_cons_of_mem _ hL, ht⟩

private theorem bk (wide : Bool) (p : Config) (L : List cp)
    (distinct : L.Pairwise (fun b c => bu (cb wide) b.1 ≠
      bu (cb wide) c.1)) :
    cl ((L.map (bv wide p)).sum) =
      (L.map (fun b => cl (aj p b.2))).sum := by
  induction L with
  | nil => simp [cl, cd]
  | cons b L ih =>
    rw [List.pairwise_cons] at distinct
    simp only [List.map_cons, List.sum_cons]
    have disj : Disjoint (cd (bv wide p b))
        (cd ((L.map (bv wide p)).sum)) := by
      rw [Finset.disjoint_left]
      intro q hq hqL
      obtain ⟨c, hc, hqc⟩ := br wide p L hqL
      exact distinct.1 c hc ((bn wide p b hq).symm.trans (bn wide p c hqc))
    rw [bw _ _ disj, cc, ih distinct.2]

private theorem bt (v w : Point) : monomial v * monomial w = monomial (v+w) := by
  simp [monomial, AddMonoidAlgebra.single_mul_single]

private theorem ba (v : Point) : co (monomial v) = monomial (2*v.1,2*v.2) := by
  change AddMonoidAlgebra.mapDomain ch (AddMonoidAlgebra.single v 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem ar (wide : Bool) (v : Point) :
    cm wide (monomial v) = monomial (cb wide * v.1, cb wide * v.2) := by
  cases wide
  · exact ba v
  · change co (co (monomial v)) = _
    rw [ba, ba]
    simp only [cb, if_true]
    exact congrArg monomial (Prod.ext (by omega) (by omega))

private theorem ce (p : Config) : p + p = 0 := by
  let i : ZMod 2 →+* Config := AddMonoidAlgebra.singleZeroRingHom
  have twoZero : (2 : Config) = 0 := by
    calc
      (2 : Config) = i 2 := (map_ofNat i 2).symm
      _ = i 0 := congrArg i (show (2 : ZMod 2) = 0 by decide)
      _ = 0 := map_zero i
  rw [← two_mul, twoZero, zero_mul]

private def ax (wide : Bool) (b : cp) : Config :=
  match b.2 with
  | none => monomial b.1
  | some d => monomial b.1 + monomial (b.1 + (cb wide * d.1, cb wide * d.2))

private theorem bd (wide : Bool) (p : Config) (b : cp) :
    bv wide p b = ax wide b * cm wide p := by
  rcases b with ⟨v, _ | d⟩
  · rfl
  · simp only [bv, aj, ax, map_add, map_mul, mul_add, add_mul,
      ← mul_assoc, bt, ar]

private theorem bl (wide : Bool) (p : Config) (L : List cp) :
    ((L.map (bv wide p)).sum) = (L.map (ax wide)).sum * cm wide p := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, bd, ih, add_mul]

private def cn : List Point :=
  [(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)]

private def ca : List cp :=
  [((0,0), none), ((-1,0), some (1,0)), ((0,-1), some (0,1)), ((-1,1), some (1,-1))]

private def bj : List cp :=
  cn.map (fun v => (v, none))

/-- The sixteen residue classes of the surviving cn modulo four.
Each block is a singleton or a pair separated by four times its direction. -/
private def cf : List cp :=
  [((0,0), none), ((0,-3), none), ((0,-2), some (0,1)), ((0,3), none),
   ((-3,0), none), ((-3,1), some (1,-1)), ((-3,2), some (1,0)), ((-3,3), none),
   ((-2,0), some (1,0)), ((2,-3), some (0,1)), ((-2,2), some (1,-1)), ((-2,-1), some (0,1)),
   ((3,0), none), ((3,-3), none), ((-1,-2), some (1,0)), ((-1,3), some (1,-1))]

private theorem aw : ck = (cn.map monomial).sum := by
  simp only [ck, stencil, mul_add, add_mul, bt, cn,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num [Prod.mk_add_mk]
  calc
    _ = (monomial (0,0) + monomial (1,0) + monomial (-1,0) + monomial (0,1) + monomial (0,-1) +
      monomial (1,-1) + monomial (-1,1)) + (monomial (0,0) + monomial (0,0)) := by abel
    _ = _ := by rw [ce, add_zero]; abel

private theorem av : (ca.map (ax false)).sum = ck := by
  rw [aw]
  norm_num [ca, ax, cb, cn, Prod.mk_add_mk]
  abel

private theorem ag : (bj.map (ax true)).sum = ck := by
  rw [aw, bj, List.map_map]
  rfl


private def bs (wide : Bool) (b : cp) : List Point :=
  match b.2 with
  | none => [b.1]
  | some d => [b.1, b.1 + (cb wide * d.1, cb wide * d.2)]

private theorem ai (wide : Bool) (b : cp) :
    ax wide b = ((bs wide b).map monomial).sum := by
  rcases b with ⟨v, _ | d⟩ <;> simp [ax, bs]

private theorem ae (wide : Bool) (L : List cp) :
    (L.map (ax wide)).sum = ((L.flatMap (bs wide)).map monomial).sum := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, ai, List.flatMap_cons,
      List.map_append, List.sum_append]
    rw [ih]

private def bx (v : Point) : Point := (2*v.1, 2*v.2)

private def cj (L R : List Point) : List Point :=
  L.flatMap (fun v => R.map (v + ·))

private theorem bq (L : List Point) :
    co (L.map monomial).sum = ((L.map bx).map monomial).sum := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, ba, bx]

private theorem au (v : Point) (L : List Point) :
    monomial v * (L.map monomial).sum = ((L.map (v + ·)).map monomial).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, bt, ih]

private theorem ac (L R : List Point) :
    (L.map monomial).sum * (R.map monomial).sum = ((cj L R).map monomial).sum := by
  induction L with
  | nil => simp [cj]
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, au, ih, cj,
      List.flatMap_cons, List.map_append, List.sum_append]

/-- The cn produced twice in the product of the stencil with its co. -/
private def ap : List Point :=
  [(-2,1), (-1,-1), (-1,0), (-1,1), (-1,2), (0,-1), (0,1), (1,-2), (1,-1), (1,0), (1,1), (2,-1)]

private theorem bo (L : List Point) :
    ((L.flatMap (fun v => [v,v])).map monomial).sum = 0 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ce, ih]

private theorem az : (cf.map (ax true)).sum = ck ^ 3 := by
  have hc : ck ^ 3 = ck * co ck := by
    rw [aq]
    ring
  rw [hc, aw, bq, ac, ae]
  have h : (cj cn (cn.map bx)).Perm
      ((cf.flatMap (bs true)) ++ (ap.flatMap (fun v => [v,v]))) := by decide +kernel
  have hs := (h.map monomial).sum_eq
  simpa only [List.map_append, List.sum_append, bo, add_zero] using hs.symm

private def ci (t : ℕ) : ℕ := cl (ck ^ t)

private theorem bz (t : ℕ) : population (2*t) = ci t := by
  rw [population, bc]
  rfl

private theorem bi (q : Config) : cm false q = q ^ 2 :=
  aq q

private theorem bh (q : Config) : cm true q = q ^ 4 := by
  change co (co q) = _
  rw [aq (co q), aq q, ← pow_mul]

private theorem bb (t : ℕ) : ci (2*t) = ci t := by
  unfold ci cl cd
  rw [Nat.mul_comm 2 t, pow_mul, ← aq, bm,
    Finset.card_image_of_injective _ ak]

private theorem ao (q : Config) :
    cl (ck * cm false q) =
      cl q +
        cl (q + monomial (1,0) * q) +
        cl (q + monomial (0,1) * q) +
        cl (q + monomial (1,-1) * q) := by
  have h := bk false q ca (by decide)
  rw [bl, av] at h
  simp only [ca, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    aj] at h
  simpa only [Nat.add_assoc] using h

private theorem af (q : Config) :
    cl (ck * cm true q) = 7 * cl q := by
  have h := bk true q bj (by decide)
  rw [bl, ag] at h
  simp only [bj, cn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, aj] at h
  omega

private theorem ay (q : Config) :
    cl (ck ^ 3 * cm true q) =
      7 * cl q +
        3 * cl (q + monomial (1,0) * q) +
        3 * cl (q + monomial (0,1) * q) +
        3 * cl (q + monomial (1,-1) * q) := by
  have h := bk true q cf (by decide)
  rw [bl, az] at h
  simp only [cf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    aj] at h
  omega

private theorem be (t : ℕ) :
    ci (2*t+1) = cl (ck * cm false (ck ^ t)) := by
  unfold ci
  rw [bi, ← pow_mul, mul_comm 2 t, pow_succ, mul_comm]

private theorem al (t : ℕ) : ci (4*t+1) = 7 * ci t := by
  unfold ci
  rw [Nat.mul_comm 4 t, pow_succ, pow_mul, ← bh, mul_comm]
  exact af _

private theorem bp (t : ℕ) :
    ci (4*t+3) = 4 * ci t + 3 * ci (2*t+1) := by
  rw [be, ao]
  unfold ci
  rw [Nat.mul_comm 4 t, pow_add, pow_mul, ← bh, mul_comm, ay]
  omega

theorem bf :
    population 0 = 1 ∧
    (∀ t : ℕ, population (2 * t + 1) = 3 * population t) ∧
    (∀ t : ℕ, population (8 * t + 6) = 3 * population (4 * t + 2) + 4 * population (2 * t)) ∧
    (∀ t : ℕ, population (8 * t + 2) = 3 * population (4 * t) + 4 * population (2 * t)) ∧
    (∀ t : ℕ, population (4 * t) = population (2 * t)) := by
  refine ⟨cg.1, cg.2, ?_, ?_, ?_⟩
  · intro t
    rw [show 8*t+6 = 2*(4*t+3) by omega, show 4*t+2 = 2*(2*t+1) by omega,
      bz, bz, bz, bp]
    omega
  · intro t
    rw [show 8*t+2 = 2*(4*t+1) by omega, show 4*t = 2*(2*t) by omega,
      bz, bz, bz, show 2*(2*t)+1 = 4*t+1 by omega,
      al, bb]
    omega
  · intro t
    rw [show 4*t = 2*(2*t) by omega, bz, bz, bb]

end
end OpenMath.A275667

theorem OMA.solution : type_of% @OMA.S_oeis_a275667.main :=
  OpenMath.A275667.bf
