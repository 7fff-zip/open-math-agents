import FormalConjectures.ErdosProblems.«573»
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A bi to the triangle–four-cycle asymptotic

The construction is due to Will Howe, Grant Huffman, Jensen Kohlmeyer, and
Liam Kruer. The finite-field coordinate used for the label tests can be any
surjective linear functional to the prime field.

https://hexagonmath.org/2611.00749v1
-/

namespace OMA.Erdos573Proof

open Filter Asymptotics SimpleGraph
open scoped Topology

private theorem cf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G) :
    G.edgeFinset.card ≤ Erdos573.cycleExtremalNumber {3, 4} (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  let H := G.map e.toEmbedding
  have eh : G ≃g H := SimpleGraph.Iso.map e G
  have hf (k : ℕ) (hk : k ∈ ({3, 4} : Set ℕ)) : (cycleGraph k).Free H := by
    intro c
    exact h k hk ⟨eh.symm.toCopy.comp c.some⟩
  rw [eh.card_edgeFinset_eq]
  have hmem : H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin (Fintype.card V)) =>
      ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
  have hb := Finset.le_sup
    (f := fun H : SimpleGraph (Fin (Fintype.card V)) => H.edgeFinset.card) hmem
  simpa only [Erdos573.cycleExtremalNumber, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] using hb

private theorem az {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = (Real.sqrt x)^3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num

private theorem bs :
    (1 + (1 / 100000 : ℝ)) * (Real.sqrt ((1307 * 659 : ℝ) / 2))^3 <
      (428874 * 659 : ℝ) := by
  let r := Real.sqrt ((1307 * 659 : ℝ) / 2)
  have hr : r^2 = (1307 * 659 : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  change (1 + (1 / 100000 : ℝ)) * r^3 < (428874 * 659 : ℝ)
  have hsq : ((1 + (1 / 100000 : ℝ)) * r^3)^2 < (428874 * 659 : ℝ)^2 := by
    calc
      _ = (1 + (1 / 100000 : ℝ))^2 * (r^2)^3 := by ring
      _ < _ := by rw [hr]; norm_num
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq

/-- The exact finite construction only needs to supply an unbounded sequence of
scales with these vertex and edge bounds. -/
private theorem al (n t : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (ht : Tendsto t atTop atTop)
    (hsize : ∀ i, n i ≤ 1307 * 659 * (t i)^2)
    (hedge : ∀ i, 428875 * 659 * (t i)^3 - 658 * 659 * (t i)^2 ≤
      Erdos573.cycleExtremalNumber {3, 4} (n i)) :
    ¬ (type_of% @Erdos573.erdos_573) := by
  intro h
  have hnonzero : ∀ᶠ m : ℕ in atTop, ((m : ℝ)/2) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have hratio := (isEquivalent_iff_tendsto_one hnonzero).mp h
  have hub := (hratio.comp hn).eventually_lt_const (show (1 : ℝ) < 1 + 1/100000 by norm_num)
  obtain ⟨i,hi,hi₁,hi₂⟩ := (hub.and ((tendsto_atTop.mp ht 658).and (tendsto_atTop.mp hn 1))).exists
  change ((Erdos573.cycleExtremalNumber {3, 4} (n i) : ℝ) /
    ((n i : ℝ)/2) ^ (3 / 2 : ℝ)) < 1 + 1/100000 at hi
  have hmpos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  have htpos : (0 : ℝ) < t i := by exact_mod_cast (show 0 < t i by omega)
  have hdivpos : (0 : ℝ) < (n i : ℝ) / 2 := by positivity
  have hE := (div_lt_iff₀ (Real.rpow_pos_of_pos hdivpos _)).mp hi
  rw [az hdivpos.le] at hE
  have hprod : 658 * (t i)^2 ≤ (t i)^3 := by
    rw [show (t i)^3 = t i * (t i)^2 by ring]
    exact Nat.mul_le_mul_right ((t i)^2) hi₁
  have hlow : 428874 * 659 * (t i)^3 ≤ Erdos573.cycleExtremalNumber {3, 4} (n i) := by
    have h := hedge i
    exact (Nat.le_sub_of_add_le (by nlinarith)).trans h
  have hlowR : (428874 * 659 : ℝ) * (t i : ℝ)^3 ≤
      Erdos573.cycleExtremalNumber {3, 4} (n i) := by exact_mod_cast hlow
  have hsizeR : (n i : ℝ) ≤ (1307 * 659 : ℝ) * (t i : ℝ)^2 := by
    exact_mod_cast hsize i
  have hroot : Real.sqrt ((n i : ℝ)/2) ≤ Real.sqrt ((1307 * 659 : ℝ) / 2) * t i := by
    calc
      _ ≤ Real.sqrt (((1307 * 659 : ℝ) / 2) * (t i : ℝ)^2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq htpos.le]
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3
  rw [mul_pow] at hb
  have hupper := hE.trans_le (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [← mul_assoc] at hupper
  have bad := hlowR.trans hupper.le
  exact (not_le_of_gt bs) (le_of_mul_le_mul_right bad (by positivity))

private instance prime659 : Fact (Nat.Prime 659) := ⟨by norm_num⟩
private abbrev dz := ZMod 659

private def cq (i : Fin 7) : dz := (i.val + 1 : ℕ)

private def bp : Fin 47 → ℕ :=
  ![1, 14, 15, 24, 31, 41, 43, 44, 46, 47, 50, 53, 57, 63, 73, 80, 83, 85, 91,
    108, 118, 128, 136, 139, 145, 156, 173, 185, 190, 194, 196, 198, 207, 210,
    214, 223, 225, 232, 262, 274, 286, 296, 299, 302, 304, 323, 325]

private def co (j : Fin 47) : dz := (bp j : dz)

private def bb (j : Fin 47) (side : Bool) : dz :=
  if side then -co j else co j

set_option maxRecDepth 4096 in
private theorem ay (j : Fin 47) : 1 ≤ bp j ∧ bp j ≤ 325 := by
  revert j
  decide

private theorem bl (j : Fin 47) : (co j).val = bp j := by
  rw [co, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hj := (ay j).2
  omega

private theorem ao (j : Fin 47) : co j ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [bl,ZMod.val_zero] at he
  have hj := (ay j).1
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem bk (j : Fin 47) : co j ^ 94 = 1 := by
  revert j
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem ac : Function.Injective bp := by
  decide

private theorem ag : Function.Injective co := by
  intro i j h
  apply ac
  simpa only [bl] using congrArg ZMod.val h

private theorem ap (i j : Fin 47) : co i ≠ -co j := by
  intro h
  have hadd : co i + co j = 0 := (eq_neg_iff_add_eq_zero).mp h
  have hcast : (↑(bp i + bp j) : dz) = 0 := by
    simpa only [Nat.cast_add,co] using hadd
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt] at hv
  · have hi := (ay i).1
    omega
  · have hi := (ay i).2
    have hj := (ay j).2
    omega

private theorem aj (j : Fin 47) (b : Bool) : bb j b ^ 94 = 1 := by
  cases b
  · exact bk j
  · change (-co j)^94 = 1
    rw [Even.neg_pow (by decide : Even 94),bk]

private theorem ai {j k : Fin 47} {b c : Bool}
    (h : bb j b = bb k c) : j = k ∧ b = c := by
  cases b <;> cases c
  · exact ⟨ag h,rfl⟩
  · exact (ap j k h).elim
  · exact (ap k j h.symm).elim
  · exact ⟨ag (neg_injective h),rfl⟩

private theorem au (i : Fin 7) : cq i ≠ 0 := by
  revert i
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem av : Function.Injective (fun i => cq i ^ 94) := by
  decide

/-- The multiplicative labels distinguish all signed leaf parts and their seven fibers. -/
private theorem bc {j k : Fin 47} {b c : Bool} {u v : Fin 7}
    (h : bb j b * cq u = bb k c * cq v) :
    j = k ∧ b = c ∧ u = v := by
  have hp := congrArg (fun x : dz => x^94) h
  simp only [mul_pow,aj,one_mul] at hp
  have huv := av hp
  subst v
  obtain ⟨hj,hb⟩ := ai (mul_right_cancel₀ (au u) h)
  exact ⟨hj,hb,rfl⟩

private abbrev di (h : ℕ) := GaloisField 659 (h + 1)
private abbrev dv (h : ℕ) := Fin h → dz

private noncomputable def cd (h : ℕ) : di h ≃ₗ[dz] (Fin (h+1) → dz) :=
  (Module.finBasisOfFinrankEq dz (di h) (GaloisField.finrank 659 (by omega))).equivFun

private noncomputable def dx (h : ℕ) : di h →ₗ[dz] dz :=
  (LinearMap.proj 0).comp (cd h).toLinearMap

private noncomputable def dw (h : ℕ) (a : dz) (v : dv h) : di h :=
  (cd h).symm (Fin.cons a v)

private theorem cy (h : ℕ) (a : dz) (v : dv h) : dx h (dw h a v) = a := by
  change (cd h ((cd h).symm (Fin.cons a v))) 0 = a
  rw [LinearEquiv.apply_symm_apply]
  simp

private theorem df {h : ℕ} {a b : dz} {v w : dv h} (he : dw h a v = dw h b w) :
    a = b ∧ v = w := by
  have hc := (cd h).symm.injective he
  constructor
  · simpa only [Fin.cons_zero] using congrFun hc (0 : Fin (h+1))
  · funext i
    simpa only [Fin.cons_succ] using congrFun hc i.succ

private theorem bz {h : ℕ} {a : dz} {v : dv h} (ha : a ≠ 0) :
    dw h a v ≠ 0 := by
  intro hz
  apply ha
  rw [← cy h a v,hz,map_zero]

private noncomputable def cr (h : ℕ) : dz × dv h ≃ di h :=
  (Fin.consEquiv (fun _ : Fin (h+1) => dz)).trans (cd h).symm.toEquiv

private theorem cn (h : ℕ) (a : dz × dv h) : dx h (cr h a) = a.1 :=
  cy h a.1 a.2

private theorem cl (h : ℕ) : Nat.card (di h) = 659 ^ (h + 1) :=
  GaloisField.card 659 (h+1) (by omega)

private def dj (a : dz) : Prop := 1 ≤ a.val ∧ a.val ≤ 10

private instance (a : dz) : Decidable (dj a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem bm (u : Fin 7) : dj (cq u) := by
  revert u
  decide

private theorem bw : ¬ dj (0 : dz) := by decide

private abbrev du (h : ℕ) := {r : di h // r ≠ 0 ∧ ¬ dj (dx h r)}

private abbrev dt := Fin 47 × Bool
private abbrev ds (h : ℕ) := dt × Fin 7 × dv h
private abbrev dl (h : ℕ) := (du h × di h) ⊕ (ds h × di h)

private theorem ab (i : Fin 47) (b : Bool) : bb i b ≠ 0 := by
  rcases b with _ | _
  · exact ao i
  · exact neg_ne_zero.mpr (ao i)

private theorem aa {i j : Fin 47} {b c : Bool}
    (hi : i = j) (hb : b ≠ c) :
    bb j c = -bb i b := by
  subst j
  cases b <;> cases c <;> simp_all [bb]

private noncomputable def cw {h : ℕ} (l : ds h) : di h :=
  dw h (cq l.2.1) l.2.2

private noncomputable def dn {h : ℕ} (l : ds h) : di h :=
  algebraMap dz (di h) (bb l.1.1 l.1.2)

private theorem bj {h : ℕ} (l : ds h) : dn l ≠ 0 :=
  (map_ne_zero (algebraMap dz (di h))).mpr (ab l.1.1 l.1.2)

private theorem bd {h : ℕ} {l m : ds h} (hi : l.1.1 = m.1.1) (hb : l.1.2 ≠ m.1.2) :
    dn m = -dn l := by
  simp only [dn,aa hi hb,map_neg]

private noncomputable def cv {h : ℕ} (l : ds h) : di h :=
  (dn l * cw l)⁻¹

private theorem bv {h : ℕ} (l : ds h) : cw l ≠ 0 :=
  bz (au l.2.1)

private theorem ax {h : ℕ} (l : ds h) : cv l ≠ 0 :=
  inv_ne_zero (mul_ne_zero (bj l) (bv l))

private theorem bu {h : ℕ} (l : ds h) : dj (dx h (cw l)) := by
  rw [cw,cy]
  exact bm _

private theorem bf {h : ℕ} (l : ds h) (x : di h) :
    dx h (dn l * x) = bb l.1.1 l.1.2 * dx h x := by
  rw [dn,← Algebra.smul_def,map_smul]
  rfl

private theorem bo {h : ℕ} : Function.Injective (@cv h) := by
  intro l m he
  have ht : dn l * cw l = dn m * cw m := inv_injective he
  have hmark := congrArg (dx h) ht
  simp only [bf,cw,cy] at hmark
  obtain ⟨hj,hb,hu⟩ := bc hmark
  have hf : dn l = dn m := by simp [dn,hj,hb]
  rw [← hf] at ht
  have hv := mul_left_cancel₀ (bj l) ht
  have htail := (df hv).2
  exact Prod.ext (Prod.ext hj hb) (Prod.ext hu htail)

private def dg {h : ℕ} (l m : ds h) : Prop :=
  l.1.1 = m.1.1 ∧ l.1.2 ≠ m.1.2

private theorem br {h : ℕ} {l m : ds h} (hm : dg l m) : dg m l :=
  ⟨hm.1.symm,Ne.symm hm.2⟩

private theorem bq {h : ℕ} {l m n : ds h}
    (hl : dg l m) (hr : dg m n) : l.1 = n.1 := by
  have hb : l.1.2 = n.1.2 := by
    revert hl hr
    unfold dg
    cases l.1.2 <;> cases m.1.2 <;> cases n.1.2 <;> simp
  exact Prod.ext (hl.1.trans hr.1) hb

private noncomputable def dq {h : ℕ} : dl h → dl h → Prop
  | .inl (r,x), .inr (l,y) => y = x + r.val⁻¹ * cv l
  | .inr (l,y), .inl (r,x) => y = x + r.val⁻¹ * cv l
  | .inr (l,y), .inr (m,z) => dg l m ∧
      dj (cq l.2.1 + cq m.2.1) ∧
      z = y + dn l * cv l * cv m
  | .inl _, .inl _ => False

private theorem ci {h : ℕ} : ∀ {v w : dl h}, dq v w → dq w v := by
  intro v w hadj
  rcases v with ⟨r,x⟩ | ⟨l,y⟩ <;> rcases w with ⟨s,z⟩ | ⟨m,z⟩
  · exact hadj
  · exact hadj
  · exact hadj
  · obtain ⟨ho,ha,he⟩ := hadj
    refine ⟨br ho,by simpa only [add_comm] using ha,?_⟩
    rw [bd ho.1 ho.2,he]
    ring

private noncomputable def dk (h : ℕ) : SimpleGraph (dl h) where
  Adj := dq
  symm := ⟨fun _ _ => ci⟩
  loopless := by
    constructor
    rintro (⟨r,x⟩ | ⟨l,y⟩) hv
    · exact hv
    · exact hv.1.2 rfl

private theorem ar {h : ℕ} (r : du h) (l m : ds h) (x y z : di h)
    (hxy : dq (.inl (r,x)) (.inr (l,y))) (hxz : dq (.inl (r,x)) (.inr (m,z)))
    (hyz : dq (.inr (l,y)) (.inr (m,z))) : False := by
  change y = x + r.val⁻¹ * cv l at hxy
  change z = x + r.val⁻¹ * cv m at hxz
  have ho := hyz.1
  have ha := hyz.2.1
  have he := hyz.2.2
  have hd : r.val⁻¹ * cv m - r.val⁻¹ * cv l =
      dn l * cv l * cv m := by linear_combination he + hxy - hxz
  have hcancel : r.val⁻¹ * ((cv l)⁻¹ - (cv m)⁻¹) = dn l := by
    calc
      _ = (r.val⁻¹ * cv m - r.val⁻¹ * cv l) *
          (cv l)⁻¹ * (cv m)⁻¹ := by
            field_simp [ax]
      _ = _ := by rw [hd]; field_simp [ax]
  simp only [cv,inv_inv,bd ho.1 ho.2] at hcancel
  have hone : r.val⁻¹ * (cw l + cw m) = 1 := by
    apply mul_left_cancel₀ (bj l)
    linear_combination hcancel
  have hr : r.val = cw l + cw m := by
    apply mul_left_cancel₀ (inv_ne_zero r.property.1)
    rw [inv_mul_cancel₀ r.property.1,hone]
  apply r.property.2
  simpa only [hr,map_add,cw,cy] using ha

private theorem bt {h : ℕ} {u v w : dl h}
    (huv : dq u v) (huw : dq u w) (hvw : dq v w) : False := by
  rcases u with ⟨r,x⟩ | ⟨l,x⟩ <;> rcases v with ⟨s,y⟩ | ⟨m,y⟩ <;>
    rcases w with ⟨t,z⟩ | ⟨n,z⟩
  · exact huv
  · exact huv
  · exact huw
  · exact ar r m n x y z huv huw hvw
  · exact hvw
  · exact ar s l n y x z huv hvw huw
  · exact ar t l m z x y huw hvw huv
  · have he := congrArg Prod.snd (bq huv.1 hvw.1)
    exact huw.1.2 he

private theorem am {F : Type*} [Field F] {a b x y u v z w : F}
    (hne : ¬ (a = b ∧ x = y))
    (hzu : z = x + a * u) (hzv : z = y + b * u)
    (hwu : w = x + a * v) (hwv : w = y + b * v) : u = v ∧ z = w := by
  have hab : a ≠ b := by
    intro he
    apply hne
    refine ⟨he,?_⟩
    rw [he] at hzu
    linear_combination hzv - hzu
  have hp : (a-b)*(u-v) = 0 := by linear_combination hzv - hzu + hwu - hwv
  have huv := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hab))
  subst v
  exact ⟨rfl,hzu.trans hwu.symm⟩

private theorem af {h : ℕ} {r s : du h} {x y : di h}
    (hne : (r,x) ≠ (s,y)) {v w : dl h}
    (h₁ : dq (.inl (r,x)) v) (h₂ : dq (.inl (s,y)) v)
    (h₃ : dq (.inl (r,x)) w) (h₄ : dq (.inl (s,y)) w) :
    v = w := by
  rcases v with ⟨t,z⟩ | ⟨l,z⟩
  · exact h₁.elim
  rcases w with ⟨t,w⟩ | ⟨m,w⟩
  · exact h₃.elim
  have hdiff : ¬ (r.val⁻¹ = s.val⁻¹ ∧ x = y) := by
    rintro ⟨hr,hxy⟩
    exact hne (Prod.ext (Subtype.ext (inv_injective hr)) hxy)
  obtain ⟨hs,hi⟩ := am hdiff h₁ h₂ h₃ h₄
  exact congrArg Sum.inr (Prod.ext (bo hs) hi)

private theorem bn {h : ℕ} {l m : ds h} (ho : dg l m) :
    -dn l * cv m = (cw m)⁻¹ := by
  rw [← bd ho.1 ho.2,cv,mul_inv_rev]
  field_simp [bj m]

private noncomputable def dp {h : ℕ} (l : ds h) :
    dl h → di h × di h
  | .inl (r,z) => (r.val⁻¹,z)
  | .inr (m,z) => (-dn l * cv m,z)

private theorem cg {h : ℕ} {l m : ds h} (he : l.1 = m.1) :
    dn l = dn m := by
  unfold dn
  rw [he]

private theorem da {h : ℕ} {l m : ds h} (hp : l.1 = m.1)
    {y : di h} {w : dl h} (ha : dq (.inr (m,y)) w) :
    (dp l w).2 = y + cv m * (-(dp l w).1) := by
  rcases w with ⟨r,z⟩ | ⟨s,z⟩
  · change y = z + r.val⁻¹ * cv m at ha
    change z = y + cv m * (-(r.val⁻¹))
    linear_combination -ha
  · have hz := ha.2.2
    change z = y + cv m * (-(-dn l * cv s))
    rw [cg hp]
    linear_combination hz

private theorem ah {h : ℕ} {l m : ds h} (ho : dg l m)
    (r : du h) (he : r.val⁻¹ = -dn l * cv m) : False := by
  rw [bn ho] at he
  have hr := inv_injective he
  exact r.property.2 (hr ▸ bu m)

private theorem cm {h : ℕ} {l : ds h} {x : di h} {v w : dl h}
    (hv : dq (.inr (l,x)) v) (hw : dq (.inr (l,x)) w)
    (he : dp l v = dp l w) : v = w := by
  have ht := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  rcases v with ⟨r,y⟩ | ⟨m,y⟩ <;> rcases w with ⟨s,z⟩ | ⟨n,z⟩
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext (inv_injective ht)) hy)
  · exact (ah hw.1 r ht).elim
  · exact (ah hv.1 s ht.symm).elim
  · change -dn l * cv m = -dn l * cv n at ht
    have hs := mul_left_cancel₀ (neg_ne_zero.mpr (bj l)) ht
    exact congrArg Sum.inr (Prod.ext (bo hs) hy)

private theorem ae {h : ℕ} {l m : ds h} (hp : l.1 = m.1)
    {x y : di h} (hne : (l,x) ≠ (m,y)) {v w : dl h}
    (h₁ : dq (.inr (l,x)) v) (h₂ : dq (.inr (m,y)) v)
    (h₃ : dq (.inr (l,x)) w) (h₄ : dq (.inr (m,y)) w) : v = w := by
  have hdiff : ¬ (cv l = cv m ∧ x = y) := by
    rintro ⟨hl,hx⟩
    exact hne (Prod.ext (bo hl) hx)
  obtain ⟨hf,hs⟩ := am hdiff (da rfl h₁) (da hp h₂)
    (da rfl h₃) (da hp h₄)
  exact cm h₁ h₃ (Prod.ext (neg_injective hf) hs)

private def dy {h : ℕ} : dl h → Option dt
  | .inl _ => none
  | .inr (l,_) => some l.1

private theorem ad {h : ℕ} {u w v z : dl h}
    (htag : dy u = dy w) (hne : u ≠ w)
    (huv : dq u v) (hwv : dq w v) (huz : dq u z) (hwz : dq w z) :
    v = z := by
  rcases u with ⟨r,x⟩ | ⟨l,x⟩ <;> rcases w with ⟨s,y⟩ | ⟨m,y⟩
  · exact af (fun he => hne (congrArg Sum.inl he)) huv hwv huz hwz
  · simp [dy] at htag
  · simp [dy] at htag
  · exact ae (Option.some.inj htag)
      (fun he => hne (congrArg Sum.inr he)) huv hwv huz hwz

private theorem bg {h : ℕ} {l : ds h} {y : di h}
    {v z : dl h} (hv : dq (.inr (l,y)) v) (hz : dq (.inr (l,y)) z)
    (hne : dy v ≠ none) (hne' : dy z ≠ none) : dy v = dy z := by
  rcases v with r | ⟨m,x⟩ <;> rcases z with s | ⟨n,w⟩
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne' rfl).elim
  · exact congrArg some (bq (br hv.1) hz.1)

private theorem cu {h : ℕ} {u v w z : dl h}
    (huv : dq u v) (hvw : dq v w) (hwz : dq w z) (hzu : dq z u) :
    dy u = dy w ∨ dy v = dy z := by
  rcases u with r | ⟨l,x⟩ <;> rcases w with s | ⟨m,y⟩
  · exact Or.inl rfl
  · right
    apply bg (ci hvw) hwz
    · rintro hv
      cases v with
      | inl => exact huv
      | inr a => rcases a with ⟨a,b⟩; simp [dy] at hv
    · rintro hz
      cases z with
      | inl => exact hzu
      | inr a => rcases a with ⟨a,b⟩; simp [dy] at hz
  · right
    apply bg huv (ci hzu)
    · rintro hv
      cases v with
      | inl => exact hvw
      | inr a => rcases a with ⟨a,b⟩; simp [dy] at hv
    · rintro hz
      cases z with
      | inl => exact hwz
      | inr a => rcases a with ⟨a,b⟩; simp [dy] at hz
  · rcases v with t | ⟨n,a⟩
    · rcases z with t' | ⟨n',b⟩
      · exact Or.inr rfl
      · exact Or.inl (congrArg some (bq (ci hzu).1 (ci hwz).1))
    · exact Or.inl (congrArg some (bq huv.1 hvw.1))

private theorem aq {h : ℕ} {u v w z : dl h}
    (huw : u ≠ w) (hvz : v ≠ z)
    (huv : dq u v) (hvw : dq v w) (hwz : dq w z) (hzu : dq z u) :
    False := by
  rcases cu huv hvw hwz hzu with htag | htag
  · exact hvz (ad htag huw huv (ci hvw) (ci hzu) hwz)
  · exact huw (ad htag hvz (ci huv) hzu hvw (ci hwz))

private theorem bx (h k : ℕ) (hk : k ∈ ({3,4} : Set ℕ)) :
    (cycleGraph k).Free (dk h) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl <;> rintro ⟨c⟩
  · exact bt
      (c.toHom.map_adj (show (cycleGraph 3).Adj 0 1 by decide))
      (c.toHom.map_adj (show (cycleGraph 3).Adj 0 2 by decide))
      (c.toHom.map_adj (show (cycleGraph 3).Adj 1 2 by decide))
  · exact aq
      (fun he => (show (0 : Fin 4) ≠ 2 by decide) (c.injective he))
      (fun he => (show (1 : Fin 4) ≠ 3 by decide) (c.injective he))
      (c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
      (c.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide))
      (c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))
      (c.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide))

private abbrev cs := {uv : Fin 7 × Fin 7 // dj (cq uv.1 + cq uv.2)}
private abbrev de (h : ℕ) := du h × ds h × di h
private abbrev dd (h : ℕ) := Fin 47 × cs × dv h × dv h × di h

private noncomputable def dh {h : ℕ} (r : du h) (l : ds h) (x : di h) :
    (dk h).edgeSet :=
  ⟨s(.inl (r,x), .inr (l,x + r.val⁻¹ * cv l)),rfl⟩

private noncomputable def cp {h : ℕ} (j : Fin 47) (uv : cs)
    (a b : dv h) (y : di h) : (dk h).edgeSet :=
  let l : ds h := ((j,false),uv.val.1,a)
  let m : ds h := ((j,true),uv.val.2,b)
  ⟨s(.inr (l,y), .inr (m,y + dn l * cv l * cv m)),
    ⟨⟨rfl,Bool.false_ne_true⟩,uv.property,rfl⟩⟩

private noncomputable def dm {h : ℕ} : de h ⊕ dd h → (dk h).edgeSet
  | .inl (r,l,x) => dh r l x
  | .inr (j,uv,a,b,y) => cp j uv a b y

private theorem cj {h : ℕ} : Function.Injective (@dm h) := by
  intro x y he
  have hh := congrArg Subtype.val he
  rcases x with ⟨r,l,x₀⟩ | ⟨i,p,a,b,x₀⟩ <;> rcases y with ⟨s,m,y₀⟩ | ⟨j,q,c,d,y₀⟩
  · simp only [dm,dh,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Prod.mk.injEq,false_and,or_false] at hh
    obtain ⟨⟨hr,hx⟩,hl,_⟩ := hh
    subst s; subst y₀; subst m
    rfl
  · simp [dm,dh,cp] at hh
  · simp [dm,dh,cp] at hh
  · simp only [dm,cp,Sym2.eq_iff,Sum.inr.injEq] at hh
    rcases hh with ⟨hpos,hneg⟩ | ⟨hswap,_⟩
    · have hi : i = j := congrArg (fun v : ds h × di h => v.1.1.1) hpos
      have hu : p.val.1 = q.val.1 := congrArg (fun v : ds h × di h => v.1.2.1) hpos
      have hv : p.val.2 = q.val.2 := congrArg (fun v : ds h × di h => v.1.2.1) hneg
      have ha : a = c := congrArg (fun v : ds h × di h => v.1.2.2) hpos
      have hb : b = d := congrArg (fun v : ds h × di h => v.1.2.2) hneg
      have hx : x₀ = y₀ := congrArg Prod.snd hpos
      have hp : p = q := Subtype.ext (Prod.ext hu hv)
      subst j; subst q; subst c; subst d; subst y₀
      rfl
    · exact (Bool.false_ne_true (congrArg (fun v : ds h × di h => v.1.1.2) hswap)).elim

private theorem ce {h : ℕ} : Function.Surjective (@dm h) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ v w =>
    change dq v w at he
    rcases v with ⟨r,x⟩ | ⟨l,y⟩ <;> rcases w with ⟨s,z⟩ | ⟨m,z⟩
    · exact he.elim
    · refine ⟨.inl (r,m,x),Subtype.ext ?_⟩
      have hz : z = x + r.val⁻¹ * cv m := he
      change _ = s(Sum.inl (r,x),Sum.inr (m,z))
      exact Sym2.eq_iff.mpr (Or.inl ⟨rfl,congrArg (fun v => Sum.inr (m,v)) hz.symm⟩)
    · refine ⟨.inl (s,l,z),Subtype.ext ?_⟩
      have hy : y = z + s.val⁻¹ * cv l := he
      change _ = s(Sum.inr (l,y),Sum.inl (s,z))
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,congrArg (fun v => Sum.inr (l,v)) hy.symm⟩)
    · rcases l with ⟨⟨i,b⟩,u,a⟩
      rcases m with ⟨⟨j,c⟩,v,d⟩
      have hij : i = j := he.1.1
      have hbc : b ≠ c := he.1.2
      subst j
      cases b <;> cases c
      · exact (hbc rfl).elim
      · refine ⟨.inr (i,⟨(u,v),he.2.1⟩,a,d,y),Subtype.ext ?_⟩
        have hz := he.2.2
        change _ = s(Sum.inr (((i,false),u,a),y),Sum.inr (((i,true),v,d),z))
        exact Sym2.eq_iff.mpr (Or.inl ⟨rfl,congrArg (fun w => Sum.inr (((i,true),v,d),w)) hz.symm⟩)
      · have hrev := ci he
        refine ⟨.inr (i,⟨(v,u),hrev.2.1⟩,d,a,z),Subtype.ext ?_⟩
        have hy := hrev.2.2
        change _ = s(Sum.inr (((i,true),u,a),y),Sum.inr (((i,false),v,d),z))
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,congrArg (fun w => Sum.inr (((i,true),u,a),w)) hy.symm⟩)
      · exact (hbc rfl).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem ca : Nat.card {a : dz // ¬ dj a} = 649 := by
  rw [Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 4096 in
private theorem aw : Nat.card cs = 39 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem dc (h : ℕ) : Nat.card (dv h) = 659 ^ h := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]

private theorem cz (h : ℕ) : Nat.card (du h) + 1 = 649 * 659 ^ h := by
  classical
  let R₀ := {r : di h // ¬ dj (dx h r)}
  let origin : R₀ := ⟨0,by simpa only [map_zero] using bw⟩
  let e : {a : dz // ¬ dj a} × dv h ≃ R₀ :=
    Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
      ((cr h).subtypeEquiv (fun a => by rw [cn]))
  let e' : {r : R₀ // r ≠ origin} ≃ du h :=
    (Equiv.subtypeEquivRight (fun r => show r ≠ origin ↔ r.val ≠ 0 by
      constructor
      · exact fun hr hz => hr (Subtype.ext hz)
      · exact fun hr hz => hr (congrArg Subtype.val hz))).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun r : di h => ¬ dj (dx h r))
        (fun r => r ≠ 0)).trans (Equiv.subtypeEquivRight (fun _ => and_comm)))
  calc
    _ = Nat.card (Option (du h)) := by
      letI : Fintype (du h) := Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card,Fintype.card_option]
    _ = Nat.card R₀ := Nat.card_congr ((Equiv.optionCongr e'.symm).trans (Equiv.optionSubtypeNe origin))
    _ = _ := by rw [← Nat.card_congr e,Nat.card_prod,dc,ca]

private def dr (h : ℕ) : ℕ := 659 ^ h

private theorem db (h : ℕ) : 0 < dr h := by
  unfold dr
  positivity

private theorem ba (h : ℕ) : Nat.card (di h) = 659 * dr h := by
  rw [cl,pow_succ,dr,mul_comm]

private theorem bh (h : ℕ) : Nat.card (dv h) = dr h := dc h

private theorem ct : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

private theorem cx (h : ℕ) : Nat.card (ds h) = 658 * dr h := by
  simp only [ds,dt,Nat.card_prod,Nat.card_fin,ct,bh]
  ring

private theorem ch (h : ℕ) :
    Nat.card (dl h) = Nat.card (du h) * (659 * dr h) +
      (658 * dr h) * (659 * dr h) := by
  change Nat.card ((du h × di h) ⊕ (ds h × di h)) = _
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,cx,ba]

private theorem cc (h : ℕ) : dr h ≤ Nat.card (dl h) := by
  have hz := db h
  rw [ch]
  have hm := Nat.mul_le_mul_left (658 * dr h) (show 1 ≤ 659 * dr h by omega)
  rw [mul_one] at hm
  omega

private theorem cb (h : ℕ) : Nat.card (dl h) ≤ 1307 * 659 * (dr h)^2 := by
  have hr : Nat.card (du h) + 1 = 649 * dr h := cz h
  have hc : Nat.card (dl h) + 659 * dr h = 1307 * 659 * (dr h)^2 := by
    rw [ch]
    calc
      _ = (Nat.card (du h) + 1) * (659 * dr h) +
          (658 * dr h) * (659 * dr h) := by ring
      _ = _ := by rw [hr]; ring
  omega

private theorem ck (h : ℕ) :
    Nat.card (dk h).edgeSet = 428875 * 659 * (dr h)^3 - 658 * 659 * (dr h)^2 := by
  have he := Nat.card_congr (Equiv.ofBijective (@dm h) ⟨cj,ce⟩)
  have hr : Nat.card (du h) + 1 = 649 * dr h := cz h
  have hc : Nat.card (dk h).edgeSet + 658 * 659 * (dr h)^2 = 428875 * 659 * (dr h)^3 := by
    rw [← he]
    simp only [de,dd,ds,dt,Nat.card_sum,Nat.card_prod,Nat.card_fin,ct,
      aw,bh,ba]
    calc
      _ = (Nat.card (du h) + 1) * (658 * dr h * (659 * dr h)) +
          47 * 39 * (dr h)^2 * (659 * dr h) := by ring
      _ = _ := by rw [hr]; ring
  omega

private theorem ak (h : ℕ) :
    428875 * 659 * (dr h)^3 - 658 * 659 * (dr h)^2 ≤
      Erdos573.cycleExtremalNumber {3,4} (Nat.card (dl h)) := by
  classical
  letI : Fintype (dl h) := Fintype.ofFinite (dl h)
  have hE := cf (dk h) (bx h)
  rwa [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
    ck, ← Nat.card_eq_fintype_card] at hE

theorem bi : ¬ (type_of% @Erdos573.erdos_573) := by
  have ht : Tendsto dr atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (659 : ℕ))
  have hn : Tendsto (fun h => Nat.card (dl h)) atTop atTop :=
    tendsto_atTop_mono cc ht
  exact al (fun h => Nat.card (dl h)) dr hn ht cb ak

end OMA.Erdos573Proof

theorem OMA.disproof : ¬ (type_of% @Erdos573.erdos_573) := OMA.Erdos573Proof.bi
