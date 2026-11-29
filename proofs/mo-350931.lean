import OMAStatements.S_mo_350931

/-!
A signed-area proof of the three-cell ribbon invariant for rectangles.
The edge labels are integer vectors. On tile boundaries a horizontal edge
has one of three cyclic labels, according to its diagonal, and a vertical
edge has label zero. Adjusting the labels on the two interior edges of each
tile makes each unit square close up. The signed areas of these squares
then bu over the rectangle. A straight tile contributes zero and
the two bends contribute opposite areas, so their count difference is fixed.

See I. Pak, Ribbon Tile Invariants, Theorem 1.4, and C. Moore and I. Pak,
Ribbon Tile Invariants from the Signed Area, Section 3.
-/

namespace OMA.S_mo_350931

abbrev cm := ℤ × ℤ

def cn (a b : cm) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Twice the oriented area of the quadrilateral traced by a closed cell. -/
def bx (bottom right top left : cm) : ℤ :=
  cn bottom right - cn left top

def bz (bottom right top left : cm) : cm := bottom + right - top - left

-- For a = r(s), b = r(s+1), c = r(s+2), we have c = -a-b.
-- Entries below are the counterclockwise edge vectors, with top/left
-- given in their positive (east/north) orientations.
theorem ae (a b : cm) :
    let c := -a-b
    bx a (b-a) b 0 + bx b (c-a) c (b-a) + bx c 0 a (c-a) = 0 := by
  simp [bx, cn]
  ring

theorem au (a : cm) : bx a 0 a 0 = 0 := by
  simp [bx, cn]

theorem an (a b : cm) :
    let c := -a-b
    bx a 0 a 0 + bx a (c-a) c 0 + bx c 0 a (c-a) = -2 * cn a b := by
  simp [bx, cn]
  ring

theorem al (a b : cm) :
    bx a (b-a) b 0 + bx b 0 a (b-a) + bx a 0 a 0 = 2 * cn a b := by
  simp [bx, cn]
  ring

def ce (n : ℕ) : cm :=
  if n % 3 = 0 then (1,0) else if n % 3 = 1 then (0,1) else (-1,-1)

theorem bg (n : ℕ) : ce (n+2) = -ce n - ce (n+1) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    norm_num [ce, h, show (n+1)%3 = (n%3+1)%3 by omega,
      show (n+2)%3 = (n%3+2)%3 by omega]

theorem bf (n : ℕ) : cn (ce n) (ce (n+1)) = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;>
    norm_num [ce, cn, h, show (n+1)%3 = (n%3+1)%3 by omega]

def cf : Placement → ℕ → ℕ → cm
  | (.horizontal, _, _), x, y => ce (x+y)
  | (.vertical, u, v), x, y =>
      if x = u ∧ (y = v+1 ∨ y = v+2) then ce (u+v) else ce (x+y)
  | (.leftDown, u, v), x, y =>
      if x = u ∧ y = v+1 then ce (u+v) else ce (x+y)
  | (.downLeft, u, v), x, y =>
      if x = u+1 ∧ y = v+1 then ce (u+v) else ce (x+y)

def cg : Placement → ℕ → ℕ → cm
  | (.horizontal, u, v), x, y =>
      if x = u+1 ∧ y = v then ce (u+v+1)-ce (u+v)
      else if x = u+2 ∧ y = v then ce (u+v+2)-ce (u+v) else 0
  | (.vertical, _, _), _, _ => 0
  | (.leftDown, u, v), x, y =>
      if x = u+1 ∧ y = v+1 then ce (u+v+2)-ce (u+v) else 0
  | (.downLeft, u, v), x, y =>
      if x = u+1 ∧ y = v then ce (u+v+1)-ce (u+v) else 0

def bo (p : Placement) (x y : ℕ) : Prop :=
  0 < y ∧ (x,y-1) ∈ cells p ∧ (x,y) ∈ cells p

def bp (p : Placement) (x y : ℕ) : Prop :=
  0 < x ∧ (x-1,y) ∈ cells p ∧ (x,y) ∈ cells p

theorem ao (p : Placement) (x y : ℕ) (h : ¬ bo p x y) :
    cf p x y = ce (x+y) := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [cf]
  all_goals split_ifs <;> try rfl
  all_goals exfalso; apply h; simp only [bo, cells, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; omega

theorem ap (p : Placement) (x y : ℕ) (h : ¬ bp p x y) :
    cg p x y = 0 := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [cg]
  all_goals split_ifs <;> try rfl
  all_goals exfalso; apply h; simp only [bp, cells, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; omega

theorem ar (n : ℕ) : ce (n+3) = ce n := by
  simp [ce]

theorem bl (p : Placement) (x y : ℕ) (hc : (x,y) ∈ cells p) :
    bz (cf p x y) (cg p (x+1) y)
      (cf p x (y+1)) (cg p x y) = 0 := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp only [cells, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hc
  all_goals rcases hc with h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩
  all_goals simp [cf, cg, bz, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  all_goals simp only [← Nat.add_assoc, ar]; abel

def cb : Shape → ℤ
  | .horizontal | .vertical => 0
  | .leftDown => -2
  | .downLeft => 2

def be (p : Placement) : ℤ := cb p.1

theorem bk (p : Placement) :
    ∑ z ∈ cells p, bx (cf p z.1 z.2) (cg p (z.1+1) z.2)
      (cf p z.1 (z.2+1)) (cg p z.1 z.2) = be p := by
  rcases p with ⟨s,u,v⟩
  cases s <;> simp [cells, cf, cg, be, cb, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  all_goals simp only [ar, bg, ← add_assoc]
  · exact ae (ce (u+v)) (ce (u+v+1))
  · simp [au]
  · simpa only [bf, mul_one] using
      an (ce (u+v)) (ce (u+v+1))
  · simpa only [bf, mul_one] using
      al (ce (u+v)) (ce (u+v+1))

namespace Glue

abbrev bn := ℕ → ℕ → ℤ × ℤ

noncomputable def ci (T : Finset Placement) (base : bn)
    (loc : Placement → bn) : bn :=
  fun x y => base x y + ∑ p ∈ T, (loc p x y - base x y)

lemma ca (T : Finset Placement) (base : bn)
    (loc : Placement → bn) {p : Placement} (hp : p ∈ T) (x y : ℕ)
    (ho : ∀ q ∈ T, q ≠ p → loc q x y = base x y) :
    ci T base loc x y = loc p x y := by
  classical
  unfold ci
  rw [Finset.sum_eq_single p]
  · abel
  · intro q hq hqp
    simp [ho q hq hqp]
  · exact fun h => (h hp).elim

lemma bi (T : Finset Placement) (base : bn)
    (loc : Placement → bn) (x y : ℕ)
    (ho : ∀ q ∈ T, loc q x y = base x y) :
    ci T base loc x y = base x y := by
  classical
  unfold ci
  have hz : (∑ q ∈ T, (loc q x y - base x y)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    simp only [ho q hq, sub_self]
  rw [hz, add_zero]

lemma aw {T : Finset Placement}
    (hd : (T : Set Placement).PairwiseDisjoint cells)
    {p q : Placement} (hp : p ∈ T) (hq : q ∈ T) (hqp : q ≠ p)
    {c : ℕ × ℕ} (hc : c ∈ cells p) : c ∉ cells q := by
  exact fun h => Finset.disjoint_left.mp (hd hp hq (Ne.symm hqp)) hc h

variable {T : Finset Placement} {H₀ V₀ : bn}
  {H V : Placement → bn}

lemma az (hd : (T : Set Placement).PairwiseDisjoint cells)
    (support : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    {p : Placement} (hp : p ∈ T) {x y : ℕ} (hc : (x,y) ∈ cells p) :
    ci T H₀ H x y = H p x y := by
  apply ca T H₀ H hp
  intro q hq hqp
  apply support q hq
  intro hi
  exact aw hd hp hq hqp hc hi.2.2

lemma bv (hd : (T : Set Placement).PairwiseDisjoint cells)
    (support : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    {p : Placement} (hp : p ∈ T) {x y : ℕ} (hc : (x,y) ∈ cells p) :
    ci T H₀ H x (y+1) = H p x (y+1) := by
  apply ca T H₀ H hp
  intro q hq hqp
  apply support q hq
  intro hi
  exact aw hd hp hq hqp hc (by simpa using hi.2.1)

lemma bj (hd : (T : Set Placement).PairwiseDisjoint cells)
    (support : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y)
    {p : Placement} (hp : p ∈ T) {x y : ℕ} (hc : (x,y) ∈ cells p) :
    ci T V₀ V x y = V p x y := by
  apply ca T V₀ V hp
  intro q hq hqp
  apply support q hq
  intro hi
  exact aw hd hp hq hqp hc hi.2.2

lemma bd (hd : (T : Set Placement).PairwiseDisjoint cells)
    (support : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y)
    {p : Placement} (hp : p ∈ T) {x y : ℕ} (hc : (x,y) ∈ cells p) :
    ci T V₀ V (x+1) y = V p (x+1) y := by
  apply ca T V₀ V hp
  intro q hq hqp
  apply support q hq
  intro hi
  exact aw hd hp hq hqp hc (by simpa using hi.2.1)

lemma ag
    (support : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    (x : ℕ) : ci T H₀ H x 0 = H₀ x 0 := by
  apply bi
  intro p hp
  exact support p hp x 0 (by simp [bo])

lemma av
    (support : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y)
    (y : ℕ) : ci T V₀ V 0 y = V₀ 0 y := by
  apply bi
  intro p hp
  exact support p hp 0 y (by simp [bp])

lemma ac {w h : ℕ} (ht : Tiles w h T)
    {p : Placement} (hp : p ∈ T) {c : ℕ × ℕ} (hc : c ∈ cells p) :
    c ∈ rectangle w h := by
  rw [← ht.1]
  exact Finset.mem_biUnion.mpr ⟨p,hp,hc⟩

lemma bb {w h : ℕ} (ht : Tiles w h T)
    (support : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    (x : ℕ) : ci T H₀ H x h = H₀ x h := by
  apply bi
  intro p hp
  apply support p hp
  intro hi
  have hh := ac ht hp hi.2.2
  simp [rectangle] at hh

lemma aq {w h : ℕ} (ht : Tiles w h T)
    (support : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y)
    (y : ℕ) : ci T V₀ V w y = V₀ w y := by
  apply bi
  intro p hp
  apply support p hp
  intro hi
  have hh := ac ht hp hi.2.2
  simp [rectangle] at hh

/-- Any functional of the four edge values, in bottom/right/top/left order. -/
def bs (A : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → ℤ)
    (H V : bn) (c : ℕ × ℕ) : ℤ :=
  A (H c.1 c.2) (V (c.1+1) c.2) (H c.1 (c.2+1)) (V c.1 c.2)

lemma ah
    (A : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → ℤ)
    (hd : (T : Set Placement).PairwiseDisjoint cells)
    (hs : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    (vs : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y)
    {p : Placement} (hp : p ∈ T) {c : ℕ × ℕ} (hc : c ∈ cells p) :
    bs A (ci T H₀ H) (ci T V₀ V) c = bs A (H p) (V p) c := by
  unfold bs
  rw [az hd hs hp hc, bd hd vs hp hc,
    bv hd hs hp hc, bj hd vs hp hc]

lemma ay {w h : ℕ} (ht : Tiles w h T)
    (A : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → ℤ)
    (hs : ∀ p ∈ T, ∀ x y, ¬ bo p x y → H p x y = H₀ x y)
    (vs : ∀ p ∈ T, ∀ x y, ¬ bp p x y → V p x y = V₀ x y) :
    (∑ p ∈ T, ∑ c ∈ cells p, bs A (H p) (V p) c) =
      ∑ c ∈ rectangle w h, bs A (ci T H₀ H) (ci T V₀ V) c := by
  classical
  rw [← ht.1, Finset.sum_biUnion ht.2]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro c hc
  exact (ah A ht.2 hs vs hp hc).symm

end Glue
namespace Stokes

abbrev ch := Glue.bn

/-- Integrate east along the bottom, then north in the destination column. -/
def bt (H V : ch) (x y : ℕ) : ℤ × ℤ :=
  (∑ i ∈ Finset.range x, H i 0) + ∑ j ∈ Finset.range y, V x j

def cl (w h : ℕ) (H V : ch) : Prop :=
  ∀ x < w, ∀ y < h, H x y + V (x+1) y = V x y + H x (y+1)

theorem ba (H V : ch) (x y : ℕ) :
    bt H V x (y+1) = bt H V x y + V x y := by
  simp [bt, Finset.sum_range_succ, add_assoc]

theorem ai {H V : ch} {w h : ℕ} (flat : cl w h H V)
    {x : ℕ} (hx : x < w) {y : ℕ} (hy : y ≤ h) :
    bt H V (x+1) y = bt H V x y + H x y := by
  induction y with
  | zero => simp [bt, Finset.sum_range_succ]
  | succ y ih =>
    rw [ba, ba, ih (by omega), add_assoc, flat x hx y (by omega), add_assoc]

def am (H V : ch) (x y : ℕ) : ℤ :=
  cn (H x y) (V (x+1) y) - cn (V x y) (H x (y+1))

def cj (H V : ch) (x y : ℕ) := cn (bt H V x y) (H x y)
def ck (H V : ch) (x y : ℕ) := cn (bt H V x y) (V x y)

theorem bq {H V : ch} {w h x y : ℕ} (flat : cl w h H V) (hx : x < w) (hy : y < h) :
    am H V x y = (ck H V (x+1) y - ck H V x y)
        - (cj H V x (y+1) - cj H V x y) := by
  have e := flat x hx y hy
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  dsimp at e₁ e₂
  unfold am cj ck
  rw [ai flat hx (by omega), ba]
  simp only [cn, Prod.fst_add, Prod.snd_add]
  linear_combination (bt H V x y).2 * e₁ - (bt H V x y).1 * e₂

private theorem bu (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Summing cell areas cancels each internal edge with its opposite orientation. -/
theorem ad {H V : ch} {w h : ℕ} (flat : cl w h H V) :
    ∑ c ∈ rectangle w h, am H V c.1 c.2 =
      (∑ y ∈ Finset.range h, (ck H V w y - ck H V 0 y)) -
      ∑ x ∈ Finset.range w, (cj H V x h - cj H V x 0) := by
  rw [rectangle, Finset.sum_product]
  calc
    _ = ∑ x ∈ Finset.range w, ∑ y ∈ Finset.range h,
          ((ck H V (x+1) y - ck H V x y) -
          (cj H V x (y+1) - cj H V x y)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_congr rfl fun y hy =>
        bq flat (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
    _ = (∑ x ∈ Finset.range w, ∑ y ∈ Finset.range h,
              (ck H V (x+1) y - ck H V x y)) -
          ∑ x ∈ Finset.range w, ∑ y ∈ Finset.range h,
              (cj H V x (y+1) - cj H V x y) := by
      simp only [Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun y _ => bu (fun x => ck H V x y) w
      · exact Finset.sum_congr rfl fun x _ => bu (cj H V x) h

private theorem ax {H V : ch} {w h : ℕ} (B : ch) (flat : cl w h H V)
    (top : ∀ x, H x h = B x h) (left : ∀ y, V 0 y = 0) {x : ℕ} (hx : x ≤ w) :
    bt H V x h = ∑ i ∈ Finset.range x, B i h := by
  induction x with
  | zero => simp [bt, left]
  | succ x ih =>
    rw [ai flat (by omega) le_rfl, ih (by omega), top, Finset.sum_range_succ]

private theorem aj {H V : ch} {w h : ℕ} (B : ch) (flat : cl w h H V)
    (hb : ∀ x, H x 0 = B x 0) (ht : ∀ x, H x h = B x h)
    (vl : ∀ y, V 0 y = 0) (vr : ∀ y, V w y = 0) :
    ∑ c ∈ rectangle w h, am H V c.1 c.2 =
    -(∑ x ∈ Finset.range w,
      (cn (∑ i ∈ Finset.range x, B i h) (B x h) -
       cn (∑ i ∈ Finset.range x, B i 0) (B x 0))) := by
  rw [ad flat]
  simp only [ck, vr, vl, cn, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_self,
    Finset.sum_const_zero, zero_sub, neg_inj]
  apply Finset.sum_congr rfl
  intro x hx
  unfold cj
  rw [ax B flat ht vl (Finset.mem_range.mp hx).le, ht, hb]
  simp [bt, hb, cn]

theorem ab {w h : ℕ} {H V H' V' : ch} (B : ch)
    (flat : cl w h H V) (flat' : cl w h H' V')
    (hb : ∀ x, H x 0 = B x 0) (ht : ∀ x, H x h = B x h)
    (vl : ∀ y, V 0 y = 0) (vr : ∀ y, V w y = 0)
    (hb' : ∀ x, H' x 0 = B x 0) (ht' : ∀ x, H' x h = B x h)
    (vl' : ∀ y, V' 0 y = 0) (vr' : ∀ y, V' w y = 0) :
    (∑ c ∈ rectangle w h, am H V c.1 c.2) =
      ∑ c ∈ rectangle w h, am H' V' c.1 c.2 := by
  rw [aj B flat hb ht vl vr, aj B flat' hb' ht' vl' vr']

end Stokes
namespace Assemble

noncomputable def cc (T : Finset Placement) : Glue.bn :=
  Glue.ci T (fun x y => ce (x+y)) cf
noncomputable def cd (T : Finset Placement) : Glue.bn :=
  Glue.ci T (fun _ _ => 0) cg

lemma br (T : Finset Placement) :
    ∀ p ∈ T, ∀ x y, ¬ bo p x y → cf p x y = ce (x+y) :=
  fun p _ x y h => ao p x y h
lemma bw (T : Finset Placement) :
    ∀ p ∈ T, ∀ x y, ¬ bp p x y → cg p x y = 0 :=
  fun p _ x y h => ap p x y h

lemma bc {w h : ℕ} {T : Finset Placement} (ht : Tiles w h T) :
    Stokes.cl w h (cc T) (cd T) := by
  intro x hx y hy
  have hc : (x,y) ∈ T.biUnion cells := by
    rw [ht.1]
    simp [rectangle, hx, hy]
  obtain ⟨p,hp,hc⟩ := Finset.mem_biUnion.mp hc
  dsimp [cc, cd]
  rw [Glue.az ht.2 (br T) hp hc,
    Glue.bd ht.2 (bw T) hp hc,
    Glue.bj ht.2 (bw T) hp hc,
    Glue.bv ht.2 (br T) hp hc]
  have e := bl p x y hc
  dsimp [bz] at e
  have e := sub_eq_zero.mp e
  simpa [add_comm] using sub_eq_iff_eq_add.mp e

lemma bm {w h : ℕ} {T : Finset Placement} (ht : Tiles w h T) :
    (∑ p ∈ T, be p) =
      ∑ c ∈ rectangle w h, Stokes.am (cc T) (cd T) c.1 c.2 := by
  calc
    _ = ∑ p ∈ T, ∑ c ∈ cells p, Glue.bs bx (cf p) (cg p) c :=
      Finset.sum_congr rfl fun p _ => (bk p).symm
    _ = _ := Glue.ay ht bx (br T) (bw T)

lemma af {w h : ℕ} {T U : Finset Placement}
    (ht : Tiles w h T) (hu : Tiles w h U) :
    (∑ p ∈ T, be p) = ∑ p ∈ U, be p := by
  rw [bm ht, bm hu]
  exact Stokes.ab (fun x y => ce (x+y))
    (bc ht) (bc hu)
    (Glue.ag (br T)) (Glue.bb ht (br T))
    (Glue.av (bw T)) (Glue.aq ht (bw T))
    (Glue.ag (br U)) (Glue.bb hu (br U))
    (Glue.av (bw U)) (Glue.aq hu (bw U))

end Assemble

def bh (s : Shape) (T : Finset Placement) : ℕ :=
  (T.filter (fun p => p.1 = s)).card

theorem ak (T : Finset Placement) :
    lCount T = bh .leftDown T + bh .downLeft T ∧
    ∑ p ∈ T, be p =
      2 * ((bh .downLeft T : ℤ) - (bh .leftDown T : ℤ)) := by
  induction T using Finset.induction_on with
  | empty => simp [bh, lCount]
  | @insert p T h ih =>
    obtain ⟨s, x, y⟩ := p
    obtain ⟨hcount, hsum⟩ := ih
    unfold bh lCount at *
    simp only [be, cb] at hsum
    cases s <;> simp [Finset.filter_insert, Finset.sum_insert, be, cb,
      h, hcount, hsum] <;> omega

/-- Pak's signed orientation count for two tilings of the same rectangle. -/
theorem aa {w h : ℕ} {T U : Finset Placement}
    (ht : Tiles w h T) (hu : Tiles w h U) :
    (bh .downLeft T : ℤ) - bh .leftDown T =
      (bh .downLeft U : ℤ) - bh .leftDown U := by
  have e := Assemble.af ht hu
  rw [(ak T).2, (ak U).2] at e
  omega

end OMA.S_mo_350931

open OMA.S_mo_350931 in
theorem OMA.solution : type_of% @OMA.S_mo_350931.main := by
  rintro w h _ _ ⟨T, ht, he⟩ U hu
  have e := aa ht hu
  rw [(ak T).1, Nat.even_iff] at he
  rw [(ak U).1, Nat.even_iff]
  omega
