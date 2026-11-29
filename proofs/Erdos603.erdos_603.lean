import FormalConjectures.ErdosProblems.«603»

/-
The core of this file (namespace E603P) is adapted from the formalization of Erdős Problem 603
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos603.lean), credited there
to its informal and formal authors (informal proof prompted by Przemek Chojecki), via an
Erdős–Rado style partition argument. The cj to the formal-conjectures statement
(at the end of this file) is new.
-/

open Set Function Cardinal Ordinal

universe u

namespace E603P

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]
variable {κ : Type u}

noncomputable def cl (c : α → α → κ) : α → Set α :=
  WellFounded.fix wellFounded_lt fun x ih =>
    {y | ∃ _h : y < x, ∀ z ∈ ih y _h, c z y = c z x}

theorem bf (c : α → α → κ) {x y : α} :
    y ∈ cl c x ↔ ∃ _h : y < x, ∀ z ∈ cl c y, c z y = c z x := by
  rw [cl, WellFounded.fix_eq]
  rfl

theorem cd (c : α → α → κ) {x y : α} (h : y ∈ cl c x) : y < x :=
  (bf c).1 h |>.choose

theorem bj (c : α → α → κ) {x y : α} (hy : y ∈ cl c x)
    {z : α} (hz : z ∈ cl c y) : c z y = c z x :=
  (bf c).1 hy |>.choose_spec z hz

theorem bp (c : α → α → κ) {x y z : α}
    (hzy : z ∈ cl c y) (hyx : y ∈ cl c x) : z ∈ cl c x := by
  refine wellFounded_lt.induction x
    (C := fun x => ∀ {y z}, z ∈ cl c y → y ∈ cl c x → z ∈ cl c x)
    ?_ hzy hyx
  intro x ih y z hzy hyx
  rw [bf]
  refine ⟨(cd c hzy).trans (cd c hyx), ?_⟩
  intro w hwz
  have hwy : w ∈ cl c y := ih y (cd c hyx) hwz hzy
  calc
    c w z = c w y := bj c hzy hwz
    _ = c w x := bj c hyx hwy

theorem bo (c : α → α → κ) {x a b : α}
    (ha : a ∈ cl c x) (hb : b ∈ cl c x) (hab : a < b) :
    a ∈ cl c b := by
  refine wellFounded_lt.induction a
    (C := fun a => ∀ {x b}, a ∈ cl c x → b ∈ cl c x → a < b → a ∈ cl c b)
    ?_ ha hb hab
  intro a ih x b ha hb hab
  rw [bf]
  refine ⟨hab, ?_⟩
  intro z hza
  have hzx : z ∈ cl c x := bp c hza ha
  have hzb : z ∈ cl c b :=
    ih z (cd c hza) hzx hb ((cd c hza).trans hab)
  calc
    c z a = c z x := bj c ha hza
    _ = c z b := (bj c hb hzb).symm

theorem cc (c : α → α → κ) {x y : α} (hy : y ∈ cl c x) :
    cl c y = cl c x ∩ Set.Iio y := by
  ext z
  constructor
  · intro hz
    exact ⟨bp c hz hy, cd c hz⟩
  · rintro ⟨hzx, hzy⟩
    exact bo c hzx hy hzy

noncomputable def cm (c : α → α → κ) (x : α) : Ordinal :=
  Ordinal.type ((· < ·) : cl c x → cl c x → Prop)

def bn (c : α → α → κ) {x y : α} (hy : y ∈ cl c x) :
    ((· < ·) : cl c y → cl c y → Prop) ≃r
      ((· < ·) : Set.Iio (⟨y, hy⟩ : cl c x) →
        Set.Iio (⟨y, hy⟩ : cl c x) → Prop) where
  toFun z := ⟨⟨z, bp c z.property hy⟩, cd c z.property⟩
  invFun z := ⟨z.1.1, by rw [cc c hy]; exact ⟨z.1.2, z.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; rfl

theorem av (c : α → α → κ) {x y : α} (hy : y ∈ cl c x) :
    cm c y = Ordinal.typein ((· < ·) : cl c x → cl c x → Prop) ⟨y, hy⟩ := by
  rw [cm, (bn c hy).ordinalType_congr, Ordinal.type_Iio_lt]

noncomputable def bz (c : α → α → κ) (x : α) (i : Set.Iio (cm c x)) : α :=
  (Ordinal.enum ((· < ·) : cl c x → cl c x → Prop) i).1

theorem bd (c : α → α → κ) (x : α) (i : Set.Iio (cm c x)) :
    bz c x i ∈ cl c x :=
  (Ordinal.enum ((· < ·) : cl c x → cl c x → Prop) i).2

theorem az (c : α → α → κ) (x : α) (i : Set.Iio (cm c x)) :
    cm c (bz c x i) = i := by
  rw [av c (bd c x i)]
  exact Ordinal.typein_enum _ i.2

theorem bh (c : α → α → κ) (x : α)
    {i j : Set.Iio (cm c x)} (hij : i < j) :
    bz c x i < bz c x j := by
  exact (Ordinal.enum_lt_enum (r := ((· < ·) : cl c x → cl c x → Prop))).2 hij

theorem ai (c : α → α → κ) (x : α)
    {i j : Set.Iio (cm c x)} (hij : i < j) :
    bz c x i ∈ cl c (bz c x j) :=
  bo c (bd c x i) (bd c x j) (bh c x hij)

theorem ce (c : α → α → κ) {x y : α} (hy : y ∈ cl c x) :
    cm c y < cm c x := by
  rw [av c hy]
  exact Ordinal.typein_lt_type _ _

theorem ap (c : α → α → κ) {x a b : α}
    (ha : a ∈ cl c x) (hb : b ∈ cl c x) (hrank : cm c a = cm c b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hmem : a ∈ cl c b := bo c ha hb hab
    exact ((ce c hmem).ne hrank).elim
  · exact hab
  · have hmem : b ∈ cl c a := bo c hb ha hab
    exact ((ce c hmem).ne hrank.symm).elim

theorem ba (c : α → α → κ) {x y : α} (hy : y ∈ cl c x) :
    bz c x ⟨cm c y, ce c hy⟩ = y := by
  apply ap c (bd c x _) hy
  exact az c x _

def bu (c : α → α → κ) {x y : α} (hy : y ∈ cl c x)
    (i : Set.Iio (cm c y)) : Set.Iio (cm c x) :=
  ⟨i, i.2.trans (ce c hy)⟩

theorem ao (c : α → α → κ) {x y : α} (hy : y ∈ cl c x)
    (i : Set.Iio (cm c y)) :
    bz c x (bu c hy i) = bz c y i := by
  have hmem : bz c y i ∈ cl c x :=
    bp c (bd c y i) hy
  have hself := ba c hmem
  have hi :
      (⟨cm c (bz c y i), ce c hmem⟩ : Set.Iio (cm c x)) =
        bu c hy i := by
    apply Subtype.ext
    exact az c y i
  rw [hi] at hself
  exact hself

noncomputable def ck (c : α → α → κ) (x : α) : Set.Iio (cm c x) → κ :=
  fun i => c (bz c x i) x

theorem be (c : α → α → κ) {x y : α} (hy : y ∈ cl c x)
    (i : Set.Iio (cm c y)) :
    ck c y i = ck c x (bu c hy i) := by
  unfold ck
  rw [ao c hy i]
  exact bj c hy (bd c y i)

def ch (c : α → α → κ) (σ : Ordinal) := {x : α // cm c x = σ}

def bl (c : α → α → κ) {σ : Ordinal} (x : ch c σ)
    (i : Set.Iio σ) : Set.Iio (cm c x.1) :=
  ⟨i, by rw [x.2]; exact i.2⟩

noncomputable def bt (c : α → α → κ) (σ : Ordinal) :
    ch c σ → (Set.Iio σ → κ) :=
  fun x i => ck c x.1 (bl c x i)

theorem ak (c : α → α → κ) {σ : Ordinal}
    (x : ch c σ) {z : α} (hz : z ∈ cl c x.1) :
    bz c x.1
      (bl c x ⟨cm c z, by rw [← x.2]; exact ce c hz⟩) = z := by
  apply ap c (bd c x.1 _) hz
  exact az c x.1 _

theorem ag (c : α → α → κ) {σ τ : Ordinal}
    (x : ch c σ) {z : α} (hz : z ∈ cl c x.1) (hrank : cm c z = τ)
    (hτ : τ < σ) :
    bz c x.1 (bl c x ⟨τ, hτ⟩) = z := by
  apply ap c (bd c x.1 _) hz
  exact (az c x.1 _).trans hrank.symm

theorem aj (c : α → α → κ) (σ : Ordinal) :
    Function.Injective (bt c σ) := by
  refine WellFoundedLT.induction (motive := fun τ => Function.Injective (bt c τ)) σ ?_
  intro σ ih x y hcode
  apply Subtype.ext
  rcases lt_trichotomy x.1 y.1 with hxy | hxy | hyx
  · exfalso
    have hpred : x.1 ∈ cl c y.1 := by
      rw [bf]
      refine ⟨hxy, ?_⟩
      intro z hz
      let τ := cm c z
      have hτσ : τ < σ := by
        rw [← x.2]
        exact ce c hz
      let w := bz c y.1 ⟨τ, by rw [y.2]; exact hτσ⟩
      have hw : w ∈ cl c y.1 := bd c y.1 _
      have hwrank : cm c w = τ := az c y.1 _
      have hzw : z = w := by
        have hlev : (⟨z, rfl⟩ : ch c τ) = ⟨w, hwrank⟩ := by
          apply ih τ hτσ
          apply funext
          intro i
          let iσ : Set.Iio σ := ⟨i, i.2.trans hτσ⟩
          let iw : Set.Iio (cm c w) := ⟨i, by rw [hwrank]; exact i.2⟩
          calc
            bt c τ ⟨z, rfl⟩ i = ck c z i := by rfl
            _ = ck c x.1 (bu c hz i) := be c hz i
            _ = bt c σ x iσ := by
              apply congrArg (ck c x.1)
              apply Subtype.ext
              rfl
            _ = bt c σ y iσ := congrFun hcode iσ
            _ = ck c y.1 (bu c hw iw) := by
              apply congrArg (ck c y.1)
              apply Subtype.ext
              rfl
            _ = ck c w iw := (be c hw iw).symm
            _ = bt c τ ⟨w, hwrank⟩ i := by
              apply congrArg (ck c w)
              apply Subtype.ext
              rfl
        exact congrArg Subtype.val hlev
      subst w
      let iσ : Set.Iio σ := ⟨τ, hτσ⟩
      calc
        c z x.1 = bt c σ x iσ := by
          unfold bt ck
          rw [ak c x hz]
        _ = bt c σ y iσ := congrFun hcode iσ
        _ = c z y.1 := by
          unfold bt ck
          rw [ag c y hw hwrank hτσ]
          exact congrArg (fun q => c q y.1) hzw.symm
    have hrank := ce c hpred
    rw [x.2, y.2] at hrank
    exact hrank.false
  · exact hxy
  · exfalso
    have hfalse : False := by
      have hpred : y.1 ∈ cl c x.1 := by
        rw [bf]
        refine ⟨hyx, ?_⟩
        intro z hz
        let τ := cm c z
        have hτσ : τ < σ := by rw [← y.2]; exact ce c hz
        let w := bz c x.1 ⟨τ, by rw [x.2]; exact hτσ⟩
        have hw : w ∈ cl c x.1 := bd c x.1 _
        have hwrank : cm c w = τ := az c x.1 _
        have hzw : z = w := by
          have hlev : (⟨z, rfl⟩ : ch c τ) = ⟨w, hwrank⟩ := by
            apply ih τ hτσ
            apply funext
            intro i
            let iσ : Set.Iio σ := ⟨i, i.2.trans hτσ⟩
            let iw : Set.Iio (cm c w) := ⟨i, by rw [hwrank]; exact i.2⟩
            calc
              bt c τ ⟨z, rfl⟩ i = ck c z i := by rfl
              _ = ck c y.1 (bu c hz i) := be c hz i
              _ = bt c σ y iσ := by
                apply congrArg (ck c y.1); apply Subtype.ext; rfl
              _ = bt c σ x iσ := congrFun hcode.symm iσ
              _ = ck c x.1 (bu c hw iw) := by
                apply congrArg (ck c x.1); apply Subtype.ext; rfl
              _ = ck c w iw := (be c hw iw).symm
              _ = bt c τ ⟨w, hwrank⟩ i := by
                apply congrArg (ck c w); apply Subtype.ext; rfl
          exact congrArg Subtype.val hlev
        subst w
        let iσ : Set.Iio σ := ⟨τ, hτσ⟩
        calc
          c z y.1 = bt c σ y iσ := by
            unfold bt ck
            rw [ak c y hz]
          _ = bt c σ x iσ := congrFun hcode.symm iσ
          _ = c z x.1 := by
            unfold bt ck
            rw [ag c x hw hwrank hτσ]
            exact congrArg (fun q => c q x.1) hzw.symm
      have hrank := ce c hpred
      rw [y.2, x.2] at hrank
      exact hrank.false
    exact hfalse

def bi (κ : Type u) (T : Cardinal.{u}) :=
  Set.Iio T.ord × (Set.Iio T.ord → Option κ)

noncomputable def bm (c : α → α → κ) (T : Cardinal.{u})
    (_h : ∀ x, cm c x < T.ord) (x : α) : Set.Iio T.ord → Option κ :=
  fun i => if hi : i.1 < cm c x then some (ck c x ⟨i.1, hi⟩) else none

noncomputable def bb (c : α → α → κ) (T : Cardinal.{u})
    (h : ∀ x, cm c x < T.ord) (x : α) : bi κ T :=
  (⟨cm c x, h x⟩, bm c T h x)

theorem af (c : α → α → κ) (T : Cardinal.{u})
    (h : ∀ x, cm c x < T.ord) : Function.Injective (bb c T h) := by
  intro x y hxy
  have hrank : cm c x = cm c y :=
    congrArg (fun q : bi κ T => q.1.1) hxy
  have hcode : bm c T h x = bm c T h y := congrArg Prod.snd hxy
  let xl : ch c (cm c x) := ⟨x, rfl⟩
  let yl : ch c (cm c x) := ⟨y, hrank.symm⟩
  have hlevel : bt c (cm c x) xl = bt c (cm c x) yl := by
    apply funext
    intro i
    let j : Set.Iio T.ord := ⟨i.1, i.2.trans (h x)⟩
    have hj := congrFun hcode j
    unfold bm at hj
    have hyi : i.1 < cm c y := hrank ▸ i.2
    change (if hi : i.1 < cm c x then some (ck c x ⟨i.1, hi⟩) else none) =
      (if hi : i.1 < cm c y then some (ck c y ⟨i.1, hi⟩) else none) at hj
    rw [dif_pos (show i.1 < cm c x from i.2), dif_pos hyi] at hj
    have hv := Option.some.inj hj
    change ck c x (bl c xl i) = ck c y (bl c yl i)
    simpa [bl, xl, yl] using hv
  exact congrArg Subtype.val (aj c _ hlevel)

theorem ax (κ : Type u) (T : Cardinal.{u}) :
    #(bi κ T) = Cardinal.lift.{u + 1, u} (T * (#(Option κ) ^ T)) := by
  rw [bi, Cardinal.mk_prod, Cardinal.mk_arrow,
    Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  rw [Cardinal.lift_id'.{u, u + 1}, Cardinal.lift_id, ← Cardinal.lift_power]
  rw [Cardinal.lift_id]
  rw [← Cardinal.lift_mul]

noncomputable def bq (κ : Type u) (T : Cardinal.{u}) : Cardinal.{u} :=
  Order.succ (T * (#(Option κ) ^ T))

abbrev cg (κ : Type u) (T : Cardinal.{u}) := (bq κ T).ord.ToType

theorem aw (κ : Type u) (T : Cardinal.{u})
    (c : cg κ T → cg κ T → κ) :
    ∃ x, T.ord ≤ cm c x := by
  by_contra h
  push Not at h
  have hinj := af c T h
  have hmk : Cardinal.lift.{u + 1, u} #(cg κ T) ≤
      Cardinal.lift.{u, u + 1} #(bi κ T) := by
    apply Cardinal.lift_mk_le'.2
    exact ⟨⟨bb c T h, hinj⟩⟩
  rw [cg, Cardinal.mk_toType, Cardinal.card_ord, ax,
    Cardinal.lift_id'.{u, u + 1}] at hmk
  have hle : bq κ T ≤ T * (#(Option κ) ^ T) := Cardinal.lift_le.mp hmk
  exact (not_lt_of_ge hle) (Order.lt_succ _)

theorem al (c : α → α → κ) (x : α) :
    Function.Injective (bz c x) := by
  intro i j hij
  apply Subtype.ext
  have h := congrArg (cm c) hij
  simpa [az c x i, az c x j] using h

theorem ah (κ : Type u) (T : Cardinal.{u})
    (hκ : #κ < T) (hT : (ℵ₀ : Cardinal.{u}) ≤ T)
    (c : cg κ T → cg κ T → κ) :
    ∃ (g : ℕ ↪ cg κ T) (k : κ), ∀ m n, m < n → c (g m) (g n) = k := by
  obtain ⟨x, hx⟩ := aw κ T c
  let branchIndex : Set.Iio T.ord → Set.Iio (cm c x) :=
    fun i => ⟨i.1, i.2.trans_le hx⟩
  let branchColor : Set.Iio T.ord → ULift.{u + 1, u} κ :=
    fun i => ULift.up (ck c x (branchIndex i))
  have htLift : Cardinal.lift.{u + 1, u} (ℵ₀ : Cardinal.{u}) ≤
      Cardinal.lift.{u + 1, u} T := Cardinal.lift_le.2 hT
  let _ : Infinite (Set.Iio T.ord) := Cardinal.infinite_iff.2 (by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    simpa using htLift)
  have hsmall : Cardinal.lift.{u + 1, u} #κ < #(Set.Iio T.ord) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    exact Cardinal.lift_lt.2 hκ
  obtain ⟨k, hk⟩ := Cardinal.exists_infinite_fiber branchColor (by simpa using hsmall)
  let raw : ℕ ↪ (branchColor ⁻¹' {k}) := Infinite.natEmbedding _
  obtain ⟨s, hs⟩ := wellQuasiOrdered_le.exists_monotone_subseq
    (fun n => (raw n).1 : ℕ → Set.Iio T.ord)
  let q : ℕ → Set.Iio T.ord := fun n => (raw (s n)).1
  have hq : StrictMono q := by
    intro m n hmn
    have hle := hs m n hmn.le
    exact hle.lt_of_ne (fun heq => hmn.ne (s.injective (raw.injective (Subtype.ext heq))))
  let qEmb : ℕ ↪o Set.Iio T.ord := OrderEmbedding.ofStrictMono q hq
  let g : ℕ ↪ cg κ T :=
    ⟨fun n => bz c x (branchIndex (qEmb n)),
      (al c x).comp (fun a b hij => by
        apply qEmb.injective
        apply Subtype.ext
        exact congrArg (fun z : Set.Iio (cm c x) => z.1) hij)⟩
  refine ⟨g, k.down, ?_⟩
  intro m n hmn
  have hindex : branchIndex (qEmb m) < branchIndex (qEmb n) := hq hmn
  have hmnPred : bz c x (branchIndex (qEmb m)) ∈
      cl c (bz c x (branchIndex (qEmb n))) :=
    ai c x hindex
  have hnPred : bz c x (branchIndex (qEmb n)) ∈ cl c x :=
    bd c x _
  change c (bz c x (branchIndex (qEmb m)))
    (bz c x (branchIndex (qEmb n))) = k.down
  calc
    c (bz c x (branchIndex (qEmb m)))
        (bz c x (branchIndex (qEmb n))) =
        c (bz c x (branchIndex (qEmb m))) x :=
      bj c hnPred hmnPred
    _ = (branchColor (qEmb m)).down := rfl
    _ = k.down := congrArg ULift.down (raw (s m)).2

theorem bc (κ : Type u) :
    let K : Cardinal.{u} := max #κ ℵ₀
    let T := Order.succ K
    ∀ c : cg κ T → cg κ T → κ,
      ∃ (g : ℕ ↪ cg κ T) (k : κ), ∀ m n, m < n → c (g m) (g n) = k := by
  dsimp
  apply ah
  · exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  · exact (le_max_right _ _).trans (Order.le_succ _)

theorem aq (κ : Type u) (T : Cardinal.{u})
    (hT : (ℵ₀ : Cardinal.{u}) ≤ T) : Infinite (cg κ T) := by
  rw [Cardinal.infinite_iff, Cardinal.mk_toType, Cardinal.card_ord]
  unfold bq
  have hbase : #(Option κ) ≠ 0 := Cardinal.mk_ne_zero_iff.2 inferInstance
  have hpow : 1 ≤ #(Option κ) ^ T :=
    Cardinal.one_le_iff_ne_zero.2 (Cardinal.power_ne_zero T hbase)
  have hmul : T ≤ T * (#(Option κ) ^ T) := by
    simpa [mul_comm] using mul_le_mul_left hpow T
  exact hT.trans (hmul.trans (Order.le_succ _))

def cb (V : Type u) := {e : Finset V // e.card = 2}

def bg {V : Type u} (S : Set V) : Set (cb V) :=
  {e | (e.1 : Set V) ⊆ S}

theorem ad {V : Type u} (S : Set V) :
    (bg S).encard ≠ 2 := by
  classical
  intro hcard
  obtain ⟨e₁, e₂, hne, heq⟩ := Set.encard_eq_two.mp hcard
  have he₁ : e₁ ∈ bg S := by rw [heq]; simp
  have he₂ : e₂ ∈ bg S := by rw [heq]; simp
  have hnsub₁ : ¬ e₁.1 ⊆ e₂.1 := by
    intro hsub
    apply hne
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub (by rw [e₁.2, e₂.2])
  have hnsub₂ : ¬ e₂.1 ⊆ e₁.1 := by
    intro hsub
    apply hne.symm
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub (by rw [e₁.2, e₂.2])
  simp only [Finset.not_subset] at hnsub₁ hnsub₂
  obtain ⟨x, hx₁, hx₂⟩ := hnsub₁
  obtain ⟨y, hy₂, hy₁⟩ := hnsub₂
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hx₂ hy₂
  let d : cb V := ⟨{x, y}, Finset.card_pair hxy⟩
  have hd : d ∈ bg S := by
    intro z hz
    have hz' : z = x ∨ z = y := by simpa [d] using hz
    rcases hz' with rfl | rfl
    · exact he₁ hx₁
    · exact he₂ hy₂
  have hd₁ : d ≠ e₁ := by
    intro h
    have hy : y ∈ d.1 := by simp [d]
    rw [h] at hy
    exact hy₁ hy
  have hd₂ : d ≠ e₂ := by
    intro h
    have hx : x ∈ d.1 := by simp [d]
    rw [h] at hx
    exact hx₂ hx
  rw [heq] at hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  exact hd.elim hd₁ hd₂

theorem aa {V : Type u} (f : ℕ ↪ V) :
    (bg (Set.range f)).Countable := by
  classical
  let edgeMap : {p : ℕ × ℕ // p.1 ≠ p.2} → cb V :=
    fun p => ⟨{f p.1.1, f p.1.2}, Finset.card_pair (fun h => p.2 (f.injective h))⟩
  refine (Set.countable_range edgeMap).mono ?_
  intro e he
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp e.2
  have hxmem : x ∈ e.1 := by rw [heq]; simp
  have hymem : y ∈ e.1 := by rw [heq]; simp
  obtain ⟨m, hm⟩ := he hxmem
  obtain ⟨n, hn⟩ := he hymem
  let p : {p : ℕ × ℕ // p.1 ≠ p.2} :=
    ⟨(m, n), fun hmn => hxy (hm.symm.trans ((congrArg f hmn).trans hn))⟩
  refine ⟨p, ?_⟩
  apply Subtype.ext
  change {f m, f n} = e.1
  rw [hm, hn]
  exact heq.symm

noncomputable def ci {V : Type u} (f : ℕ ↪ V) (n : ℕ) : cb V := by
  classical
  refine ⟨{f (2 * n), f (2 * n + 1)}, Finset.card_pair ?_⟩
  intro h
  have := f.injective h
  omega

theorem bv {V : Type u} (f : ℕ ↪ V) (n : ℕ) (z : V) :
    z ∈ (ci f n).1 ↔ z = f (2 * n) ∨ z = f (2 * n + 1) := by
  classical
  simp [ci]

theorem ar {V : Type u} (f : ℕ ↪ V) : Function.Injective (ci f) := by
  intro m n hmn
  have hm : f (2 * m) ∈ (ci f n).1 := by
    have hm' : f (2 * m) ∈ (ci f m).1 := (bv f m _).2 (Or.inl rfl)
    rwa [hmn] at hm'
  rw [bv] at hm
  rcases hm with hm | hm
  · have := f.injective hm
    omega
  · have := f.injective hm
    omega

theorem ab {V : Type u} (f : ℕ ↪ V) :
    (bg (Set.range f)).Infinite := by
  apply Set.infinite_of_injective_forall_mem (ar f)
  intro n z hz
  have hz' : z ∈ (ci f n).1 := hz
  rw [bv] at hz'
  rcases hz' with rfl | rfl
  · exact ⟨2 * n, rfl⟩
  · exact ⟨2 * n + 1, rfl⟩

theorem am {V : Type u} (S T : Set V) :
    bg S ∩ bg T = bg (S ∩ T) := by
  ext e
  simp only [bg, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact Set.subset_inter_iff.symm

noncomputable abbrev bx (Color : Type u) : Cardinal.{u} := max #Color ℵ₀

noncomputable abbrev ay (Color : Type u) : Cardinal.{u} :=
  Order.succ (bx Color)

abbrev bs (Color : Type u) := cg Color (ay Color)

abbrev ca (Color : Type u) := cb (bs Color)

abbrev bw (Color : Type u) := ℕ ↪ bs Color

def bk (Color : Type u) (f : bw Color) : Set (ca Color) :=
  bg (Set.range f)

theorem ae (Color : Type u) :
    (ℵ₀ : Cardinal.{u}) ≤ ay Color :=
  (le_max_right _ _).trans (Order.le_succ _)

theorem br (Color : Type u) (color : ca Color → Color) :
    ∃ (g : bw Color) (k : Color),
      ∀ e ∈ bk Color g, color e = k := by
  let _ : Infinite (bs Color) :=
    aq Color (ay Color) (ae Color)
  let f₀ : ℕ ↪ bs Color := Infinite.natEmbedding _
  let defaultColor : Color := color (ci f₀ 0)
  let c : bs Color → bs Color → Color := fun a b =>
    if h : a ≠ b then color ⟨{a, b}, Finset.card_pair h⟩ else defaultColor
  obtain ⟨g, k, hg⟩ := bc Color c
  refine ⟨g, k, ?_⟩
  intro e he
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp e.2
  have hxmem : x ∈ e.1 := by rw [heq]; simp
  have hymem : y ∈ e.1 := by rw [heq]; simp
  obtain ⟨m, hm⟩ := he hxmem
  obtain ⟨n, hn⟩ := he hymem
  have hmn : m ≠ n := by
    intro h
    apply hxy
    exact hm.symm.trans ((congrArg g h).trans hn)
  have hgmn : g m ≠ g n := fun h => hmn (g.injective h)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · calc
      color e = color (⟨{g m, g n}, Finset.card_pair hgmn⟩ : ca Color) := by
        apply congrArg color
        apply Subtype.ext
        change e.1 = {g m, g n}
        rw [hm, hn]
        exact heq
      _ = c (g m) (g n) := by
        unfold c
        rw [dif_pos hgmn]
      _ = k := hg m n hlt
  · have hnm : n ≠ m := hmn.symm
    calc
      color e = color (⟨{g n, g m}, Finset.card_pair hgmn.symm⟩ : ca Color) := by
        apply congrArg color
        apply Subtype.ext
        change e.1 = {g n, g m}
        rw [hm, hn]
        simpa [Finset.pair_comm] using heq
      _ = c (g n) (g m) := by
        unfold c
        rw [dif_pos hgmn.symm]
      _ = k := hg n m hgt

def au {I X : Type u} (A : I → Set X) : Prop :=
  (∀ i, (A i).Countable ∧ (A i).Infinite) ∧
    ∀ i j, i ≠ j → (A i ∩ A j).encard ≠ 2

def ac {I X : Type u} (A : I → Set X) (Color : Type u) : Prop :=
  ∀ coloring : (⋃ i, A i) → Color,
    ∃ (i : I) (k : Color), ∀ x (hx : x ∈ A i),
      coloring ⟨x, Set.mem_iUnion.2 ⟨i, hx⟩⟩ = k

/-- Erdős Problem 603 has no uniform cardinal bound: for every cardinal of colors there is a
family of countably infinite sets, with no pair intersecting in exactly two points, for which
every coloring of the union has a monochromatic member. -/
theorem cf (C : Cardinal.{u}) :
    ∃ (I X : Type u) (A : I → Set X),
      au A ∧ ac A C.out := by
  classical
  let Color := C.out
  let I := bw Color
  let X := ca Color
  let A : I → Set X := bk Color
  refine ⟨I, X, A, ?_, ?_⟩
  · constructor
    · intro f
      exact ⟨aa f, ab f⟩
    · intro f g _hfg
      change (bg (Set.range f) ∩ bg (Set.range g)).encard ≠ 2
      rw [am]
      exact ad _
  · intro coloring
    let _ : Infinite (bs Color) :=
      aq Color (ay Color) (ae Color)
    let f₀ : I := Infinite.natEmbedding _
    obtain ⟨e₀, he₀⟩ := (ab f₀).nonempty
    have he₀U : e₀ ∈ ⋃ i, A i := Set.mem_iUnion.2 ⟨f₀, he₀⟩
    let defaultColor : Color := coloring ⟨e₀, he₀U⟩
    let edgeColor : X → Color := fun e =>
      if h : e ∈ ⋃ i, A i then coloring ⟨e, h⟩ else defaultColor
    obtain ⟨g, k, hg⟩ := br Color edgeColor
    refine ⟨g, k, ?_⟩
    intro e he
    have heU : e ∈ ⋃ i, A i := Set.mem_iUnion.2 ⟨g, he⟩
    have hmono := hg e he
    unfold edgeColor at hmono
    rw [dif_pos heU] at hmono
    exact hmono

end E603P

namespace OMA603Bridge

theorem cj (C : Cardinal.{0}) :
    ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  obtain ⟨I, X, A, ⟨hcount, hpair⟩, hmono⟩ := E603P.cf C
  let V : Type := ↥(⋃ i, A i)
  let B : I → Set V := fun i => Subtype.val ⁻¹' A i
  have hBimg : ∀ i, Subtype.val '' B i = A i := by
    intro i
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, Set.mem_iUnion.2 ⟨i, hx⟩⟩, hx, rfl⟩
  have hBinter : ∀ i j, Subtype.val '' (B i ∩ B j) = A i ∩ A j := by
    intro i j
    rw [Set.image_inter Subtype.val_injective, hBimg, hBimg]
  refine ⟨V, Set.range B, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hc := (hcount i).1
    have hi := (hcount i).2
    have h1 : Cardinal.mk ↥(B i) = Cardinal.mk ↥(A i) := by
      rw [← hBimg i, Cardinal.mk_image_eq Subtype.val_injective]
    rw [h1]
    haveI := hc.to_subtype
    haveI := hi.to_subtype
    exact Cardinal.mk_eq_aleph0 _
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    have h2 := hpair i j hij
    intro hcard
    apply h2
    have h3 : Cardinal.mk ↥(A i ∩ A j) = 2 := by
      rw [← hBinter i j, Cardinal.mk_image_eq Subtype.val_injective]; exact hcard
    have hfin : (A i ∩ A j).Finite := by
      apply Cardinal.lt_aleph0_iff_set_finite.mp
      rw [h3]; exact Cardinal.natCast_lt_aleph0
    have h4 : (A i ∩ A j).ncard = 2 := by
      have := Set.cast_ncard hfin
      rw [h3] at this
      exact_mod_cast this
    rw [← hfin.cast_ncard_eq, h4]
    rfl
  · ext v
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 v.2
    exact ⟨B i, ⟨i, rfl⟩, hi⟩
  · intro c
    obtain ⟨i, k, hk⟩ := hmono c
    refine ⟨B i, ⟨i, rfl⟩, ?_⟩
    intro x hx y hy
    rw [hk x.1 hx, hk y.1 hy]

end OMA603Bridge

theorem OMA.solution : type_of% @Erdos603.erdos_603 := by
  intro C
  exact OMA603Bridge.cj C
