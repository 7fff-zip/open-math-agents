import OMAStatements.S_oeis_a232434

/-!
Complete proof of the A232434 partition-weight conjecture, with stabilization
from row m+1. Credit: 7fff-zip with Codex (gpt-6-astra).

For diagrams in the staircase (N-1,...,1), sum their source weights times
q^(N*(N-1)/2 - size). Splitting at the bottommost maximal-diagonal cell
gives a rectangle with independent diagrams below and to its right. This
decomposition gives a quadratic recurrence for the row polynomials.
Their exponential generating series B satisfies B=1+B*T and T'=B(q*x),
hence B'=B^2*B(q*x), exactly the defining recurrence of A232433.
Every m-cell diagram fits the staircase of size m+1, giving stabilization.

The final lemmas identify this diagram model, its recursive weight, and its
row polynomials with every definition in the existing source statement.
No finite computation or external theorem is used as a proof premise.
-/

noncomputable section

namespace PartitionLimit

open Finset Polynomial

/-- The staircase containing diagrams whose one-based cell coordinates sum to at most `N`. -/
def staircase (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter (fun p => p.1 + p.2 + 2 ≤ N)

noncomputable def diagrams (N : ℕ) : Finset YoungDiagram := by
  classical
  exact (staircase N).powerset.biUnion fun s =>
    if hs : IsLowerSet (s : Set (ℕ × ℕ)) then {⟨s, hs⟩} else ∅

def height (d : YoungDiagram) : ℕ := d.cells.sup (fun p => p.1 + p.2 + 2)

/-- Choose the bottommost cell among those on the highest occupied diagonal. -/
def cutRow (d : YoungDiagram) : ℕ :=
  (d.cells.filter (fun p => p.1 + p.2 + 2 = height d)).sup (fun p => p.1 + 1)

def south (d : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := (d.cells.filter (fun p => r ≤ p.1)).image (fun p => (p.1 - r, p.2))
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, mem_image, mem_filter] at hb ⊢
    obtain ⟨p, ⟨hp, hr⟩, rfl⟩ := hb
    refine ⟨(a.1 + r, a.2), ⟨?_, by omega⟩, ?_⟩
    · exact d.up_left_mem (by have := hab.1; omega) hab.2 hp
    · ext <;> simp

def east (d : YoungDiagram) (c : ℕ) : YoungDiagram :=
  (south d.transpose c).transpose

/-- Fuel is chosen to be the number of cells; every nonempty recursive argument is smaller. -/
def weightAux : ℕ → YoungDiagram → ℕ
  | 0, d => if d.cells = ∅ then 1 else 0
  | fuel + 1, d =>
      if d.cells = ∅ then 1 else
        (height d).choose (cutRow d) *
          weightAux fuel (south d (cutRow d)) *
          weightAux fuel (east d (height d - cutRow d))

def weight (d : YoungDiagram) : ℕ := weightAux d.card d

/-- All Young diagrams with exactly `k` cells, each counted once. -/
noncomputable def partitionSum (k : ℕ) : ℕ :=
  ∑ d ∈ (diagrams (k + 1)).filter (fun d => d.card = k), weight d

/-- The coefficient recurrence of `G'(x,q) = G(x,q)^2 G(q*x,q)`, in exponential convention. -/
noncomputable def rowPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1 - i.val),
        Polynomial.C ((n.choose i.val * (n - i.val).choose j.val : ℕ) : ℚ) *
          rowPoly i.val * rowPoly j.val *
            (Polynomial.X ^ (n - i.val - j.val) * rowPoly (n - i.val - j.val))
termination_by n => n
decreasing_by all_goals omega

def triangle (n : ℕ) : ℕ := n * (n - 1) / 2

noncomputable def diagonal (k : ℕ) : ℚ := (rowPoly (k + 1)).coeff (triangle (k + 1) - k)

end PartitionLimit

namespace PartitionLimit

open Finset

def Fits (N : ℕ) (d : YoungDiagram) : Prop :=
  ∀ p ∈ d.cells, p.1 + p.2 + 2 ≤ N

lemma mem_staircase {N a b : ℕ} :
    (a, b) ∈ staircase N ↔ a + b + 2 ≤ N := by
  simp only [staircase, mem_filter, mem_product, mem_range]
  omega

lemma mem_diagrams {N : ℕ} {d : YoungDiagram} : d ∈ diagrams N ↔ Fits N d := by
  classical
  simp only [diagrams, mem_biUnion, mem_powerset]
  constructor
  · rintro ⟨s, hs, hd⟩
    split_ifs at hd with h
    · have he := mem_singleton.mp hd
      subst d
      intro p hp
      exact mem_staircase.mp (hs hp)
    · simp at hd
  · intro hd
    refine ⟨d.cells, ?_, ?_⟩
    · intro p hp
      exact mem_staircase.mpr (hd p hp)
    · simp [d.isLowerSet]

lemma height_le_iff {N : ℕ} {d : YoungDiagram} : height d ≤ N ↔ Fits N d := by
  exact Finset.sup_le_iff

lemma height_cell {d : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ d.cells) :
    p.1 + p.2 + 2 ≤ height d :=
  Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2 + 2) hp

lemma origin_mem {d : YoungDiagram} (hd : d.cells.Nonempty) : (0, 0) ∈ d.cells := by
  obtain ⟨p, hp⟩ := hd
  exact d.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hp

lemma cell_bound_card {d : YoungDiagram} {a b : ℕ} (hp : (a,b) ∈ d.cells) :
    a + b + 2 ≤ d.card + 1 := by
  have hs : range (a+1) ×ˢ range (b+1) ⊆ d.cells := by
    intro p hp'
    simp only [mem_product, mem_range] at hp'
    exact d.up_left_mem (by omega) (by omega) hp
  have hc := Finset.card_le_card hs
  simp only [card_product, card_range] at hc
  change (a+1)*(b+1) ≤ d.card at hc
  nlinarith

lemma fits_card (d : YoungDiagram) : Fits (d.card + 1) d := by
  intro p hp
  exact cell_bound_card hp

lemma fits_mono {N M : ℕ} {d : YoungDiagram} (h : Fits N d) (hNM : N ≤ M) :
    Fits M d := fun p hp => (h p hp).trans hNM

lemma fits_zero {d : YoungDiagram} (h : Fits 0 d) : d = ⊥ := by
  apply YoungDiagram.ext
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have := h p hp
  omega

lemma fits_one {d : YoungDiagram} (h : Fits 1 d) : d = ⊥ := by
  apply YoungDiagram.ext
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have := h p hp
  omega

lemma mem_south {d : YoungDiagram} {r a b : ℕ} :
    (a,b) ∈ (south d r).cells ↔ (a+r,b) ∈ d.cells := by
  simp only [south, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hp, hr⟩, he⟩
    have hx : x-r=a := congrArg Prod.fst he
    have hy : y=b := congrArg Prod.snd he
    have hx' : x=a+r := by omega
    simpa only [hx',hy] using hp
  · intro hp
    exact ⟨(a+r,b), ⟨hp, by omega⟩, by simp⟩

lemma mem_east {d : YoungDiagram} {r a b : ℕ} :
    (a,b) ∈ (east d r).cells ↔ (a,b+r) ∈ d.cells := by
  change (a,b) ∈ (south d.transpose r).transpose ↔ (a,b+r) ∈ d
  rw [YoungDiagram.mem_transpose]
  change (b,a) ∈ (south d.transpose r).cells ↔ (a,b+r) ∈ d
  rw [mem_south]
  exact YoungDiagram.mem_transpose

lemma card_south_lt {d : YoungDiagram} {r : ℕ} (hr : 0 < r)
    (hd : d.cells.Nonempty) : (south d r).card < d.card := by
  apply lt_of_le_of_lt (Finset.card_image_le)
  apply Finset.card_lt_card
  apply Finset.filter_ssubset.mpr
  exact ⟨(0,0), origin_mem hd, by simpa using hr.ne'⟩

lemma card_transpose (d : YoungDiagram) : d.transpose.card = d.card := by
  simp [YoungDiagram.card, YoungDiagram.transpose]

lemma card_east_lt {d : YoungDiagram} {r : ℕ} (hr : 0 < r)
    (hd : d.cells.Nonempty) : (east d r).card < d.card := by
  rw [east, card_transpose]
  rw [← card_transpose d]
  apply card_south_lt hr
  refine ⟨(0,0), ?_⟩
  exact YoungDiagram.mem_transpose.mpr (origin_mem hd)

lemma corner_spec {d : YoungDiagram} (hd : d.cells.Nonempty) :
    0 < cutRow d ∧ cutRow d < height d ∧
    (cutRow d - 1, height d - cutRow d - 1) ∈ d.cells := by
  classical
  have he : (d.cells.filter (fun p => p.1+p.2+2 = height d)).Nonempty := by
    obtain ⟨p, hp, he⟩ := Finset.sup_mem_of_nonempty
      (f := fun p : ℕ × ℕ => p.1+p.2+2) hd
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  obtain ⟨p, hp, hr⟩ := Finset.sup_mem_of_nonempty (f := fun p : ℕ × ℕ => p.1+1) he
  obtain ⟨hp, hh⟩ := mem_filter.mp hp
  change p.1+1 = cutRow d at hr
  refine ⟨by omega, by omega, ?_⟩
  have ha : cutRow d-1 = p.1 := by omega
  have hb : height d-cutRow d-1 = p.2 := by omega
  simpa only [ha,hb] using hp

lemma weightAux_stable (d : YoungDiagram) (a b : ℕ)
    (ha : d.card ≤ a) (hb : d.card ≤ b) : weightAux a d = weightAux b d := by
  classical
  induction h : d.card using Nat.strong_induction_on generalizing d a b with
  | h k ih =>
    by_cases hd : d.cells = ∅
    · cases a <;> cases b <;> simp [weightAux, hd]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hd
      have hc : 0 < d.card := Finset.card_pos.mpr hne
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      obtain ⟨hr, hj, _⟩ := corner_spec hne
      have hs := card_south_lt hr hne
      have he := card_east_lt (by omega : 0 < height d-cutRow d) hne
      simp only [weightAux, hd, ↓reduceIte]
      rw [ih (south d (cutRow d)).card (by omega) _ a b (by omega) (by omega) rfl,
          ih (east d (height d-cutRow d)).card (by omega) _ a b (by omega) (by omega) rfl]

lemma weight_empty : weight (⊥ : YoungDiagram) = 1 := by
  rfl

lemma weight_rec {d : YoungDiagram} (hd : d.cells.Nonempty) :
    weight d = (height d).choose (cutRow d) * weight (south d (cutRow d)) *
      weight (east d (height d-cutRow d)) := by
  have hc : 0 < d.card := Finset.card_pos.mpr hd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨hr,hj,_⟩ := corner_spec hd
  have hs := card_south_lt hr hd
  have he := card_east_lt (by omega : 0 < height d-cutRow d) hd
  unfold weight
  rw [hn, weightAux]
  simp only [Finset.nonempty_iff_ne_empty.mp hd, ↓reduceIte]
  rw [weightAux_stable _ n _ (by omega) (by rfl),
      weightAux_stable _ n _ (by omega) (by rfl)]

end PartitionLimit

namespace PartitionLimit

open Finset

def glue (i j : ℕ) (mu nu : YoungDiagram) (hm : Fits (j-1) mu) (hn : Fits i nu) :
    YoungDiagram where
  cells := (range i ×ˢ range j) ∪
    (nu.cells.image (fun p => (p.1, p.2+j)) ∪
      mu.cells.image (fun p => (p.1+i, p.2)))
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, mem_union, mem_image, mem_product, mem_range] at hb ⊢
    rcases hb with hb | (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact Or.inl ⟨lt_of_le_of_lt hab.1 hb.1, lt_of_le_of_lt hab.2 hb.2⟩
    · by_cases ha : a.2 < j
      · have hb := hn p hp
        exact Or.inl ⟨by have := hab.1; omega, ha⟩
      · right; left
        refine ⟨(a.1,a.2-j), ?_, ?_⟩
        · exact nu.up_left_mem hab.1 (by have := hab.2; omega) hp
        · ext <;> omega
    · by_cases ha : a.1 < i
      · have hb := hm p hp
        exact Or.inl ⟨ha, by have := hab.2; omega⟩
      · right; right
        refine ⟨(a.1-i,a.2), ?_, ?_⟩
        · exact mu.up_left_mem (by have := hab.1; omega) hab.2 hp
        · ext <;> omega

lemma mem_shift_right {s : Finset (ℕ × ℕ)} {a b j : ℕ} :
    (a,b) ∈ s.image (fun p => (p.1,p.2+j)) ↔ j ≤ b ∧ (a,b-j) ∈ s := by
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hp, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, by simpa⟩
  · rintro ⟨h,hp⟩
    exact ⟨(a,b-j),hp, by ext <;> omega⟩

lemma mem_shift_down {s : Finset (ℕ × ℕ)} {a b i : ℕ} :
    (a,b) ∈ s.image (fun p => (p.1+i,p.2)) ↔ i ≤ a ∧ (a-i,b) ∈ s := by
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hp, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, by simpa⟩
  · rintro ⟨h,hp⟩
    exact ⟨(a-i,b),hp, by ext <;> omega⟩

lemma mem_glue {i j a b : ℕ} {mu nu : YoungDiagram}
    {hm : Fits (j-1) mu} {hn : Fits i nu} :
    (a,b) ∈ (glue i j mu nu hm hn).cells ↔
      (a < i ∧ b < j) ∨ (j ≤ b ∧ (a,b-j) ∈ nu.cells) ∨
        (i ≤ a ∧ (a-i,b) ∈ mu.cells) := by
  simp only [glue, mem_union, mem_product, mem_range, mem_shift_right, mem_shift_down]

lemma fits_glue {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : Fits (i+j) (glue i j mu nu hm hn) := by
  rintro ⟨a,b⟩ hp
  rcases mem_glue.mp hp with ⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩
  · omega
  · have := hn (a,b-j) hp
    dsimp at this ⊢
    omega
  · have := hm (a-i,b) hp
    dsimp at this ⊢
    omega

lemma south_glue {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : south (glue i j mu nu hm hn) i = mu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [mem_south, mem_glue]
  constructor
  · rintro (h | h | h)
    · omega
    · have := hn (a+i,b-j) h.2
      dsimp at this
      omega
    · simpa using h.2
  · intro h
    exact Or.inr (Or.inr ⟨by omega, by simpa⟩)

lemma east_glue {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : east (glue i j mu nu hm hn) j = nu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [mem_east, mem_glue]
  constructor
  · rintro (h | h | h)
    · omega
    · simpa using h.2
    · have := hm (a-i,b+j) h.2
      dsimp at this
      omega
  · intro h
    exact Or.inr (Or.inl ⟨by omega, by simpa⟩)

lemma glue_zero {j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits 0 nu) : glue 0 j mu nu hm hn = mu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [mem_glue]
  have he := fits_zero hn
  simp [he]

def splitRow (N : ℕ) (d : YoungDiagram) : ℕ :=
  (d.cells.filter (fun p => p.1+p.2+2=N)).sup (fun p => p.1+1)

lemma splitRow_le {N : ℕ} {d : YoungDiagram} (hN : 0 < N) : splitRow N d < N := by
  have : splitRow N d ≤ N-1 := by
    apply Finset.sup_le
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega
  omega

lemma splitRow_cell {N : ℕ} {d : YoungDiagram} (h : 0 < splitRow N d) :
    (splitRow N d-1, N-splitRow N d-1) ∈ d.cells := by
  have he : (d.cells.filter (fun p => p.1+p.2+2=N)).Nonempty := by
    by_contra hc
    unfold splitRow at h
    rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.sup_empty] at h
    change 0 < 0 at h
    omega
  obtain ⟨p,hp,hr⟩ := Finset.sup_mem_of_nonempty (f := fun p : ℕ × ℕ => p.1+1) he
  obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
  change p.1+1=splitRow N d at hr
  have ha : splitRow N d-1=p.1 := by omega
  have hb : N-splitRow N d-1=p.2 := by omega
  simpa only [ha,hb] using hp

lemma split_south_fits {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    Fits (N-splitRow N d-1) (south d (splitRow N d)) := by
  rintro ⟨a,b⟩ hp
  have hp' := mem_south.mp hp
  have hb := hd _ hp'
  dsimp at hb ⊢
  have hi := splitRow_le (d := d) hN
  by_contra hc
  have he : a+splitRow N d+b+2=N := by omega
  have hr := Finset.le_sup (s := d.cells.filter (fun p => p.1+p.2+2=N))
    (f := fun p : ℕ × ℕ => p.1+1)
    (Finset.mem_filter.mpr ⟨hp',he⟩)
  change a+splitRow N d+1 ≤ splitRow N d at hr
  omega

lemma split_east_fits {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    Fits (splitRow N d) (east d (N-splitRow N d)) := by
  rintro ⟨a,b⟩ hp
  have hb := hd _ (mem_east.mp hp)
  have hi := splitRow_le (d := d) hN
  dsimp at hb ⊢
  omega

lemma splitRow_glue {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    splitRow (i+j) (glue i j mu nu hm hn) = i := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    dsimp at he ⊢
    rcases mem_glue.mp hp with ⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩
    · omega
    · have := hn (a,b-j) hp
      dsimp at this
      omega
    · have := hm (a-i,b) hp
      dsimp at this
      omega
  · by_cases hi : i = 0
    · omega
    · have hp : (i-1,j-1) ∈ (glue i j mu nu hm hn).cells :=
        mem_glue.mpr (Or.inl ⟨by omega,by omega⟩)
      have hb := Finset.le_sup
        (s := (glue i j mu nu hm hn).cells.filter (fun p => p.1+p.2+2=i+j))
        (f := fun p : ℕ × ℕ => p.1+1) (Finset.mem_filter.mpr ⟨hp,by omega⟩)
      change i-1+1 ≤ splitRow (i+j) (glue i j mu nu hm hn) at hb
      omega

lemma height_glue {i j : ℕ} {mu nu : YoungDiagram} (hi : 0 < i) (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) : height (glue i j mu nu hm hn) = i+j := by
  have hle := height_le_iff.mpr (fits_glue hm hn)
  have hge := height_cell (d := glue i j mu nu hm hn)
    (mem_glue.mpr (Or.inl ⟨(by omega : i-1 < i), (by omega : j-1 < j)⟩))
  dsimp at hge
  omega

lemma cutRow_glue {i j : ℕ} {mu nu : YoungDiagram} (hi : 0 < i) (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) : cutRow (glue i j mu nu hm hn) = i := by
  unfold cutRow
  rw [height_glue hi hj hm hn]
  exact splitRow_glue hj hm hn

lemma glue_split {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    glue (splitRow N d) (N-splitRow N d)
      (south d (splitRow N d)) (east d (N-splitRow N d))
      (split_south_fits hN hd) (split_east_fits hN hd) = d := by
  ext p
  rcases p with ⟨a,b⟩
  rw [mem_glue]
  have hi := splitRow_le (d := d) hN
  constructor
  · rintro (⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩)
    · have hc := splitRow_cell (by omega : 0 < splitRow N d)
      exact d.up_left_mem (by omega) (by omega) hc
    · have hc := mem_east.mp hp
      simpa only [Nat.sub_add_cancel hb] using hc
    · have hc := mem_south.mp hp
      simpa only [Nat.sub_add_cancel ha] using hc
  · intro hp
    by_cases ha : a < splitRow N d
    · by_cases hb : b < N-splitRow N d
      · exact Or.inl ⟨ha,hb⟩
      · right; left
        refine ⟨by omega, mem_east.mpr ?_⟩
        simpa only [Nat.sub_add_cancel (by omega : N-splitRow N d ≤ b)] using hp
    · right; right
      refine ⟨by omega, mem_south.mpr ?_⟩
      simpa only [Nat.sub_add_cancel (by omega : splitRow N d ≤ a)] using hp

lemma weight_glue {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    weight (glue i j mu nu hm hn) = (i+j).choose i * weight mu * weight nu := by
  by_cases hi : i=0
  · subst i
    have hnu := fits_zero hn
    rw [glue_zero hm hn]
    simp [hnu, weight_empty]
  · have hne : (glue i j mu nu hm hn).cells.Nonempty :=
      ⟨(0,0), mem_glue.mpr (Or.inl ⟨by omega,hj⟩)⟩
    rw [weight_rec hne, height_glue (by omega) hj hm hn, cutRow_glue (by omega) hj hm hn]
    simp only [Nat.add_sub_cancel_left, south_glue, east_glue]

lemma card_glue {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    (glue i j mu nu hm hn).card = i*j + nu.card + mu.card := by
  classical
  have hr : Disjoint (range i ×ˢ range j)
      (nu.cells.image (fun p => (p.1,p.2+j))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have hb := (mem_shift_right.mp hq).1
    simp only [mem_product,mem_range] at hp
    omega
  have hb : Disjoint (range i ×ˢ range j)
      (mu.cells.image (fun p => (p.1+i,p.2))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have ha := (mem_shift_down.mp hq).1
    simp only [mem_product,mem_range] at hp
    omega
  have hrb : Disjoint (nu.cells.image (fun p => (p.1,p.2+j)))
      (mu.cells.image (fun p => (p.1+i,p.2))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have ha := (mem_shift_down.mp hq).1
    have hh := hn _ (mem_shift_right.mp hp).2
    dsimp at hh
    omega
  have hir : Function.Injective (fun p : ℕ × ℕ => (p.1,p.2+j)) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext <;> dsimp at h1 h2 ⊢ <;> omega
  have hib : Function.Injective (fun p : ℕ × ℕ => (p.1+i,p.2)) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext <;> dsimp at h1 h2 ⊢ <;> omega
  change ((range i ×ˢ range j) ∪ (_ ∪ _)).card = _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hr,hb⟩),
    Finset.card_union_of_disjoint hrb, Finset.card_product,
    Finset.card_range, Finset.card_range,
    Finset.card_image_of_injective _ hir, Finset.card_image_of_injective _ hib]
  simp only [YoungDiagram.card]
  omega

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial

lemma triangle_succ (n : ℕ) : triangle (n+1) = triangle n + n := by
  simp only [triangle, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm _ _

lemma triangle_add (i j : ℕ) : triangle (i+j) = triangle i + triangle j + i*j := by
  induction j with
  | zero => simp [triangle]
  | succ j ih =>
    rw [← Nat.add_assoc, triangle_succ, ih, triangle_succ]
    ring

lemma triangle_split (i j : ℕ) (hj : 0 < j) :
    triangle (i+j) = i*j + triangle i + triangle (j-1) + (j-1) := by
  have h := triangle_succ (j-1)
  rw [Nat.sub_add_cancel hj] at h
  rw [triangle_add, h]
  omega

lemma card_le_triangle {N : ℕ} {d : YoungDiagram} (hd : Fits N d) : d.card ≤ triangle N := by
  induction N using Nat.strong_induction_on generalizing d with
  | h N ih =>
    by_cases hN : N=0
    · subst N
      rw [fits_zero hd]
      simp [YoungDiagram.card,triangle]
    · have hpos : 0 < N := by omega
      have hi := splitRow_le (d := d) hpos
      have hm := ih (N-splitRow N d-1) (by omega) (split_south_fits hpos hd)
      have hn := ih (splitRow N d) hi (split_east_fits hpos hd)
      have hc := card_glue (split_south_fits hpos hd) (split_east_fits hpos hd)
      rw [glue_split hpos hd] at hc
      have ht := triangle_split (splitRow N d) (N-splitRow N d) (by omega)
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hi)] at ht
      omega

abbrev Bounded (N : ℕ) := ↥(diagrams N)

abbrev Pieces (N : ℕ) := Σ i : Fin N, Bounded (N-i.val-1) × Bounded i.val

def joinBounded (N : ℕ) (p : Pieces N) : Bounded N :=
  ⟨glue p.1.val (N-p.1.val) p.2.1.val p.2.2.val
      (mem_diagrams.mp p.2.1.property) (mem_diagrams.mp p.2.2.property),
    mem_diagrams.mpr (by
      have h := fits_glue (mem_diagrams.mp p.2.1.property) (mem_diagrams.mp p.2.2.property)
      simpa only [Nat.add_sub_cancel' (Nat.le_of_lt p.1.isLt)] using h)⟩

lemma joinBounded_injective (N : ℕ) : Function.Injective (joinBounded N) := by
  rintro ⟨i,mu,nu⟩ ⟨j,mu',nu'⟩ h
  have hd := congrArg Subtype.val h
  change glue i.val (N-i.val) mu.val nu.val
      (mem_diagrams.mp mu.property) (mem_diagrams.mp nu.property) =
    glue j.val (N-j.val) mu'.val nu'.val
      (mem_diagrams.mp mu'.property) (mem_diagrams.mp nu'.property) at hd
  have hi : i=j := by
    have he := congrArg (splitRow N) hd
    have hi' := splitRow_glue (by omega : 0 < N-i.val)
      (mem_diagrams.mp mu.property) (mem_diagrams.mp nu.property)
    have hj' := splitRow_glue (by omega : 0 < N-j.val)
      (mem_diagrams.mp mu'.property) (mem_diagrams.mp nu'.property)
    simp only [Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)] at hi'
    simp only [Nat.add_sub_cancel' (Nat.le_of_lt j.isLt)] at hj'
    rw [hi',hj'] at he
    exact Fin.ext he
  subst j
  have hm := congrArg (fun d => south d i.val) hd
  have hn := congrArg (fun d => east d (N-i.val)) hd
  simp only [south_glue] at hm
  simp only [east_glue] at hn
  have hm' : mu=mu' := Subtype.ext hm
  have hn' : nu=nu' := Subtype.ext hn
  subst mu'
  subst nu'
  rfl

lemma joinBounded_surjective {N : ℕ} (hN : 0 < N) : Function.Surjective (joinBounded N) := by
  intro d
  have hd := mem_diagrams.mp d.property
  let i : Fin N := ⟨splitRow N d.val, splitRow_le hN⟩
  let mu : Bounded (N-i.val-1) := ⟨south d.val i.val, mem_diagrams.mpr (split_south_fits hN hd)⟩
  let nu : Bounded i.val := ⟨east d.val (N-i.val), mem_diagrams.mpr (split_east_fits hN hd)⟩
  refine ⟨⟨i,mu,nu⟩, Subtype.ext ?_⟩
  exact glue_split hN hd

def piecesEquiv {N : ℕ} (hN : 0 < N) : Pieces N ≃ Bounded N :=
  Equiv.ofBijective (joinBounded N) ⟨joinBounded_injective N, joinBounded_surjective hN⟩

def diagramTerm (N : ℕ) (d : YoungDiagram) : Polynomial ℚ :=
  monomial (triangle N-d.card) (weight d : ℚ)

def diagramPoly (N : ℕ) : Polynomial ℚ := ∑ d : Bounded N, diagramTerm N d.val

lemma diagramTerm_glue {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    diagramTerm (i+j) (glue i j mu nu hm hn) =
      C ((i+j).choose i : ℚ) * X^(j-1) * diagramTerm (j-1) mu * diagramTerm i nu := by
  have hmc := card_le_triangle hm
  have hnc := card_le_triangle hn
  have he : triangle (i+j)-(i*j+nu.card+mu.card) =
      (j-1)+(triangle (j-1)-mu.card)+(triangle i-nu.card) := by
    have := triangle_split i j hj
    omega
  simp only [diagramTerm, card_glue, weight_glue hj, Nat.cast_mul, he]
  rw [C_mul_X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]

lemma diagramPoly_rec {N : ℕ} (hN : 0 < N) :
    diagramPoly N = ∑ i : Fin N, C (N.choose i.val : ℚ) * X^(N-i.val-1) *
      diagramPoly (N-i.val-1) * diagramPoly i.val := by
  classical
  unfold diagramPoly
  rw [← (piecesEquiv hN).sum_comp (fun d => diagramTerm N d.val)]
  change (∑ p : Pieces N, diagramTerm N (joinBounded N p).val) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    (∑ mu : Bounded (N-i.val-1), ∑ nu : Bounded i.val,
        diagramTerm N (joinBounded N ⟨i,mu,nu⟩).val) =
      ∑ mu : Bounded (N-i.val-1), ∑ nu : Bounded i.val,
        C (N.choose i.val : ℚ) * X^(N-i.val-1) *
          diagramTerm (N-i.val-1) mu.val * diagramTerm i.val nu.val := by
      apply Finset.sum_congr rfl
      intro mu _
      apply Finset.sum_congr rfl
      intro nu _
      have h := diagramTerm_glue (by omega : 0 < N-i.val)
        (mem_diagrams.mp mu.property) (mem_diagrams.mp nu.property)
      simpa only [joinBounded, Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)] using h
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

lemma diagrams_zero : diagrams 0 = {⊥} := by
  classical
  ext d
  rw [mem_diagrams,Finset.mem_singleton]
  constructor
  · exact fits_zero
  · rintro rfl
    intro p hp
    simp at hp

lemma diagramPoly_zero : diagramPoly 0 = 1 := by
  rw [diagramPoly, Finset.sum_coe_sort, diagrams_zero, Finset.sum_singleton]
  simp [diagramTerm, triangle, YoungDiagram.card, weight_empty]

lemma diagramPoly_coeff {N k : ℕ} (hNk : k+1 ≤ N) :
    (diagramPoly N).coeff (triangle N-k) = (partitionSum k : ℚ) := by
  classical
  have hk : k ≤ triangle N := by
    cases N with
    | zero => omega
    | succ N => rw [triangle_succ]; omega
  have hsets : (diagrams N).filter (fun d => d.card=k) =
      (diagrams (k+1)).filter (fun d => d.card=k) := by
    ext d
    simp only [Finset.mem_filter,mem_diagrams]
    constructor
    · rintro ⟨_,hc⟩
      exact ⟨by simpa only [hc] using fits_card d,hc⟩
    · rintro ⟨hd,hc⟩
      exact ⟨fits_mono hd hNk,hc⟩
  rw [diagramPoly, Finset.sum_coe_sort, finsetSum_coeff]
  have hsum : (∑ d ∈ diagrams N, (diagramTerm N d).coeff (triangle N-k)) =
      ∑ d ∈ diagrams N, if d.card=k then (weight d : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    have hc := card_le_triangle (mem_diagrams.mp hd)
    by_cases he : d.card=k
    · simp [diagramTerm,he]
    · have hne : triangle N-d.card ≠ triangle N-k := by omega
      simp [diagramTerm,coeff_monomial,he,hne]
  rw [hsum, ← Finset.sum_filter, hsets]
  simp only [partitionSum,Nat.cast_sum]

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial

def eCoeff (n : ℕ) (f : PowerSeries (Polynomial ℚ)) : Polynomial ℚ :=
  C (n.factorial : ℚ) * PowerSeries.coeff n f

def eSeries (a : ℕ → Polynomial ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => C ((n.factorial : ℚ)⁻¹) * a n

lemma eCoeff_eSeries (a : ℕ → Polynomial ℚ) (n : ℕ) : eCoeff n (eSeries a) = a n := by
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [eCoeff,eSeries,PowerSeries.coeff_mk,← mul_assoc,← map_mul,
    mul_inv_cancel₀ hn,map_one,one_mul]

lemma eCoeff_ext {f g : PowerSeries (Polynomial ℚ)} (h : ∀ n, eCoeff n f = eCoeff n g) :
    f=g := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (a := C (n.factorial : ℚ))
  · simpa using Nat.factorial_ne_zero n
  · exact h n

lemma eCoeff_add (n : ℕ) (f g : PowerSeries (Polynomial ℚ)) :
    eCoeff n (f+g) = eCoeff n f + eCoeff n g := by
  simp [eCoeff,mul_add]

lemma eCoeff_one_zero : eCoeff 0 (1 : PowerSeries (Polynomial ℚ)) = 1 := by
  simp [eCoeff]

lemma eCoeff_one_succ (n : ℕ) : eCoeff (n+1) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  simp [eCoeff,PowerSeries.coeff_one]

lemma eCoeff_mul (n : ℕ) (f g : PowerSeries (Polynomial ℚ)) :
    eCoeff n (f*g) = ∑ i : Fin (n+1), C (n.choose i.val : ℚ) *
      eCoeff i.val f * eCoeff (n-i.val) g := by
  rw [eCoeff,PowerSeries.coeff_mul,Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (n.factorial : ℚ) =
      (n.choose i.val : ℚ) * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (n-i.val) i.val
    rw [Nat.sub_add_cancel (by omega : i.val ≤ n)] at h
    exact_mod_cast h.symm.trans (by ring)
  simp only [eCoeff,hc,map_mul]
  ring

lemma eCoeff_derivative (n : ℕ) (f : PowerSeries (Polynomial ℚ)) :
    eCoeff n (PowerSeries.derivative (Polynomial ℚ) f) = eCoeff (n+1) f := by
  simp only [eCoeff,PowerSeries.coeff_derivative,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,map_mul,map_add,map_natCast,map_one]
  ring

lemma eCoeff_rescale (n : ℕ) (f : PowerSeries (Polynomial ℚ)) :
    eCoeff n (PowerSeries.rescale X f) = X^n * eCoeff n f := by
  simp only [eCoeff,PowerSeries.coeff_rescale]
  ring

def diagramEGF : PowerSeries (Polynomial ℚ) := eSeries diagramPoly

def treeEGF : PowerSeries (Polynomial ℚ) :=
  eSeries fun n => if n=0 then 0 else X^(n-1) * diagramPoly (n-1)

lemma eCoeff_diagram (n : ℕ) : eCoeff n diagramEGF = diagramPoly n := eCoeff_eSeries _ _

lemma eCoeff_tree_zero : eCoeff 0 treeEGF = 0 := by
  simp [treeEGF,eCoeff_eSeries]

lemma eCoeff_tree_succ (n : ℕ) : eCoeff (n+1) treeEGF = X^n * diagramPoly n := by
  simp [treeEGF,eCoeff_eSeries]

lemma tree_derivative : PowerSeries.derivative (Polynomial ℚ) treeEGF =
    PowerSeries.rescale X diagramEGF := by
  apply eCoeff_ext
  intro n
  rw [eCoeff_derivative,eCoeff_tree_succ,eCoeff_rescale,eCoeff_diagram]

lemma diagram_tree_identity : diagramEGF = 1 + diagramEGF * treeEGF := by
  apply eCoeff_ext
  intro n
  cases n with
  | zero => simp [eCoeff_add,eCoeff_one_zero,eCoeff_mul,eCoeff_diagram,
      eCoeff_tree_zero,diagramPoly_zero]
  | succ n =>
    rw [eCoeff_diagram,eCoeff_add,eCoeff_one_succ,zero_add,eCoeff_mul,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,eCoeff_tree_zero,mul_zero,add_zero]
    rw [diagramPoly_rec (by omega : 0 < n+1)]
    apply Finset.sum_congr rfl
    intro i _
    have he : n+1-i.val = (n-i.val)+1 := by omega
    rw [eCoeff_diagram,he,eCoeff_tree_succ]
    simp only [Nat.add_sub_cancel]
    ring

lemma diagram_derivative : PowerSeries.derivative (Polynomial ℚ) diagramEGF =
    diagramEGF * (diagramEGF * PowerSeries.rescale X diagramEGF) := by
  have hd := congrArg (PowerSeries.derivative (Polynomial ℚ)) diagram_tree_identity
  simp only [map_add,PowerSeries.derivative_one,zero_add,Derivation.leibniz,
    smul_eq_mul,tree_derivative] at hd
  have hi : diagramEGF * (1-treeEGF) = 1 := by
    linear_combination diagram_tree_identity
  have he : PowerSeries.derivative (Polynomial ℚ) diagramEGF * (1-treeEGF) =
      diagramEGF * PowerSeries.rescale X diagramEGF := by
    linear_combination hd
  calc
    _ = (diagramEGF * (1-treeEGF)) *
        PowerSeries.derivative (Polynomial ℚ) diagramEGF := by rw [hi,one_mul]
    _ = diagramEGF * (PowerSeries.derivative (Polynomial ℚ) diagramEGF *
        (1-treeEGF)) := by ring
    _ = _ := by rw [he]

lemma diagramPoly_cubic (n : ℕ) :
    diagramPoly (n+1) =
      ∑ i : Fin (n+1), ∑ j : Fin (n+1-i.val),
        C ((n.choose i.val * (n-i.val).choose j.val : ℕ) : ℚ) *
          diagramPoly i.val * diagramPoly j.val *
            (X^(n-i.val-j.val) * diagramPoly (n-i.val-j.val)) := by
  have h := congrArg (eCoeff n) diagram_derivative
  rw [eCoeff_derivative,eCoeff_diagram,eCoeff_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [eCoeff_diagram,eCoeff_mul,Finset.mul_sum]
  have hi : n-i.val+1 = n+1-i.val := by omega
  rw [hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [eCoeff_diagram,eCoeff_rescale,eCoeff_diagram]
  simp only [Nat.cast_mul,map_mul]
  ring

lemma rowPoly_eq_diagramPoly (n : ℕ) : rowPoly n = diagramPoly n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [rowPoly] using diagramPoly_zero.symm
    | succ n =>
      rw [rowPoly,diagramPoly_cubic]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ih i.val (by omega),ih j.val (by omega),ih (n-i.val-j.val) (by omega)]

theorem stabilized_partition_identity (k N : ℕ) (hNk : k+1 ≤ N) :
    (rowPoly N).coeff (triangle N-k) = (partitionSum k : ℚ) := by
  rw [rowPoly_eq_diagramPoly]
  exact diagramPoly_coeff hNk

theorem diagonal_partition_identity (k : ℕ) : diagonal k = (partitionSum k : ℚ) :=
  stabilized_partition_identity k (k+1) le_rfl

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial OMA.S_oeis_a232434

lemma rows_length (n : ℕ) : (rows n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows,List.length_append,List.length_singleton,ih]

lemma rows_get_map (n i : ℕ) (hi : i ≤ n) :
    Polynomial.map (Nat.castRingHom ℚ) ((rows n).getD i 0) = rowPoly i := by
  induction n generalizing i with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp [rows,rowPoly]
  | succ n ih =>
    by_cases hin : i ≤ n
    · rw [rows,List.getD_append _ _ _ _ (by rw [rows_length]; omega)]
      exact ih i hin
    · have he : i=n+1 := by omega
      subst i
      rw [rows,List.getD_append_right _ _ _ _ (by rw [rows_length]),rows_length]
      simp only [Nat.sub_self,List.getD_cons_zero]
      rw [rowPoly]
      simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_natCast,Polynomial.map_X]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih i (by omega),ih j (by omega),ih (n-i-j) (by omega)]
      simp

lemma P_map (n : ℕ) : Polynomial.map (Nat.castRingHom ℚ) (P n) = rowPoly n :=
  rows_get_map n n le_rfl

lemma P_stabilized (k N : ℕ) (hNk : k+1 ≤ N) :
    (P N).coeff (triangle N-k) = partitionSum k := by
  have h := stabilized_partition_identity k N hNk
  rw [← P_map,Polynomial.coeff_map] at h
  change ((P N).coeff (triangle N-k) : ℚ) = (partitionSum k : ℚ) at h
  exact_mod_cast h

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma mem_ofRowLens_getD {l : List ℕ} (hl : l.SortedGE) (a b : ℕ) :
    (a,b) ∈ (YoungDiagram.ofRowLens l hl).cells ↔ b < l.getD a 0 := by
  change (a,b) ∈ YoungDiagram.ofRowLens l hl ↔ _
  rw [YoungDiagram.mem_ofRowLens]
  by_cases ha : a < l.length
  · simp only [ha,List.getD_eq_getElem l 0 ha,exists_true_left]
  · simp [ha]

lemma mem_rowLens {d : YoungDiagram} (a b : ℕ) :
    (a,b) ∈ d.cells ↔ b < d.rowLens.getD a 0 := by
  have h := mem_ofRowLens_getD d.rowLens_sorted a b
  rwa [YoungDiagram.ofRowLens_to_rowLens_eq_self] at h

lemma rowLens_ne_nil {d : YoungDiagram} (hd : d.cells.Nonempty) : d.rowLens ≠ [] := by
  intro he
  have h := (mem_rowLens 0 0).mp (origin_mem hd)
  simp [he] at h

lemma getD_filter_pos {l : List ℕ} (hl : l.SortedGE) (i : ℕ) :
    (l.filter (fun x => 0 < x)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ht : l.SortedGE := (List.pairwise_cons.mp hl.pairwise).2.sortedGE
    by_cases ha : 0 < a
    · cases i with
      | zero => simp [ha]
      | succ i => simpa [ha] using ih ht i
    · have ha0 : a=0 := by omega
      subst a
      have hz : ∀ x ∈ l, x=0 := by
        intro x hx
        have := (List.pairwise_cons.mp hl.pairwise).1 x hx
        omega
      have hf : l.filter (fun x => 0 < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [hz x hx]
      have hg : ∀ i, l.getD i 0 = 0 := by
        intro i
        by_cases hi : i < l.length
        · rw [List.getD_eq_getElem l 0 hi]
          exact hz _ (List.getElem_mem hi)
        · exact List.getD_eq_default _ _ (by omega)
      cases i with
      | zero => simp [hf]
      | succ i =>
        simp only [List.filter_cons,hf,List.getD_cons_succ]
        exact (hg i).symm

lemma rowLens_south (d : YoungDiagram) (r : ℕ) :
    (south d r).rowLens = d.rowLens.drop r := by
  have hs : (d.rowLens.drop r).SortedGE := d.rowLens_sorted.pairwise.drop.sortedGE
  have hp : ∀ x ∈ d.rowLens.drop r, 0 < x :=
    fun x hx => d.pos_of_mem_rowLens x (List.mem_of_mem_drop hx)
  have he : YoungDiagram.ofRowLens (d.rowLens.drop r) hs = south d r := by
    ext p
    rcases p with ⟨a,b⟩
    rw [mem_ofRowLens_getD,mem_south,mem_rowLens]
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_comm]
  rw [← he,YoungDiagram.rowLens_ofRowLens_eq_self hp]

lemma rowLens_east (d : YoungDiagram) (r : ℕ) :
    (east d r).rowLens = (d.rowLens.map (fun p => p-r)).filter (fun p => 0 < p) := by
  let l := d.rowLens.map (fun p => p-r)
  have hs : l.SortedGE := by
    apply List.Pairwise.sortedGE
    apply d.rowLens_sorted.pairwise.map
    intro a b hab
    exact Nat.sub_le_sub_right hab r
  have hf : (l.filter (fun p => 0 < p)).SortedGE := (hs.pairwise.filter _).sortedGE
  have hp : ∀ x ∈ l.filter (fun p => 0 < p), 0 < x := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have he : YoungDiagram.ofRowLens (l.filter (fun p => 0 < p)) hf = east d r := by
    ext p
    rcases p with ⟨a,b⟩
    rw [mem_ofRowLens_getD,getD_filter_pos hs,mem_east,mem_rowLens]
    have hg : l.getD a 0 = d.rowLens.getD a 0-r := by
      simpa only [l,Nat.zero_sub] using (List.getD_map d.rowLens 0 (n := a) (fun p => p-r))
    rw [hg]
    omega
  rw [← he,YoungDiagram.rowLens_ofRowLens_eq_self hp]

lemma cellsOfRowLens_card (l : List ℕ) : (YoungDiagram.cellsOfRowLens l).card = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      intro p hp hq
      simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hp
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hq
      have hh := congrArg Prod.fst he
      change q.1+1=p.1 at hh
      omega

lemma rowLens_sum (d : YoungDiagram) : d.rowLens.sum = d.card := by
  have h := cellsOfRowLens_card d.rowLens
  change (YoungDiagram.ofRowLens d.rowLens d.rowLens_sorted).card = d.rowLens.sum at h
  rw [YoungDiagram.ofRowLens_to_rowLens_eq_self] at h
  exact h.symm

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma rowLens_getD_pos (d : YoungDiagram) {a : ℕ} (ha : a < d.rowLens.length) :
    0 < d.rowLens.getD a 0 := by
  rw [List.getD_eq_getElem _ _ ha]
  exact d.pos_of_mem_rowLens _ (List.getElem_mem ha)

lemma cell_row_lt {d : YoungDiagram} {a b : ℕ} (hp : (a,b) ∈ d.cells) :
    a < d.rowLens.length := by
  have hb := (mem_rowLens a b).mp hp
  by_contra ha
  rw [List.getD_eq_default _ _ (by omega)] at hb
  omega

lemma row_end_mem (d : YoungDiagram) {a : ℕ} (ha : a < d.rowLens.length) :
    (a,d.rowLens.getD a 0-1) ∈ d.cells := by
  apply (mem_rowLens _ _).mpr
  have := rowLens_getD_pos d ha
  omega

lemma maxScore_eq_height (d : YoungDiagram) : maxScore d.rowLens = height d := by
  apply le_antisymm
  · unfold maxScore
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi1,hil⟩ := Finset.mem_Icc.mp hi
    have ha : i-1 < d.rowLens.length := by omega
    have hp := row_end_mem d ha
    have hb := height_cell hp
    have hc := rowLens_getD_pos d ha
    unfold score
    omega
  · unfold height
    apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    have ha := cell_row_lt hp
    have hb := (mem_rowLens a b).mp hp
    have hs : score d.rowLens (a+1) ≤ maxScore d.rowLens :=
      Finset.le_sup (f := score d.rowLens) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    simp only [score,Nat.add_sub_cancel] at hs
    omega

lemma bi_eq_cutRow (d : YoungDiagram) : bi d.rowLens = cutRow d := by
  apply le_antisymm
  · unfold bi
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1,hil⟩ := Finset.mem_Icc.mp hi
    have ha : i-1 < d.rowLens.length := by omega
    have hp := row_end_mem d ha
    have hc := rowLens_getD_pos d ha
    rw [maxScore_eq_height] at he
    unfold score at he
    have hm : (i-1,d.rowLens.getD (i-1) 0-1) ∈
        d.cells.filter (fun p => p.1+p.2+2=height d) := by
      exact Finset.mem_filter.mpr ⟨hp,by omega⟩
    have hs := Finset.le_sup (f := fun p : ℕ × ℕ => p.1+1) hm
    change i-1+1 ≤ cutRow d at hs
    change i ≤ cutRow d
    omega
  · unfold cutRow
    apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    have ha := cell_row_lt hp
    have hb := (mem_rowLens a b).mp hp
    have hm : a+1 ∈ Finset.Icc 1 d.rowLens.length := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hs : score d.rowLens (a+1) ≤ maxScore d.rowLens :=
      Finset.le_sup (f := score d.rowLens) hm
    have hscore : score d.rowLens (a+1)=maxScore d.rowLens := by
      rw [maxScore_eq_height] at hs ⊢
      simp only [score,Nat.add_sub_cancel] at hs ⊢
      change a+b+2=height d at he
      omega
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hm,hscore⟩)

lemma bj_eq_cutColumn {d : YoungDiagram} (hd : d.cells.Nonempty) :
    bj d.rowLens = height d-cutRow d := by
  obtain ⟨hi,hih,hcell⟩ := corner_spec hd
  have ha := cell_row_lt hcell
  have hb := (mem_rowLens _ _).mp hcell
  have hend := height_cell (row_end_mem d ha)
  have hc := rowLens_getD_pos d ha
  rw [bj,bi_eq_cutRow]
  omega

lemma rowLens_bot : (⊥ : YoungDiagram).rowLens = [] := by
  have h := rowLens_sum (⊥ : YoungDiagram)
  have hs : (⊥ : YoungDiagram).rowLens.sum = 0 := by simpa [YoungDiagram.card] using h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have hp := YoungDiagram.pos_of_mem_rowLens (⊥ : YoungDiagram) x hx
  have he := List.sum_eq_zero_iff.mp hs x hx
  omega

lemma fF_rowLens (fuel : ℕ) (d : YoungDiagram) (hcard : d.card ≤ fuel) :
    fF fuel d.rowLens = weightAux fuel d := by
  induction fuel generalizing d with
  | zero =>
    have hd : d.cells=∅ := Finset.card_eq_zero.mp (by change d.card=0; omega)
    have he : d=⊥ := YoungDiagram.ext hd
    subst d
    simp [fF,weightAux]
  | succ fuel ih =>
    by_cases hd : d.cells=∅
    · have he : d=⊥ := YoungDiagram.ext hd
      subst d
      simp [fF,weightAux,rowLens_bot]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hd
      have hl := rowLens_ne_nil hne
      obtain ⟨hr,hc,_⟩ := corner_spec hne
      have hm := card_south_lt hr hne
      have hn := card_east_lt (by omega : 0 < height d-cutRow d) hne
      rw [fF,if_neg hl,weightAux,if_neg hd,bi_eq_cutRow,bj_eq_cutColumn hne,
        ← rowLens_south,← rowLens_east,ih _ (by omega),ih _ (by omega)]
      rw [Nat.add_sub_cancel' (by omega : cutRow d ≤ height d),
        Nat.choose_symm (by omega : cutRow d ≤ height d)]

lemma f_rowLens (d : YoungDiagram) : f d.rowLens = weight d := by
  rw [f,rowLens_sum]
  exact fF_rowLens d.card d le_rfl

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

abbrev PartDiagram (k : ℕ) := ↥((diagrams (k+1)).filter (fun d => d.card=k))

def partitionDiagram {k : ℕ} (p : Nat.Partition k) : PartDiagram k := by
  let l := p.parts.sort (· ≥ ·)
  have hs : l.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  have hc : (YoungDiagram.ofRowLens l hs).card = k := by
    change (YoungDiagram.cellsOfRowLens l).card = k
    rw [cellsOfRowLens_card]
    have h := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
    simpa only [Multiset.sum_coe,p.parts_sum] using h
  refine ⟨YoungDiagram.ofRowLens l hs,Finset.mem_filter.mpr ⟨?_,hc⟩⟩
  apply mem_diagrams.mpr
  rw [← hc]
  exact fits_card _

lemma rowLens_partitionDiagram {k : ℕ} (p : Nat.Partition k) :
    (partitionDiagram p).val.rowLens = p.parts.sort (· ≥ ·) := by
  exact YoungDiagram.rowLens_ofRowLens_eq_self
    (w := p.parts.sort (· ≥ ·))
    (hw := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE)
    (fun x hx => p.parts_pos (by simpa using hx))

lemma partitionDiagram_injective (k : ℕ) : Function.Injective (@partitionDiagram k) := by
  intro p q h
  have hr := congrArg (fun d : PartDiagram k => d.val.rowLens) h
  rw [rowLens_partitionDiagram,rowLens_partitionDiagram] at hr
  have he := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hr
  simp only [Multiset.sort_eq] at he
  exact Nat.Partition.ext he

lemma partitionDiagram_surjective (k : ℕ) : Function.Surjective (@partitionDiagram k) := by
  intro d
  have hc : d.val.card=k := (Finset.mem_filter.mp d.property).2
  let p : Nat.Partition k :=
    ⟨d.val.rowLens,fun hx => d.val.pos_of_mem_rowLens _ hx,by simpa [rowLens_sum] using hc⟩
  refine ⟨p,Subtype.ext ?_⟩
  have hs : p.parts.sort (· ≥ ·) = d.val.rowLens := by
    change (d.val.rowLens : Multiset ℕ).sort (· ≥ ·) = d.val.rowLens
    rw [Multiset.coe_sort,List.mergeSort_eq_self _ d.val.rowLens_sorted.pairwise]
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  exact (rowLens_partitionDiagram p).trans hs

def partitionDiagramEquiv (k : ℕ) : Nat.Partition k ≃ PartDiagram k :=
  Equiv.ofBijective partitionDiagram ⟨partitionDiagram_injective k,partitionDiagram_surjective k⟩

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma partitionSum_eq (k : ℕ) :
    partitionSum k = ∑ p : Nat.Partition k, f (p.parts.sort (· ≥ ·)) := by
  unfold partitionSum
  rw [← Finset.sum_coe_sort,
    ← (partitionDiagramEquiv k).sum_comp (fun d => weight d.val)]
  apply Finset.sum_congr rfl
  intro p _
  change weight (partitionDiagram p).val = _
  rw [← f_rowLens,rowLens_partitionDiagram]

end PartitionLimit

theorem OMA.solution : type_of% @OMA.S_oeis_a232434.main := by
  intro m
  apply Filter.eventually_atTop.mpr
  refine ⟨m+1,fun n hn => ?_⟩
  exact (PartitionLimit.P_stabilized m n hn).trans (PartitionLimit.partitionSum_eq m)

end
