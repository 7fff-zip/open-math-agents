import OMAStatements.S_oeis_a376239
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-!
# Iterated run deletion in the triangular column game

The ordered top labels are an enumeration of the slots still available. Picking
a column consumes its rank in that enumeration. Deleting a specified set of
times commutes with this placement operation when the deleted slots follow all
earlier kept targets. The triangular run and gap addresses satisfy this condition
at every level.
-/

namespace RankPlacement

abbrev Word := ℕ → ℕ

def skip (j k : ℕ) := if k<j then k else k+1

theorem skip_mono (j : ℕ) : StrictMono (skip j) := by
  intro a b h
  unfold skip
  split <;> split <;> omega

theorem skip_pos (j k : ℕ) : skip j k ≠ j := by
  unfold skip
  split <;> omega

theorem skip_range (j x : ℕ) : (∃ k, skip j k=x) ↔ x≠j := by
  constructor
  · rintro ⟨k,rfl⟩
    exact skip_pos j k
  · intro h
    by_cases hh : x<j
    · exact ⟨x,if_pos hh⟩
    · refine ⟨x-1,?_⟩
      unfold skip
      rw [if_neg (by omega)]
      omega

def avail (w : Word) : ℕ → ℕ → ℕ
  | 0,k => k
  | t+1,k => avail w t (skip (w t) k)

def event (w : Word) (t : ℕ) := avail w t (w t)

theorem avail_mono (w : Word) (t : ℕ) : StrictMono (avail w t) := by
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih => exact ih.comp (skip_mono (w t))

theorem avail_range (w : Word) (t x : ℕ) :
    (∃ k, avail w t k=x) ↔ ∀ u<t, event w u≠x := by
  induction t with
  | zero => simp [avail]
  | succ t ih =>
    change (∃ k, avail w t (skip (w t) k)=x) ↔ _
    constructor
    · rintro ⟨k,hk⟩ u h
      by_cases he : u=t
      · subst u
        change avail w t (w t) ≠ x
        rw [← hk]
        exact fun e => (skip_pos (w t) k) ((avail_mono w t).injective e).symm
      · exact ih.mp ⟨_,hk⟩ u (by omega)
    · intro h
      obtain ⟨k,hk⟩ := ih.mpr (fun u hu => h u (by omega))
      have hk' : k≠w t := by intro e; subst k; exact h t (by omega) hk
      obtain ⟨i,hi⟩ := (skip_range (w t) k).mpr hk'
      exact ⟨i,by rw [hi,hk]⟩

theorem event_inj (w : Word) : Function.Injective (event w) := by
  intro u v h
  rcases lt_trichotomy u v with hu|he|hv
  · exact ((avail_range w v (event w v)).mp ⟨w v,rfl⟩ u hu h).elim
  · exact he
  · exact ((avail_range w u (event w u)).mp ⟨w u,rfl⟩ v hv h.symm).elim

theorem avail_upper (w : Word) (t k : ℕ) : avail w t k ≤ t+k := by
  induction t generalizing k with
  | zero => simp [avail]
  | succ t ih =>
    change avail w t (skip (w t) k) ≤ t+1+k
    have hh := ih (skip (w t) k)
    have hs : skip (w t) k ≤ k+1 := by unfold skip; split <;> omega
    omega

theorem avail_eq_add (w : Word) (t k : ℕ) (h : ∀ u<t, w u ≤ k) :
    avail w t k=t+k := by
  induction t generalizing k with
  | zero => simp [avail]
  | succ t ih =>
    have hf (u) (hu : u<t) : w u ≤ k+1 := (h u (by omega)).trans (Nat.le_succ _)
    simp [avail,skip,show ¬ k < w t by exact Nat.not_lt.mpr (h t (by omega)),ih _ hf]
    omega

noncomputable def place (w : Word) (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, event w t=x then w (Nat.find h) else 0

theorem place_event (w : Word) (t : ℕ) : place w (event w t)=w t := by
  classical
  unfold place
  have h : ∃ u, event w u = event w t := ⟨t,rfl⟩
  rw [dif_pos h]
  exact congrArg w (event_inj w (Nat.find_spec h))

theorem place_unset (w : Word) (x : ℕ) (h : ∀ t, event w t≠x) : place w x=0 := by
  classical
  simp [place,not_exists.mpr h]

private theorem prefix_same {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) (i : ℕ)
    (h : ∀ x ≤ f i, (∃ j, f j=x) ↔ (∃ j, g j=x)) : f i=g i := by
  have haux : ∀ j ≤ i, f j=g j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      obtain ⟨k,hk⟩ := (h (f j) (hf.monotone hj)).mp ⟨j,rfl⟩
      have hk' : j=k := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with gt|lt
        · have gsmall := hg gt
          rw [hk] at gsmall
          obtain ⟨l,hl⟩ := (h (g j) (gsmall.le.trans (hf.monotone hj))).mpr ⟨j,rfl⟩
          have lj : l<j := hf.lt_iff_lt.mp (hl ▸ gsmall)
          have a := ih l lj (lj.le.trans hj)
          have b : g l = g j := a.symm.trans hl
          exact (Nat.ne_of_lt lj) (hg.injective b)
        · have a := ih k lt (lt.le.trans hj)
          have b : f k=f j := a.trans hk
          exact (Nat.ne_of_lt lt) (hf.injective b)
      subst k
      exact hk.symm
  exact haux i le_rfl

/-- Placement commutes with deletion when removed input events correspond exactly to
removed output positions, and future removed positions are above a retained target. -/
theorem place_delete (w : Word) (K L : ℕ → ℕ) (hK : StrictMono K) (hL : StrictMono L)
    (hmem : ∀ t, (∃ a, K a=t) ↔ ∃ b, L b=event w t)
    (hmiss : ∀ x, (¬ ∃ b, L b=x) → ∃ t, event w t=x)
    (hfuture : ∀ t u, t<u → (∃ a, K a=t) → (¬ ∃ a, K a=u) → event w t < event w u) :
    ∀ i, place (w ∘ K) i = place w (L i) := by
  have e : ∀ t, L (event (w ∘ K) t)=event w (K t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have hf := avail_mono w (K t)
      have hg := hL.comp (avail_mono (w ∘ K) t)
      have pre : ∀ x ≤ event w (K t),
          (∃ j, avail w (K t) j=x) ↔ ∃ j, L (avail (w ∘ K) t j)=x := by
        intro x hx
        constructor
        · intro h
          have hn := (avail_range w (K t) x).mp h
          have kmem : ∃ b, L b=x := by
            by_contra he
            obtain ⟨u,hu⟩ := hmiss x he
            have ht : ¬ ∃ a, K a=u := by
              intro ha
              exact he (hu ▸ (hmem u).mp ha)
            have ne : K t ≠ u := fun eq => ht ⟨t,eq⟩
            by_cases lt : u<K t
            · exact hn u lt hu
            · have qa := hfuture (K t) u (by omega) ⟨t,rfl⟩ ht
              rw [hu] at qa
              omega
          obtain ⟨b,rfl⟩ := kmem
          have hr : ∃ j, avail (w ∘ K) t j=b := by
            apply (avail_range _ _ _).mpr
            intro v hv eh
            have eq := ih v hv
            rw [eh] at eq
            exact hn (K v) (hK hv) eq.symm
          obtain ⟨j,hj⟩ := hr
          exact ⟨j,congrArg L hj⟩
        · rintro ⟨j,rfl⟩
          apply (avail_range _ _ _).mpr
          intro u hu he
          obtain ⟨a,ha⟩ := (hmem u).mpr ⟨_,he.symm⟩
          have ht : a<t := hK.lt_iff_lt.mp (ha ▸ hu)
          have eh := ih a ht
          rw [ha,he] at eh
          exact ((avail_range (w ∘ K) t _).mp ⟨j,rfl⟩ a ht (hL.injective eh))
      exact (prefix_same hf hg (w (K t)) pre).symm
  intro i
  by_cases h : ∃ t, event (w ∘ K) t=i
  · obtain ⟨t,rfl⟩ := h
    rw [place_event,e,place_event]
    rfl
  · have hv (u) : event w u ≠ L i := by
      intro hu
      obtain ⟨a,ha⟩ := (hmem u).mpr ⟨i,hu.symm⟩
      have hh := e a
      rw [ha,hu] at hh
      exact h ⟨a,hL.injective hh⟩
    rw [place_unset _ _ (not_exists.mp h),place_unset _ _ hv]

end RankPlacement

namespace RankPlacement

abbrev start (T : ℕ → ℕ) (r m : ℕ) := m*r+T (m-1)
abbrev gap (T : ℕ → ℕ) (r m : ℕ) := (m-1)*r+T (m-1)

def Good (T : ℕ → ℕ) (r : ℕ) (w : Word) : Prop :=
  (∀ m j, 0<m → j<r → w (gap T r m+j)<m) ∧
  (∀ m j, 0<m → j<m → w (start T r m+j)=m)

def Partition (T : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ t, ∃ m, 0<m ∧ gap T r m≤t ∧ t<start T r m+m

def Separated (T : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ m k, 0<m → m<k → start T r m+m≤gap T r k

def Address (T : ℕ → ℕ) (r : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ t, (∃ i, K i=t) ↔ ¬∃ m j, 0<m ∧ j<m ∧ t=start T r m+j

theorem gap_add (T : ℕ → ℕ) (r m : ℕ) (hm : 0<m) : gap T r m+r=start T r m := by
  have h : m-1+1=m := by omega
  change (m-1)*r+T (m-1)+r=m*r+T (m-1)
  have hp := congrArg (fun j : ℕ => j*r) h
  simp only [Nat.add_mul, Nat.one_mul] at hp
  omega

theorem start_succ (T : ℕ → ℕ) (r m : ℕ) : start T (r+1) m = start T r m+m := by
  simp only [start, Nat.mul_add, Nat.mul_one]
  omega

theorem earlier_small {T : ℕ → ℕ} {r : ℕ} {w : Word}
    (h : Good T r w) (part : Partition T r) (sep : Separated T r)
    {t m : ℕ} (hm : 0<m) (ht : t<start T r m) : w t<m := by
  obtain ⟨k,hk,lo,hi⟩ := part t
  have km : k≤m := by
    by_contra bad
    have := sep m k hm (by omega)
    omega
  by_cases below : t<start T r k
  · let j := t-gap T r k
    have jlt : j<r := by
      have := gap_add T r k hk
      omega
    have eq : t=gap T r k+j := by omega
    rw [eq]
    exact (h.1 k j hk jlt).trans_le km
  · have kn : k<m := by
      by_contra bad
      have eq : k=m := by omega
      subst k
      exact below ht
    let j := t-start T r k
    have jlt : j<k := by omega
    have eq : t=start T r k+j := by omega
    rw [eq,h.2 k j hk jlt]
    exact kn

theorem avail_time (w : Word) (a b k : ℕ) (h : a≤b) : avail w a k ≤ avail w b k := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]
    · have ha : a≤b := by omega
      have hs : k≤skip (w b) k := by unfold skip; split <;> omega
      exact (ih ha).trans ((avail_mono w b).monotone hs)

theorem run_event {T : ℕ → ℕ} {r : ℕ} {w : Word}
    (h : Good T r w) (part : Partition T r) (sep : Separated T r)
    {m j : ℕ} (hm : 0<m) (hj : j<m) :
    event w (start T r m+j) = start T (r+1) m+j := by
  have hw := h.2 m j hm hj
  unfold event
  rw [hw]
  have hsmall (u) (hu : u<start T r m+j) : w u ≤ m := by
    by_cases hfirst : u<start T r m
    · exact (earlier_small h part sep hm hfirst).le
    · let i := u-start T r m
      have hi : i<m := by omega
      have eq : u=start T r m+i := by omega
      rw [eq,h.2 m i hm hi]
  rw [avail_eq_add w _ _ hsmall,start_succ]
  omega

theorem higher {T : ℕ → ℕ} {r : ℕ} {w : Word}
    (h : Good T r w) (part : Partition T r) (sep : Separated T r) :
    Good T (r+1) (place w) := by
  constructor
  · intro m j hm hj
    let x := gap T (r+1) m+j
    have hx : x<start T r m+m := by
      have hg := gap_add T (r+1) m hm
      have hs := start_succ T r m
      omega
    change place w x<m
    by_cases assign : ∃ t, event w t=x
    · obtain ⟨t,ht⟩ := assign
      rw [←ht,place_event]
      by_cases early : t<start T r m
      · exact earlier_small h part sep hm early
      · by_contra bad
        have hm' : m ≤ w t := by omega
        have eq : avail w (start T r m) m=start T r m+m :=
          avail_eq_add w _ _ (fun u hu => (earlier_small h part sep hm hu).le)
        have hed : start T r m+m≤event w t := by
          rw [← eq]
          exact (avail_time w _ _ _ (by omega)).trans ((avail_mono w t).monotone hm')
        omega
    · rw [place_unset _ _ (not_exists.mp assign)]
      exact hm
  · intro m j hm hj
    rw [←run_event h part sep hm hj,place_event,h.2 m j hm hj]

theorem commute {T : ℕ → ℕ} {r : ℕ} {w : Word} {K L : ℕ → ℕ}
    (h : Good T r w) (part : Partition T r) (sep : Separated T r)
    (hk : StrictMono K) (hl : StrictMono L)
    (ha : Address T r K) (hb : Address T (r+1) L) :
    ∀ i, place (w ∘ K) i = place w (L i) := by
  have removed_in (t : ℕ) (hn : ¬∃ i,K i=t) : ¬∃ i,L i=event w t := by
    classical
    have g : ∃ m j,0<m ∧ j<m ∧ t=start T r m+j := by
      by_contra bad
      exact hn ((ha t).2 bad)
    obtain ⟨m,j,hm,hj,ht⟩ := g
    subst t
    rw [hb,run_event h part sep hm hj]
    exact not_not.mpr ⟨m,j,hm,hj,rfl⟩
  have removed_out (x : ℕ) (hn : ¬∃ i,L i=x) :
      ∃ t, event w t=x ∧ ¬∃ a,K a=t := by
    classical
    have g : ∃ m j,0<m ∧ j<m ∧ x=start T (r+1) m+j := by
      by_contra bad
      exact hn ((hb x).2 bad)
    obtain ⟨m,j,hm,hj,hx⟩ := g
    refine ⟨start T r m+j,(run_event h part sep hm hj).trans hx.symm,?_⟩
    rw [ha]
    exact not_not.mpr ⟨m,j,hm,hj,rfl⟩
  apply place_delete w K L hk hl
  · intro t
    constructor
    · intro ht
      by_contra bad
      obtain ⟨u,hu,hu'⟩ := removed_out _ bad
      have eq := event_inj w hu
      exact hu' (eq.symm ▸ ht)
    · intro ht
      by_contra bad
      exact removed_in t bad ht
  · intro x hx
    obtain ⟨t,ht,_⟩ := removed_out x hx
    exact ⟨t,ht⟩
  · intro t u htu ht hu
    classical
    have g : ∃ m j,0<m ∧ j<m ∧ u=start T r m+j := by
      by_contra bad
      exact hu ((ha u).2 bad)
    obtain ⟨m,j,hm,hj,e⟩ := g
    have before : t<start T r m := by
      by_contra bad
      let k := t-start T r m
      have hk : k<m := by omega
      exact (ha t).1 ht ⟨m,k,hm,hk,by omega⟩
    rw [e,run_event h part sep hm hj,start_succ]
    have wi := earlier_small h part sep hm before
    have he := avail_upper w t (w t)
    change event w t ≤ _ at he
    omega

end RankPlacement

namespace A376239Addresses
open OMA.S_oeis_a376239

def run (r m : ℕ) : ℕ := m*r + tri (m-1)
def gap (r m : ℕ) : ℕ := (m-1)*r + tri (m-1)
def block (r q : ℕ) : ℕ := q*r + tri q

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ (fun n => by
  rw [tri]
  omega)

theorem block_succ (r q : ℕ) : block r (q+1) = block r q + r + q+1 := by
  unfold block
  rw [tri, Nat.add_mul]
  omega

theorem block_strict (r : ℕ) : StrictMono (block r) :=
  strictMono_nat_of_lt_succ (fun q => by rw [block_succ]; omega)

theorem run_eq_gap (r m : ℕ) (hm : 0<m) : run r m = gap r m+r := by
  unfold run gap
  have hh := congrArg (fun z : ℕ => z*r) (show m-1+1=m by omega)
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

theorem gap_eq_block (r m : ℕ) : gap r m = block r (m-1) := rfl

theorem run_succ_level (r m : ℕ) : run r m + m = run (r+1) m := by
  unfold run
  ring

theorem run_end (r m : ℕ) (hm : 0<m) : run r m + m = block r m := by
  unfold run block
  rw [show tri m = tri (m-1)+(m-1)+1 by
    conv_lhs => rw [← (show m-1+1=m by omega), tri]]
  omega

theorem next_gap (r m : ℕ) (hm : 0<m) : run r m + m = gap r (m+1) := by
  rw [run_end r m hm]
  rfl

theorem runEnd_le_gap (r m k : ℕ) (hm : 0<m) (h : m<k) :
    run r m + m ≤ gap r k := by
  rw [run_end r m hm, gap_eq_block]
  exact (block_strict r).monotone (by omega)

theorem block_cover (r t : ℕ) :
    ∃ q, block r q ≤ t ∧ t < block r (q+1) := by
  induction t with
  | zero => exact ⟨0, by simp [block,tri], by rw [block_succ]; omega⟩
  | succ t ih =>
    obtain ⟨q,h₁,h₂⟩ := ih
    by_cases h : t+1 < block r (q+1)
    · exact ⟨q,by omega,h⟩
    · have he : t+1 = block r (q+1) := by omega
      exact ⟨q+1,le_of_eq he.symm,by rw [he]; exact block_strict r (Nat.lt_succ_self (q+1))⟩

theorem block_unique (r t q q' : ℕ)
    (h₁ : block r q ≤ t) (h₂ : t < block r (q+1))
    (h₁' : block r q' ≤ t) (h₂' : t < block r (q'+1)) : q=q' := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have := (block_strict r).monotone (show q+1≤q' by omega)
    omega
  · have := (block_strict r).monotone (show q'+1≤q by omega)
    omega

theorem partition (r t : ℕ) :
    ∃ m, 0<m ∧ gap r m ≤ t ∧ t < run r m+m := by
  obtain ⟨q,h₁,h₂⟩ := block_cover r t
  refine ⟨q+1, by omega, ?_, ?_⟩
  · exact h₁
  · rw [run_end _ _ (by omega)]
    exact h₂

theorem kept_block (r q u : ℕ) (hu : u<r) :
    kept r (r*q+u) = block r q+u := by
  have hr : 0<r := by omega
  unfold kept block
  rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hu, Nat.add_zero, Nat.mul_comm r q]
  omega

theorem kept_gap (r m u : ℕ) (hu : u<r) :
    kept r (r*(m-1)+u) = gap r m+u :=
  kept_block _ _ _ hu

theorem kept_in_block (r i : ℕ) (hr : 0<r) :
    block r (i/r) ≤ kept r i ∧ kept r i < run r (i/r+1) := by
  have hi : i = r*(i/r) + i%r := by
    rw [Nat.add_comm]
    exact (Nat.mod_add_div _ _).symm
  have he : kept r i = block r (i/r) + i%r := by
    conv_lhs => rw [hi]
    have := kept_block r (i/r) (i%r) (Nat.mod_lt _ hr)
    exact this
  rw [he, run_eq_gap r (i/r+1) (Nat.zero_lt_succ _)]
  change block r (i/r) ≤ block r (i/r)+i%r ∧
    block r (i/r)+i%r < block r (i/r)+r
  have := Nat.mod_lt i hr
  omega

theorem kept_strict (r : ℕ) : StrictMono (kept r) := by
  intro i j hij
  unfold kept
  have hd : i/r ≤ j/r := Nat.div_le_div_right hij.le
  have ht := tri_mono hd
  omega

theorem kept_image_iff (r t : ℕ) (hr : 0<r) :
    (∃ i, kept r i=t) ↔ ¬∃ m j, 0<m ∧ j<m ∧ t=run r m+j := by
  constructor
  · rintro ⟨i,rfl⟩ ⟨m,j,hm,hj,he⟩
    have hk := kept_in_block r i hr
    have ha : kept r i < block r (i/r+1) := calc
      _ < run r (i/r+1) := hk.2
      _ ≤ run r (i/r+1) + (i/r+1) := Nat.le_add_right _ _
      _ = _ := run_end r (i/r+1) (Nat.zero_lt_succ _)

    have hb : block r (m-1) ≤ kept r i := by
      have hh := run_eq_gap r m hm
      rw [gap_eq_block] at hh
      omega
    have hc : kept r i < block r ((m-1)+1) := by
      rw [show m-1+1=m by omega, ← run_end r m hm]
      omega
    have hd := block_unique _ _ _ _ hk.1 ha hb hc
    have hmid : i/r+1=m := (congrArg (fun q : ℕ => q+1) hd).trans (Nat.sub_add_cancel hm)
    rw [hmid] at hk
    omega
  · intro h
    obtain ⟨m,hm,hb,he⟩ := partition r t
    have ht : t < run r m := by
      by_contra! h'
      apply h
      exact ⟨m,t-run r m,hm,by omega,by omega⟩
    have hu : t-gap r m<r := by rw [run_eq_gap r m hm] at ht; omega
    refine ⟨r*(m-1)+(t-gap r m),?_⟩
    rw [kept_gap _ _ _ hu]
    omega

theorem first_run (r k : ℕ) (hk : 2≤k) :
    firstOfRun r k = run r (k-1)+1 := by
  unfold firstOfRun run
  rw [show k-1-1=k-2 by omega]

theorem first_gap_idx (r k u : ℕ) (hk : 2≤k) :
    firstOfRun r k-r+u-1 = gap r (k-1)+u := by
  rw [first_run r k hk, run_eq_gap _ _ (by omega)]
  omega

theorem first_run_idx (r k j : ℕ) (hk : 2≤k) :
    firstOfRun r k+j-1 = run r (k-1)+j := by
  rw [first_run r k hk]
  omega

end A376239Addresses

namespace RankJoin
open OMA.S_oeis_a376239 RankPlacement

theorem prove
    (part : ∀ r, Partition tri r) (sep : ∀ r, Separated tri r)
    (hm : ∀ r, StrictMono (kept r))
    (ha : ∀ r, 0<r → Address tri r (kept r))
    (base : Good tri 1 game) (first : ∀ i, RankPlacement.place game i=game (kept 1 i)) :
    type_of% @OMA.S_oeis_a376239.main := by
  have aux (j : ℕ) : Good tri (j+1) (layers game j) ∧
      (∀ i, RankPlacement.place (layers game j) i=layers game (j+1) i) := by
    induction j with
    | zero => exact ⟨base,first⟩
    | succ j ih =>
      constructor
      · have he : RankPlacement.place (layers game j)=layers game (j+1) :=
          funext ih.2
        rw [← he]
        exact higher ih.1 (part _) (sep _)
      · intro i
        have hh := commute ih.1 (part _) (sep _) (hm (j+1)) (hm (j+1+1))
          (ha (j+1) (by omega)) (ha (j+1+1) (by omega)) i
        rw [ih.2] at hh
        exact hh
  intro r k hr hk
  let m := k-1
  have hm' : 0<m := by omega
  have he : r-1+1=r := by omega
  have hh := (aux (r-1)).1
  rw [he] at hh
  have hfirst : firstOfRun r k = start tri r m+1 := by
    unfold firstOfRun
    dsimp [m,start]
    rw [show k-1-1=k-2 by omega]
  constructor
  · intro u hu
    have hidx : firstOfRun r k-r+u-1 = gap tri r m+u := by
      rw [hfirst]
      have hgc := gap_add tri r m hm'
      omega
    unfold entry
    rw [hidx]
    have h := hh.1 m u hm' hu
    omega
  · intro j hj
    have hidx : firstOfRun r k+j-1 = start tri r m+j := by rw [hfirst]; omega
    unfold entry
    rw [hidx,hh.2 m j hm' hj]
    omega

end RankJoin

namespace RankJoin
open OMA.S_oeis_a376239

theorem exact
    (base : RankPlacement.Good tri 1 game)
    (first : ∀ i, RankPlacement.place game i = game (kept 1 i)) :
    type_of% @OMA.S_oeis_a376239.main := by
  apply prove
  · exact A376239Addresses.partition
  · exact A376239Addresses.runEnd_le_gap
  · exact A376239Addresses.kept_strict
  · intro r hr t
    exact A376239Addresses.kept_image_iff r t hr
  · exact base
  · exact first

end RankJoin

namespace A376239Board

open OMA.S_oeis_a376239

private theorem tri_succ (c : ℕ) : tri (c+1) = tri c + c + 1 := by rw [tri]

private theorem tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro c
  rw [tri_succ]
  omega

private theorem tri_self_le (c : ℕ) : c ≤ tri c := by
  induction c with
  | zero => simp [tri]
  | succ c ih => rw [tri_succ]; omega

private theorem initial_inj {c s d t : ℕ} (hs : s ≤ c) (ht : t ≤ d)
    (h : initial c s = initial d t) : c = d ∧ s = t := by
  change tri c+s = tri d+t at h
  have ha (c d : ℕ) (hcd : c < d) : tri c + c < tri d := by
    have hb := tri_strict.monotone (Nat.succ_le_of_lt hcd)
    rw [tri_succ] at hb
    omega
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · have := ha c d hcd
    omega
  · subst d
    omega
  · have := ha d c hcd
    omega

private theorem initial_surj (x : ℕ) : ∃ c s, s≤c ∧ initial c s=x := by
  let h : ∃ c, x < tri (c+1) := ⟨x, by have := tri_self_le x; rw [tri_succ]; omega⟩
  let c := Nat.find h
  have hc : x < tri (c+1) := Nat.find_spec h
  have hl : tri c ≤ x := by
    cases hd : c with
    | zero => simp [tri]
    | succ a =>
      by_contra hn
      have hh : c ≤ a := Nat.find_min' h (show x < tri (a+1) by omega)
      omega
  exact ⟨c,x-tri c,by rw [tri_succ] at hc; omega, by change tri c+(x-tri c)=x; omega⟩

private theorem old_valid {i c s : ℕ} (hs : s≤c) :
    oldSlot i c s ≤ oldCol i c s := by
  unfold oldSlot oldCol skip
  split <;> split <;> omega

private theorem old_not_removed {i c s : ℕ} (_hs : s≤c) :
    oldCol i c s ≠ i ∨ oldSlot i c s ≠ 0 := by
  unfold oldCol oldSlot skip
  split
  · split <;> omega
  · split <;> omega

private theorem old_inj {i c s d t : ℕ} (_hs : s≤c) (ht : t≤d)
    (hc : oldCol i c s = oldCol i d t) (hz : oldSlot i c s = oldSlot i d t) :
    c=d ∧ s=t := by
  simp only [oldCol,oldSlot,skip] at hc hz
  by_cases hsc : s=c <;> by_cases htd : t=d <;> simp only [hsc,htd,if_true,if_false] at hc hz
  · split at hc <;> split at hc <;> omega
  · split at hc <;> split at hz <;> (try split at hz) <;> omega
  · split at hc <;> split at hz <;> omega
  · subst d
    split at hz <;> omega

private theorem old_surj {i c s : ℕ} (hs : s≤c) (hh : c≠i ∨ s≠0) :
    ∃ d t, t≤d ∧ oldCol i d t = c ∧ oldSlot i d t = s := by
  by_cases htop : s=c
  · subst s
    rcases lt_trichotomy c i with h | h | h
    · exact ⟨c,c,le_rfl,by simp [oldCol,skip,h],by simp [oldSlot,skip,h]⟩
    · subst i
      have hc : 0<c := by omega
      have hs : c-1<c := by omega
      refine ⟨c,c-1,by omega, by simp [oldCol,hs.ne], ?_⟩
      simp [oldSlot,hs.ne]
      omega
    · refine ⟨c-1,c-1,le_rfl, ?_, ?_⟩ <;>
        simp [oldCol,oldSlot,skip,show ¬ c-1<i by omega] <;> omega
  · by_cases h : c=i
    · subst i
      have hp : 0<s := by omega
      have hn : s-1≠c := by omega
      refine ⟨c,s-1,by omega,by simp [oldCol,hn],?_⟩
      simp [oldSlot,hn]
      omega
    · exact ⟨c,s,hs,by simp [oldCol,htop],by simp [oldSlot,htop,h]⟩

def topLabel (c : ℕ) : ℕ := tri c+c

theorem topLabel_strict : StrictMono topLabel := by
  intro a b h
  have ht := tri_strict h
  unfold topLabel
  omega

theorem board_top (n c : ℕ) : board n c c = topLabel (RankPlacement.avail game n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change board n (oldCol (game n) c c) (oldSlot (game n) c c) = _
    rw [show oldCol (game n) c c = skip (game n) c by simp [oldCol],
      show oldSlot (game n) c c = skip (game n) c by simp [oldSlot], ih]
    rfl

private theorem board_top_mono (n : ℕ) : StrictMono (fun c => board n c c) := by
  intro c d h
  simpa only [board_top] using topLabel_strict (RankPlacement.avail_mono game n h)

theorem board_col_mono (n c : ℕ) {s t : ℕ} (hst : s<t) (ht : t≤c) :
    board n c s < board n c t := by
  induction n generalizing c s t with
  | zero => exact Nat.add_lt_add_left hst _
  | succ n ih =>
    let i := game n
    change board n (oldCol i c s) (oldSlot i c s) < board n (oldCol i c t) (oldSlot i c t)
    have hs : s≠c := by omega
    by_cases he : t=c
    · subst t
      by_cases hc : c<i
      · have hci : c≠i := by omega
        simpa [oldCol,oldSlot,hs,skip,hc,hci] using ih c hst le_rfl
      · have hslot : oldSlot i c s ≤ c := by
          simpa [oldCol,hs] using (old_valid (i:=i) hst.le)
        have hweak : board n c (oldSlot i c s) ≤ board n c c := by
          rcases lt_or_eq_of_le hslot with hh|hh
          · exact (ih c hh le_rfl).le
          · rw [hh]
        have hnext := board_top_mono n (Nat.lt_succ_self c)
        simpa [oldCol,oldSlot,hs,skip,hc] using hweak.trans_lt hnext
    · by_cases hc : c=i
      · have hs' : s≠i := by omega
        have he' : t≠i := by omega
        simpa [oldCol,oldSlot,hs,he,hc,hs',he'] using ih c (s:=s+1) (t:=t+1) (by omega) (by omega)
      · simpa [oldCol,oldSlot,hs,he,hc] using ih c hst ht

private def Valid (n : ℕ) : Prop :=
  (∀ c s d t, s≤c → t≤d → board n c s = board n d t → c=d ∧ s=t) ∧
  (∀ c s, s≤c → n ≤ board n c s) ∧
  ∀ x, n≤x → ∃ c s, s≤c ∧ board n c s = x

private theorem choose_correct_of {n i : ℕ} (hinj : ∀ c s d t, s≤c → t≤d →
    board n c s = board n d t → c=d ∧ s=t) (h : board n i 0=n) : game n=i := by
  classical
  unfold game choose
  let e : ∃ i, board n i 0=n := ⟨i,h⟩
  rw [dif_pos e]
  have hf : board n (Nat.find e) 0=n := Nat.find_spec e
  exact (hinj _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (hf.trans h.symm)).1

theorem board_valid (n : ℕ) : Valid n := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ hs ht h => initial_inj hs ht h, fun _ _ _ => Nat.zero_le _, fun x _ => initial_surj x⟩
  | succ n ih =>
    obtain ⟨hinj,hmin,hcover⟩ := ih
    obtain ⟨c,s,hs,hcs⟩ := hcover n le_rfl
    have hsz : s=0 := by
      by_contra hne
      have hlt := board_col_mono n c (s:=0) (t:=s) (by omega) hs
      have hm := hmin c 0 (Nat.zero_le _)
      omega
    subst s
    have hi := choose_correct_of hinj hcs
    refine ⟨?_,?_,?_⟩
    · intro d t e u ht hu he
      change board n (oldCol (game n) d t) (oldSlot (game n) d t) =
        board n (oldCol (game n) e u) (oldSlot (game n) e u) at he
      have heq := hinj _ _ _ _ (old_valid ht) (old_valid hu) he
      exact old_inj ht hu heq.1 heq.2
    · intro d t ht
      change n+1 ≤ board n (oldCol (game n) d t) (oldSlot (game n) d t)
      have h1 := hmin _ _ (old_valid (i:=game n) ht)
      by_contra h2
      have he : board n (oldCol (game n) d t) (oldSlot (game n) d t) = board n c 0 := by omega
      have hbad := hinj _ _ _ _ (old_valid (i:=game n) ht) (Nat.zero_le _) he
      exact (old_not_removed (i:=game n) ht).elim (fun h => h (hbad.1.trans hi.symm)) (fun h => h hbad.2)
    · intro x hx
      obtain ⟨d,t,ht,htx⟩ := hcover x (by omega)
      have hnot : d≠game n ∨ t≠0 := by
        by_cases hh : d = game n
        · right
          intro hz
          rw [hh,hz,hi,hcs] at htx
          omega
        · exact Or.inl hh
      obtain ⟨e,u,hu,hc,hz⟩ := old_surj ht hnot
      refine ⟨e,u,hu, ?_⟩
      change board n (oldCol (game n) e u) (oldSlot (game n) e u) = x
      rwa [hc,hz]

theorem choose_correct {n i : ℕ} (h : board n i 0=n) : game n=i :=
  choose_correct_of (board_valid n).1 h

theorem board_chosen (n : ℕ) : board n (game n) 0 = n := by
  obtain ⟨c,s,hs,h⟩ := (board_valid n).2.2 n le_rfl
  have hz : s=0 := by
    by_contra hs0
    have hh := board_col_mono n c (s:=0) (t:=s) (by omega) hs
    have hm := (board_valid n).2.1 c 0 (Nat.zero_le _)
    omega
  subst s
  rwa [choose_correct h]

end A376239Board

namespace A376239Board

open OMA.S_oeis_a376239

private theorem interior_final_aux (d : ℕ) :
    ∀ (n c s : ℕ), s<c → board n c s = n+d → game (n+d) = c := by
  induction d with
  | zero =>
    intro n c s hs h
    have hs0 : s=0 := by
      by_contra hs0
      have hlt := board_col_mono n c (s:=0) (t:=s) (by omega) hs.le
      have hn := (board_valid n).2.1 c 0 (Nat.zero_le _)
      omega
    subst s
    exact choose_correct (by simpa only [Nat.add_zero] using h)
  | succ d ih =>
    intro n c s hs h
    have he : n+d.succ = (n+1)+d := by omega
    rw [he] at h ⊢
    by_cases hc : c=game n
    · have hpos : 0<s := by
        by_contra hs0
        have hs' : s=0 := by omega
        rw [hc,hs',board_chosen] at h
        omega
      have hs1 : s-1<c := by omega
      have hs2 : s-1 ≠ game n := by omega
      refine ih (n+1) c (s-1) hs1 ?_
      change board n (oldCol (game n) c (s-1)) (oldSlot (game n) c (s-1)) = _
      simpa [oldCol,oldSlot,hs1.ne,hs2,hc,show s-1+1=s by omega] using h
    · refine ih (n+1) c s hs ?_
      change board n (oldCol (game n) c s) (oldSlot (game n) c s) = _
      simpa [oldCol,oldSlot,hs.ne,hc] using h

theorem interior_final {n c s : ℕ} (hs : s<c) : game (board n c s) = c := by
  have h := (board_valid n).2.1 c s hs.le
  have he : n + (board n c s-n) = board n c s := by omega
  simpa only [he] using interior_final_aux (board n c s-n) n c s hs he.symm

theorem game_of_initial_interior {c s : ℕ} (h : s<c) : game (tri c+s) = c :=
  interior_final (n:=0) h

theorem game_of_exiting_top (t : ℕ) :
    game (topLabel (RankPlacement.event game t)) = game t := by
  let c := game t
  have htop : board t c c = topLabel (RankPlacement.event game t) := board_top t c
  by_cases hc : c=0
  · have hcg : game t = 0 := hc
    have hb : board t c c=t := by simpa [hc,hcg] using board_chosen t
    rw [← htop,hb]
  · have hs : c-1<c := by omega
    have hb : board (t+1) c (c-1) = topLabel (RankPlacement.event game t) := by
      change board t (oldCol c c (c-1)) (oldSlot c c (c-1)) = _
      simpa [oldCol,oldSlot,hs.ne,show c-1+1=c by omega] using htop
    rw [←hb]
    exact interior_final hs

theorem event_surjective : Function.Surjective (RankPlacement.event game) := by
  intro i
  by_contra h
  let x := topLabel i
  have hb : ∃ k, RankPlacement.avail game (x+1) k=i :=
    (RankPlacement.avail_range game (x+1) i).mpr (fun t _ ht => h ⟨t,ht⟩)
  obtain ⟨k,hk⟩ := hb
  have hz : board (x+1) k k = x := by
    rw [board_top,hk]
  have hm := (board_valid (x+1)).2.1 k k le_rfl
  omega

theorem board_place : ∀ i, RankPlacement.place game i = game (kept 1 i) := by
  intro i
  obtain ⟨t,rfl⟩ := event_surjective i
  rw [RankPlacement.place_event]
  have he (n : ℕ) : kept 1 n = topLabel n := by simp [kept,topLabel,Nat.add_comm]
  rw [he,game_of_exiting_top]

private theorem avail_ge (t k : ℕ) : k ≤ RankPlacement.avail game t k := by
  induction t generalizing k with
  | zero => exact le_rfl
  | succ t ih =>
    change k ≤ RankPlacement.avail game t (RankPlacement.skip (game t) k)
    have h : k ≤ RankPlacement.skip (game t) k := by
      unfold RankPlacement.skip
      split <;> omega
    exact h.trans (ih _)

theorem game_of_initial_top_le (c : ℕ) : game (tri c+c) ≤ c := by
  obtain ⟨t,ht⟩ := event_surjective c
  have h : game t ≤ c := by
    change RankPlacement.avail game t (game t) = c at ht
    exact ht ▸ avail_ge t (game t)
  have he := game_of_exiting_top t
  rw [ht] at he
  change game (topLabel c) ≤ c
  rw [he]
  exact h

theorem board_blocks :
    (∀ m j, 0<m → j<m → game (m*1 + tri (m-1)+j)=m) ∧
      (∀ m j,0<m → j<1 → game ((m-1)*1+tri (m-1)+j)<m) := by
  constructor
  · intro m j hm hj
    have hm' : m-1+1=m := by omega
    have ht : tri m = tri (m-1)+m := by
      conv_lhs => rw [←hm']
      rw [tri]
      omega
    rw [mul_one, Nat.add_comm m, ← ht]
    exact game_of_initial_interior hj
  · intro m j hm hj
    have hj' : j=0 := by omega
    rw [hj',mul_one,Nat.add_zero,Nat.add_comm]
    exact (game_of_initial_top_le (m-1)).trans_lt (by omega)

end A376239Board

open OMA.S_oeis_a376239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376239.main := by
  apply RankJoin.exact
  · exact ⟨A376239Board.board_blocks.2, A376239Board.board_blocks.1⟩
  · exact A376239Board.board_place
