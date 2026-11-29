import OMAStatements.S_oeis_a376238
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Filling the k-th empty slot of an infinite row

Positions and letters are zero-based. The vacancy map lists the
remaining slots in increasing order. A letter k selects the slot of
rank k, then removes it from this increasing enumeration.
-/

namespace Conjectures.ColumnDeletion
export OMA.S_oeis_a376238 (Word Board tri skip initial oldCol oldSlot advance choose board game kept erase layers entry firstOfRun)
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
open Classical

def vacancy (w : Word) : ℕ → ℕ → ℕ
  | 0,x => x
  | t+1,x => vacancy w t (skip (w t) x)
def address (w : Word) (t : ℕ) := vacancy w t (w t)
noncomputable def place (w : Word) (j : ℕ) :=
  if h : ∃ t,address w t=j then w (Nat.find h) else 0

theorem skip_strict (j : ℕ) : StrictMono (skip j) := by
  intro a b h;unfold skip;split_ifs <;> omega
theorem skip_ne (j x : ℕ) : skip j x≠j := by unfold skip;split_ifs <;> omega
theorem skip_le (j x : ℕ) : x≤skip j x ∧ skip j x≤x+1 := by unfold skip;split_ifs <;> omega
theorem vacancy_strict (w : Word) (t : ℕ) : StrictMono (vacancy w t) := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih => exact ih.comp (skip_strict _)

theorem vacancy_bounds (w : Word) (t x : ℕ) : x≤vacancy w t x ∧ vacancy w t x≤t+x := by
  induction t generalizing x with
  | zero => simp [vacancy]
  | succ t ih =>
    rw [vacancy];have a:=ih (skip (w t) x);have b:=skip_le (w t) x;omega

theorem vacancy_later (w : Word) {t u : ℕ} (h : t≤u) (x : ℕ) :
    vacancy w t x≤vacancy w u x := by
  induction u,h using Nat.le_induction with
  | base => rfl
  | succ u _ ih => exact ih.trans ((vacancy_strict w u).monotone (skip_le _ _).1)

theorem vacancy_sub {w : Word} {t u : ℕ} (h : t≤u) (x : ℕ) :
    ∃ y,vacancy w u x=vacancy w t y := by
  induction u,h using Nat.le_induction generalizing x with
  | base => exact ⟨x,rfl⟩
  | succ u _ ih => exact ih (skip (w u) x)

theorem assigned_away (w : Word) {t u : ℕ} (h : t<u) (x : ℕ) :
    address w t≠vacancy w u x := by
  obtain ⟨y,e⟩:=vacancy_sub (w:=w) (show t+1≤u by omega) x
  rw [e,vacancy,address];exact fun bad => (skip_ne (w t) y) ((vacancy_strict w t).injective bad).symm

theorem address_injective (w : Word) : Function.Injective (address w) := by
  intro t u e
  rcases lt_trichotomy t u with h|h|h
  · exact ((assigned_away w h (w u)) e).elim
  · exact h
  · exact ((assigned_away w h (w t)) e.symm).elim

theorem place_at (w : Word) (t : ℕ) : place w (address w t)=w t := by
  have h : ∃ u,address w u=address w t := ⟨t,rfl⟩
  rw [place,dif_pos h,(address_injective w) (Nat.find_spec h)]

theorem place_missing {w : Word} {j : ℕ} (h : ¬∃ t,address w t=j) : place w j=0 := by
  rw [place,dif_neg h]

theorem slot_status (w : Word) (t j : ℕ) :
    (∃ u,u<t ∧ address w u=j) ∨ ∃ x,vacancy w t x=j := by
  induction t with
  | zero => exact Or.inr ⟨j,rfl⟩
  | succ t ih =>
    rcases ih with ⟨u,lt,e⟩|⟨x,e⟩
    · exact Or.inl ⟨u,by omega,e⟩
    · rcases lt_trichotomy x (w t) with h|h|h
      · exact Or.inr ⟨x,by simpa [vacancy,skip,h] using e⟩
      · exact Or.inl ⟨t,by omega,by simpa only [address,←h] using e⟩
      · exact Or.inr ⟨x-1,by rwa [vacancy,skip,if_neg (by omega),Nat.sub_add_cancel (by omega)]⟩

theorem vacancy_tail {w : Word} {t b : ℕ} (h : ∀ s<t,w s≤b) :
    ∀ x,b≤x → vacancy w t x=t+x := by
  induction t with
  | zero => intro x _;simp [vacancy]
  | succ t ih =>
    intro x hx
    rw [vacancy,skip,if_neg (by have:=h t (by omega);omega),
      ih (fun s hs => h s (by omega)) _ (by omega)]
    omega

end Conjectures.ColumnDeletion

/-! # Triangular blocks and the addresses left after deleting them -/

namespace Conjectures.ColumnDeletion

def rowStart (r t : ℕ) := r*t+tri t
def embed (r t i : ℕ) := i+tri (min t (i/r))

def Layout (r : ℕ) (w : Word) := ∀ t,
  (∀ u<r,w (rowStart r t+u)≤t) ∧
  (∀ j<t+1,w (rowStart r t+r+j)=t+1)

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ (by intro n;rw [tri];omega)
theorem tri_closed (t : ℕ) : 2*tri t=t*(t+1) := by
  induction t with | zero => rfl | succ t ih => rw [tri];nlinarith

theorem start_succ (r t : ℕ) : rowStart r (t+1)=rowStart r t+r+t+1 := by
  unfold rowStart;rw [tri];ring
theorem start_mono (r : ℕ) : StrictMono (rowStart r) :=
  strictMono_nat_of_lt_succ (by intro t;rw [start_succ];omega)

theorem cell_row (r n : ℕ) : ∃ t u,u<r+t+1 ∧ n=rowStart r t+u := by
  induction n with
  | zero => exact ⟨0,0,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨t,u,hu,e⟩:=ih
    by_cases z : u+1<r+t+1
    · exact ⟨t,u+1,z,by omega⟩
    · exact ⟨t+1,0,by omega,by rw [start_succ];omega⟩

theorem row_unique {r t s u v : ℕ} (hu : u<r+t+1) (hv : v<r+s+1)
    (e : rowStart r t+u=rowStart r s+v) : t=s ∧ u=v := by
  have one (a b f g : ℕ) (lt : a<b) (small : f<r+a+1) :
      rowStart r a+f<rowStart r b+g := by
    have h:=(start_mono r).monotone (show a+1≤b by omega)
    rw [start_succ] at h;omega
  rcases lt_trichotomy t s with h|h|h
  · have:=one t s u v h hu;omega
  · subst s;omega
  · have:=one s t v u h hv;omega

theorem kept_decomp {r : ℕ} (hr : 0<r) (i : ℕ) :
    kept r i=rowStart r (i/r)+i%r := by
  have :=Nat.mod_add_div i r;unfold kept rowStart;omega

theorem kept_at {r t u : ℕ} (hu : u<r) : kept r (r*t+u)=rowStart r t+u := by
  have e : (r*t+u)/r=t := by
    rw [Nat.mul_add_div (by omega : 0<r),Nat.div_eq_of_lt hu,Nat.add_zero]
  rw [kept,e,rowStart];omega

theorem remainder_width {r : ℕ} (hr : 0<r) (i : ℕ) : i%r<r+i/r+1 :=
  lt_of_lt_of_le (Nat.mod_lt i hr) ((Nat.le_add_right r (i/r)).trans (Nat.le_succ _))

theorem kept_inj {r : ℕ} (hr : 0<r) : Function.Injective (kept r) := by
  intro a b e
  rw [kept_decomp hr,kept_decomp hr] at e
  have dr:=row_unique (r:=r) (t:=a/r) (s:=b/r) (u:=a%r) (v:=b%r) (remainder_width hr a) (remainder_width hr b) e
  have eq : r*(a/r)=r*(b/r) := congrArg (r*·) dr.1
  have :=Nat.mod_add_div a r;have :=Nat.mod_add_div b r;omega

theorem kept_disjoint {r t j i : ℕ} (hr : 0<r) (hj : j<t+1) :
    kept r i≠rowStart r t+r+j := by
  rw [kept_decomp hr];intro e
  have :=row_unique (r:=r) (t:=i/r) (s:=t) (u:=i%r) (v:=r+j) (remainder_width hr i) (by omega : r+j<r+t+1)
    (show rowStart r (i/r)+i%r=rowStart r t+(r+j) by omega)
  have :=Nat.mod_lt i hr;omega

theorem embed_low {r t i : ℕ} (hr : 0<r) (h : i<r*(t+1)) :
    embed r t i=kept r i := by
  have lt : i/r<t+1 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using h)
  rw [embed,kept,min_eq_right (by omega)]
theorem embed_high {r t i : ℕ} (hr : 0<r) (h : r*t≤ i) :
    embed r t i=i+tri t := by
  have le : t≤ i/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using h)
  rw [embed,min_eq_left le]

end Conjectures.ColumnDeletion

/-! # Coupling two vacancy maps while an entire triangular row is processed -/

namespace Conjectures.ColumnDeletion

theorem match_moves {w v : Word} {a b l : ℕ} {f : ℕ → ℕ}
    (init : ∀ x,vacancy w a x=f (vacancy v b x))
    (labels : ∀ j<l,w (a+j)=v (b+j)) :
    ∀ j≤l, ∀ x,vacancy w (a+j) x=f (vacancy v (b+j) x) := by
  intro j;induction j with
  | zero => intro _ x;exact init x
  | succ j ih =>
    intro le x
    change vacancy w (a+j) (skip (w (a+j)) x)=f (vacancy v (b+j) (skip (v (b+j)) x))
    rw [labels j (by omega)];exact ih (by omega) _

theorem constant_moves {w : Word} {a l k : ℕ} (h : ∀ j<l,w (a+j)=k) :
    ∀ j≤l, ∀ x,vacancy w (a+j) x=vacancy w a (if x<k then x else x+j) := by
  intro j;induction j with
  | zero => intro _ x;simp
  | succ j ih =>
    intro le x
    change vacancy w (a+j) (skip (w (a+j)) x)=_
    rw [h j (by omega),ih (by omega),skip]
    by_cases lt : x<k
    · simp [lt]
    · simp [lt,show ¬x+1<k by omega];congr 1;omega

theorem short_labels {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) (t : ℕ) :
    ∀ j<r*(t+1),erase r w j≤t := by
  intro j hj
  have q : j/r<t+1 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)
  exact le_trans (by simpa only [erase,kept_decomp hr] using (h (j/r)).1 (j%r) (Nat.mod_lt _ hr)) (by omega)

theorem prefix_match {w : Word} {r t : ℕ} (hr : 0<r)
    (h : ∀ x,vacancy w (rowStart r t) x=embed (r+1) t (vacancy (erase r w) (r*t) x)) :
    ∀ j≤r, ∀ x,vacancy w (rowStart r t+j) x=
      embed (r+1) t (vacancy (erase r w) (r*t+j) x) := by
  apply match_moves h
  intro j hj;rw [erase,kept_at hj]

theorem insertion_boundary {r t : ℕ} {v : Word}
    (tail : ∀ x,t≤x → vacancy v (r*(t+1)) x=r*(t+1)+x) (x : ℕ) :
    embed (r+1) t (vacancy v (r*(t+1)) (if x<t+1 then x else x+(t+1)))=
      embed (r+1) (t+1) (vacancy v (r*(t+1)) x) := by
  have e : (r+1)*(t+1)=r*(t+1)+(t+1) := by ring
  by_cases h : x<t+1
  · rw [if_pos h]
    have ub:=(vacancy_bounds v (r*(t+1)) x).2
    have b : vacancy v (r*(t+1)) x<(r+1)*(t+1) := by omega
    rw [embed_low (by omega) b,embed_low (by omega) (show vacancy v (r*(t+1)) x<(r+1)*(t+1+1) by nlinarith)]
  · rw [if_neg h,tail (x+(t+1)) (by omega),tail x (by omega)]
    have a : (r+1)*t≤r*(t+1)+(x+(t+1)) := by nlinarith
    have b : (r+1)*(t+1)≤r*(t+1)+x := by omega
    rw [embed_high (by omega) a,embed_high (by omega) b,tri];omega

theorem row_match {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) (t : ℕ) :
    ∀ x,vacancy w (rowStart r t) x=embed (r+1) t (vacancy (erase r w) (r*t) x) := by
  induction t with
  | zero => intro x;simp [rowStart,vacancy,embed,tri]
  | succ t ih =>
    intro x
    have m:=prefix_match hr ih r le_rfl
    have b:=constant_moves ((h t).2) (t+1) le_rfl x
    rw [start_succ,show rowStart r t+r+t+1=(rowStart r t+r)+(t+1) by omega,b,m,
      show r*t+r=r*(t+1) by ring]
    exact insertion_boundary (vacancy_tail (short_labels hr h t)) x

theorem small_address {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w)
    (t : ℕ) {u : ℕ} (hu : u<r) :
    address w (rowStart r t+u)=kept (r+1) (address (erase r w) (r*t+u)) := by
  have word : w (rowStart r t+u)=erase r w (r*t+u) := by rw [erase,kept_at hu]
  unfold address;rw [prefix_match hr (row_match hr h t) u hu.le,word]
  apply embed_low (by omega)
  have b:=(vacancy_bounds (erase r w) (r*t+u) (erase r w (r*t+u))).2
  have a:=short_labels hr h t (r*t+u) (by nlinarith)
  nlinarith

theorem block_address {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) (t : ℕ) {j : ℕ} (hj : j<t+1) :
    address w (rowStart r t+r+j)=rowStart (r+1) t+(r+1)+j := by
  rw [address,(h t).2 j hj,constant_moves ((h t).2) j hj.le,
    if_neg (by omega : ¬t+1<t+1),prefix_match hr (row_match hr h t) r le_rfl,
    show r*t+r=r*(t+1) by ring,vacancy_tail (short_labels hr h t) (t+1+j) (by omega)]
  rw [embed_high (by omega) (show (r+1)*t≤r*(t+1)+(t+1+j) by nlinarith)]
  unfold rowStart;ring

end Conjectures.ColumnDeletion

/-! # Rank placement commutes with deletion of the triangular blocks -/

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem thin_address {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) (i : ℕ) :
    address w (kept r i)=kept (r+1) (address (erase r w) i) := by
  have m:=Nat.mod_add_div i r
  have a:=small_address hr h (i/r) (Nat.mod_lt i hr)
  rw [kept_decomp hr];simpa only [show r*(i/r)+i%r=i by omega] using a

theorem no_spare_address {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) {i : ℕ}
    (missing : ¬∃ t,address (erase r w) t=i) : ¬∃ s,address w s=kept (r+1) i := by
  rintro ⟨s,eq⟩
  obtain ⟨t,u,hu,rfl⟩:=cell_row r s
  by_cases small : u<r
  · rw [small_address hr h t small] at eq
    exact missing ⟨r*t+u,kept_inj (by omega : 0<r+1) eq⟩
  · have j : u-r<t+1 := by omega
    rw [show rowStart r t+u=rowStart r t+r+(u-r) by omega,block_address hr h t j] at eq
    exact kept_disjoint (by omega : 0<r+1) j eq.symm

theorem intertwine {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) :
    erase (r+1) (place w)=place (erase r w) := by
  funext i;unfold erase
  change place w (kept (r+1) i)=place (erase r w) i
  by_cases assigned : ∃ t,address (erase r w) t=i
  · obtain ⟨t,rfl⟩:=assigned
    rw [←thin_address hr h,place_at,place_at];rfl
  · rw [place_missing assigned,place_missing (no_spare_address hr h assigned)]

theorem placed_prefix {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w)
    {t j : ℕ} (hj : j<(r+1)*(t+1)) : place (erase r w) j≤t := by
  let v:=erase r w
  by_cases a : ∃ i,address v i=j
  · obtain ⟨i,rfl⟩:=a
    change place v (address v i)≤t
    rw [place_at]
    have bound:=short_labels hr h t
    by_cases z : i<r*(t+1)
    · exact bound i z
    · by_contra! big
      have late:=vacancy_later v (show r*(t+1)≤ i by omega) (v i)
      have tail:=vacancy_tail (w:=v) bound (v i) (by omega)
      change vacancy v i (v i)<(r+1)*(t+1) at hj
      rw [tail] at late
      have e : (r+1)*(t+1)=r*(t+1)+t+1 := by ring
      omega
  · change place v j≤t
    rw [place_missing a];omega

theorem place_layout {w : Word} {r : ℕ} (hr : 0<r) (h : Layout r w) :
    Layout (r+1) (place w) := by
  intro t;constructor
  · intro u hu
    have eq:=congrFun (intertwine hr h) ((r+1)*t+u)
    change place w (kept (r+1) ((r+1)*t+u))=_ at eq
    rw [kept_at hu] at eq;rw [eq]
    apply placed_prefix hr h
    nlinarith
  · intro j hj
    rw [←block_address hr h t hj,place_at];exact (h t).2 j hj


theorem all_layers {first : Word} (base : Layout 1 first) (eq : erase 1 first=place first)
    (n : ℕ) : Layout (n+1) (layers first n) ∧ layers first (n+1)=place (layers first n) := by
  induction n with
  | zero => exact ⟨base,eq⟩
  | succ n ih =>
    have l:=place_layout (by omega : 0<n+1) ih.1
    have e:=intertwine (by omega : 0<n+1) ih.1
    constructor
    · rwa [ih.2]
    · change erase (n+1+1) (layers first (n+1))=place (layers first (n+1))
      calc
        _=erase (n+1+1) (place (layers first n)) := by rw [ih.2]
        _=place (erase (n+1) (layers first n)) := e
        _=_ := rfl

end
end Conjectures.ColumnDeletion

/-! # The infinite triangular array of queues

Column c has c+1 slots numbered from its bottom. Removing the bottom
of column i shifts its interior downward and shifts the tops of all
higher columns one column to the left.
-/

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem advance_top (b : Board) (i c : ℕ) : advance b i c c=b (skip i c) (skip i c) := by
  simp [advance,oldCol,oldSlot]
theorem advance_interior (b : Board) (i c s : ℕ) (h : s<c) :
    advance b i c s=b c (if c=i then s+1 else s) := by
  simp [advance,oldCol,oldSlot,Nat.ne_of_lt h]

theorem valid_old (i c s : ℕ) (v : s≤c) :
    oldSlot i c s≤oldCol i c s ∧ (oldCol i c s≠i ∨ oldSlot i c s≠0) := by
  unfold oldCol oldSlot skip;split_ifs <;> omega
theorem old_inj {i c s d t : ℕ} (vs : s≤c) (vt : t≤d)
    (hc : oldCol i c s=oldCol i d t) (hs : oldSlot i c s=oldSlot i d t) :
    c=d ∧ s=t := by
  simp only [oldCol,oldSlot,skip] at hc hs
  split_ifs at * <;> omega

theorem old_surj {i c s : ℕ} (valid : s≤c) (away : c≠i ∨ s≠0) :
    ∃ d t,t≤d ∧ oldCol i d t=c ∧ oldSlot i d t=s := by
  by_cases z : i<c ∧ s=c
  · use c-1,c-1
    simp only [oldCol,oldSlot,if_pos rfl,skip]
    split_ifs <;> omega
  by_cases same : c=i
  · have lt : s-1<c := by omega
    refine ⟨c,s-1,lt.le,?_,?_⟩
    · rw [oldCol,if_neg (Nat.ne_of_lt lt)]
    · rw [oldSlot,if_neg (Nat.ne_of_lt lt),if_pos same];omega
  · use c,s
    simp only [oldCol,oldSlot,skip];split_ifs <;> omega

structure Correct (n : ℕ) (b : Board) : Prop where
  lower : ∀ c s,s≤c → n≤b c s
  covers : ∀ v,n≤v → ∃ c s,s≤c ∧ b c s=v
  unique : ∀ {c s d t},s≤c → t≤d → b c s=b d t → c=d ∧ s=t
  column : ∀ c s t,s<t → t≤c → b c s<b c t
  top : StrictMono (fun c => b c c)

theorem correct_initial : Correct 0 initial := by
  constructor
  · intros;omega
  · intro v _
    obtain ⟨c,s,sz,e⟩:=cell_row 0 v
    exact ⟨c,s,by omega,by simpa [rowStart,initial] using e.symm⟩
  · intro c s d t vs vt h
    exact row_unique (r:=0) (t:=c) (s:=d) (u:=s) (v:=t) (by omega) (by omega)
      (by simpa [rowStart,initial] using h)
  · intro c s t st _;unfold initial;omega
  · intro c d cd;change tri c+c<tri d+d;have m:=tri_mono cd.le;omega

theorem bottom_exists {n : ℕ} {b : Board} (h : Correct n b) : ∃ i,b i 0=n := by
  obtain ⟨c,s,sz,e⟩:=h.covers n le_rfl
  by_cases z : s=0
  · exact ⟨c,z ▸ e⟩
  · have :=h.column c 0 s (by omega) sz
    have :=h.lower c 0 (by omega);omega

theorem correct_step {n i : ℕ} {b : Board} (h : Correct n b) (hit : b i 0=n) :
    Correct (n+1) (advance b i) := by
  constructor
  · intro c s vs;unfold advance
    obtain ⟨v,away⟩:=valid_old i c s vs
    have l:=h.lower _ _ v
    by_contra! bad
    have eq:=h.unique v (Nat.zero_le i) (show b (oldCol i c s) (oldSlot i c s)=b i 0 by omega)
    omega
  · intro v hv
    obtain ⟨c,s,sz,eq⟩:=h.covers v (by omega)
    have away : c≠i ∨ s≠0 := by
      by_contra! z;obtain ⟨rfl,rfl⟩:=z;omega
    obtain ⟨d,t,sd,a,f⟩:=old_surj sz away
    exact ⟨d,t,sd,by simp only [advance,a,f,eq]⟩
  · intro c s d t vs vt e
    have pr:=h.unique (valid_old i c s vs).1 (valid_old i d t vt).1 e
    exact old_inj vs vt pr.1 pr.2
  · intro c s t st tc
    have sc : s<c := by omega
    rw [advance_interior b i c s sc]
    by_cases last : t=c
    · subst t;rw [advance_top]
      by_cases left : c< i
      · rw [skip,if_pos left,if_neg (by omega : c≠i)]
        exact h.column _ _ _ sc le_rfl
      · rw [skip,if_neg left]
        have hi:=h.top (Nat.lt_succ_self c)
        by_cases same : c=i
        · rw [if_pos same]
          rcases Nat.eq_or_lt_of_le (by omega : s+1≤c) with eq|lt
          · rwa [eq]
          · exact (h.column _ _ _ lt le_rfl).trans hi
        · rw [if_neg same];exact (h.column _ _ _ sc le_rfl).trans hi
    · rw [advance_interior b i c t (by omega)]
      by_cases same : c=i
      · rw [if_pos same,if_pos same];exact h.column _ _ _ (by omega) (by omega)
      · rw [if_neg same,if_neg same];exact h.column _ _ _ st tc
  · intro c d cd;change advance b i c c<advance b i d d
    rw [advance_top,advance_top];exact h.top (skip_strict i cd)


theorem choose_hits {n : ℕ} {b : Board} (h : Correct n b) : b (choose b n) 0=n := by
  have ex:=bottom_exists h
  rw [choose,dif_pos ex];exact Nat.find_spec ex

theorem board_correct (n : ℕ) : Correct n (board n) := by
  induction n with
  | zero => exact correct_initial
  | succ n ih => exact correct_step ih (choose_hits ih)
theorem hit (n : ℕ) : board n (game n) 0=n := choose_hits (board_correct n)

end
end Conjectures.ColumnDeletion

/-! # How the initial top cells encode the second deletion layer -/

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem interior_moves {n c s : ℕ} (hs : s<c) (future : n<board n c s) :
    ∃ t,t<c ∧ board (n+1) c t=board n c s := by
  change ∃ t,t<c ∧ advance (board n) (game n) c t=board n c s
  by_cases same : c=game n
  · have nz : s≠0 := by
      intro z;rw [z,same,hit] at future;omega
    use s-1
    have lt : s-1<c := by omega
    rw [advance_interior _ _ _ _ lt,if_pos same,Nat.sub_add_cancel (by omega)]
    exact ⟨lt,rfl⟩
  · exact ⟨s,hs,by rw [advance_interior _ _ _ _ hs,if_neg same]⟩

theorem interior_stays (d n c s : ℕ) (sc : s<c) (value : board n c s=n+d) :
    game (n+d)=c := by
  induction d generalizing n s with
  | zero =>
    simp only [Nat.add_zero] at value ⊢
    exact ((board_correct n).unique (Nat.zero_le (game n)) sc.le ((hit n).trans value.symm)).1
  | succ d ih =>
    obtain ⟨t,ht,e⟩:=interior_moves (n:=n) sc (by omega)
    rw [show n+d.succ=(n+1)+d by omega]
    apply ih (n+1) t ht;omega

theorem interior_label (n c s : ℕ) (sc : s<c) : game (board n c s)=c := by
  have ge:=(board_correct n).lower c s sc.le
  have e : board n c s=n+(board n c s-n) := by omega
  nth_rw 1 [e];exact interior_stays _ n c s sc e

theorem top_labels (n c : ℕ) : board n c c=kept 1 (vacancy game n c) := by
  induction n generalizing c with
  | zero => simp [board,initial,kept,vacancy,add_comm]
  | succ n ih =>
    change advance (board n) (game n) c c=kept 1 (vacancy game n (skip (game n) c))
    rw [advance_top,ih]

theorem same_letter (n : ℕ) : game (kept 1 (address game n))=game n := by
  rw [address,←top_labels]
  let c:=game n
  change game (board n c c)=c
  by_cases zero : c=0
  · have eq : board n c c=n := by
      have h : board n c 0=n := hit n
      rwa [zero] at h ⊢
    rw [eq]
  · have lt : c-1<c := by omega
    have e : board (n+1) c (c-1)=board n c c := by
      change advance (board n) c c (c-1)=_
      rw [advance_interior _ _ _ _ lt,if_pos rfl,Nat.sub_add_cancel (by omega)]
    rw [←e];exact interior_label _ _ _ lt

theorem every_top (j : ℕ) : ∃ n,address game n=j := by
  let n:=kept 1 j+1
  rcases slot_status game n j with ⟨s,_,e⟩|⟨c,e⟩
  · exact ⟨s,e⟩
  · have l:=(board_correct n).lower c c le_rfl
    rw [top_labels,e] at l
    dsimp [n] at l;omega

theorem original_placement : erase 1 game=place game := by
  funext j;obtain ⟨n,rfl⟩:=every_top j
  rw [place_at];exact same_letter n

theorem original_layout : Layout 1 game := by
  intro t;constructor
  · intro u hu
    have e : rowStart 1 t+u=kept 1 t := by simp [rowStart,kept,show u=0 by omega]
    rw [e]
    obtain ⟨n,hn⟩:=every_top t
    have lower:=(vacancy_bounds game n (game n)).1
    change game n≤address game n at lower
    rwa [←hn,same_letter]
  · intro j hj
    have e : rowStart 1 t+1+j=board 0 (t+1) j := by
      change rowStart 1 t+1+j=tri (t+1)+j
      unfold rowStart;rw [tri];ring
    rw [e];exact interior_label 0 (t+1) j hj

theorem hasler_sada (r : ℕ) : Layout (r+1) (layers game r) :=
  (all_layers original_layout original_placement r).1

end
end Conjectures.ColumnDeletion

/-! # A376239. Every iterated triangular deletion has the predicted runs

Both sequence indices and column numbers are converted here to the
one-based conventions of Ali Sada and M. F. Hasler.
-/

namespace Conjectures.ColumnDeletion
noncomputable section


theorem all_runs (r k : ℕ) (hr : 1≤r) (hk : 2≤k) :
    (∀ u<r,entry r (firstOfRun r k-r+u)<k) ∧
    (∀ j<k-1,entry r (firstOfRun r k+j)=k) := by
  let t:=k-2
  have ek : k=t+2 := by dsimp [t];omega
  have start : firstOfRun r k=rowStart r t+r+1 := by
    unfold firstOfRun rowStart
    rw [ek,show t+2-1=t+1 by omega,show t+2-2=t by omega];ring
  have h:=hasler_sada (r-1)
  rw [show r-1+1=r by omega] at h
  constructor
  · intro u hu
    rw [entry,start,show rowStart r t+r+1-r+u-1=rowStart r t+u by omega]
    have b:=(h t).1 u hu;omega
  · intro j hj
    rw [entry,start,show rowStart r t+r+1+j-1=rowStart r t+r+j by omega,
      (h t).2 j (by omega)]
    omega

end
end Conjectures.ColumnDeletion

/-! # A376238. The triangular subsequence and all its deletion layers -/

namespace Conjectures.ColumnDeletion
noncomputable section

theorem triangular_readout (n : ℕ) (hn : 1≤n) : entry 2 n=entry 1 (n*(n+1)/2) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have a:=tri_closed (t+1)
  have e : (t+1)*(t+1+1)/2=tri (t+1) := by omega
  change game (kept 1 t)+1=game (((t+1)*(t+1+1)/2)-1)+1
  rw [e,tri];simp [kept,add_comm]

theorem companion : (∀ n,1≤n → entry 2 n=entry 1 (n*(n+1)/2)) ∧
    ∀ r k,2≤r → 2≤k →
      (∀ u<r,entry r (firstOfRun r k-r+u)<k) ∧
      (∀ j<k-1,entry r (firstOfRun r k+j)=k) :=
  ⟨triangular_readout,fun r k hr hk => all_runs r k (by omega) hk⟩

end
end Conjectures.ColumnDeletion

theorem OMA.solution : type_of% @OMA.S_oeis_a376238.main := Conjectures.ColumnDeletion.companion
