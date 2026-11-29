import OMAStatements.S_oeis_a358035

/-!
The disorder number of the Aztec diamond (Sela Fried, OEIS A358035).
The geometric potential proof uses the quadrant decomposition of the
maximum rectilinear traveling-salesman problem of Barvinok, Fekete,
Johnson, Tamir, Woeginger and Woodroofe. Fried and Yuan's rectangle
results concern products of paths. The present graph is the side-adjacency
graph of all cells in the Aztec diamond.
-/

namespace OMA.S_oeis_a358035

lemma taxi_nonneg (p q : ℤ × ℤ) : 0≤taxi p q := by dsimp [taxi]; positivity
lemma taxi_symm (p q : ℤ × ℤ) : taxi p q=taxi q p := by
  unfold taxi; rw [abs_sub_comm p.1,abs_sub_comm p.2]
lemma taxi_tri (p q r : ℤ × ℤ) : taxi p r≤taxi p q+taxi q r := by
  have a:=abs_sub_le p.1 q.1 r.1
  have b:=abs_sub_le p.2 q.2 r.2
  unfold taxi;omega

lemma asc {n : ℕ} (f : ℤ → ℤ × ℤ)
    (line : ∀ a b, taxi (f a) (f b)=|a-b|) (x : ℤ) (s : ℕ)
    (ok : ∀ z, x≤z → z≤x+(s:ℤ) → mag (f z).1+mag (f z).2 < (n:ℤ)) :
    ∃ w : (graph n).Walk ⟨f x,ok _ le_rfl (by omega)⟩
      ⟨f (x+s),ok _ (by omega) le_rfl⟩, w.length=s := by
  induction s with
  | zero =>
    let z : V n:=⟨f x,ok _ le_rfl (by omega)⟩
    have e : z=(⟨f (x+(0:ℕ)),ok _ (by omega) le_rfl⟩:V n) := by apply Subtype.ext; simp [z]
    exact ⟨(SimpleGraph.Walk.nil (G:=graph n) (u:=z)).copy rfl e,by simp⟩
  | succ s ih =>
    obtain ⟨w,hw⟩:=ih (fun z lo hi=>ok z lo (by omega))
    have e : (graph n).Adj (⟨f (x+s),ok _ (by omega) (by omega)⟩:V n)
        ⟨f (x+(s.succ:ℕ)),ok _ (by omega) le_rfl⟩ := by
      change taxi _ _=1
      rw [line]
      have b : (x+(s:ℤ))-(x+(s.succ:ℕ))=(-1:ℤ) := by omega
      rw [b];decide
    exact ⟨w.concat e,by simp [hw]⟩

lemma segment {n : ℕ} (f : ℤ → ℤ × ℤ) (line : ∀ a b,taxi (f a) (f b)=|a-b|)
    (a b : ℤ) (ha : mag (f a).1+mag (f a).2<(n:ℤ))
    (hb : mag (f b).1+mag (f b).2<(n:ℤ))
    (ok : ∀ z,min a b≤z → z ≤ max a b → mag (f z).1+mag (f z).2<(n:ℤ)) :
    ∃ w : (graph n).Walk ⟨f a,ha⟩ ⟨f b,hb⟩,(w.length:ℤ)=|a-b| := by
  have forward (x y : ℤ) (lo : x≤y) (e₁ : mag (f x).1+mag (f x).2<(n:ℤ))
      (e₂ : mag (f y).1+mag (f y).2<(n:ℤ))
      (good : ∀ z,x≤z → z≤y → mag (f z).1+mag (f z).2<(n:ℤ)) :
      ∃ w : (graph n).Walk ⟨f x,e₁⟩ ⟨f y,e₂⟩,(w.length:ℤ)=y-x := by
    let d:=(y-x).toNat
    have hd : (d:ℤ)=y-x := by dsimp [d];omega
    obtain ⟨w,hw⟩:=asc f line x d (fun z h k=>good z h (by omega))
    have hxy : x+(d:ℤ)=y := by omega
    have eq : (⟨f (x+(d:ℤ)), good _ (by omega) (by omega)⟩:V n)=⟨f y,e₂⟩ := Subtype.ext (congrArg f hxy)
    exact ⟨w.copy rfl eq,by simpa [hw] using hd⟩
  rcases le_total a b with le|le
  · obtain ⟨w,hw⟩:=forward a b le ha hb (fun z lo hi=>ok z (by omega) (by omega))
    exact ⟨w,by rw [hw,abs_of_nonpos (by omega)];omega⟩
  · obtain ⟨w,hw⟩:=forward b a le hb ha (fun z lo hi=>ok z (by omega) (by omega))
    exact ⟨w.reverse,by rw [SimpleGraph.Walk.length_reverse,hw,abs_of_nonneg (by omega)]⟩

lemma convexMag (x y z : ℤ) (lo : min x y≤z) (hi : z ≤ max x y) :
    mag z ≤ max (mag x) (mag y) := by unfold mag;omega
lemma horiz {n : ℕ} (a b y : ℤ) (ha : mag a+mag y<(n:ℤ)) (hb : mag b+mag y<(n:ℤ)) :
    ∃ w : (graph n).Walk ⟨(a,y),ha⟩ ⟨(b,y),hb⟩,(w.length:ℤ)=|a-b| := by
  apply segment (fun x=>(x,y)) (by intro i j; simp [taxi])
  intro z lo hi; have h:=convexMag a b z lo hi
  change mag z+mag y<(n:ℤ);omega
lemma vert {n : ℕ} (a b x : ℤ) (ha : mag x+mag a<(n:ℤ)) (hb : mag x+mag b<(n:ℤ)) :
    ∃ w : (graph n).Walk ⟨(x,a),ha⟩ ⟨(x,b),hb⟩,(w.length:ℤ)=|a-b| := by
  apply segment (fun y=>(x,y)) (by intro i j;simp [taxi])
  intro z lo hi;have h:=convexMag a b z lo hi
  change mag x+mag z<(n:ℤ);omega

lemma shortest {n : ℕ} (u v : V n) : ∃ p : (graph n).Walk u v,(p.length:ℤ)=taxi u.val v.val := by
  obtain ⟨⟨a,b⟩,ha⟩:=u
  obtain ⟨⟨c,d⟩,hc⟩:=v
  change mag a+mag b<(n:ℤ) at ha
  change mag c+mag d<(n:ℤ) at hc
  rcases le_total (mag a) (mag c) with le|le
  · have ok : mag a+mag d<(n:ℤ) := by omega
    obtain ⟨p,hp⟩:=vert b d a ha ok
    obtain ⟨q,hq⟩:=horiz a c d ok hc
    exact ⟨p.append q,by simp [taxi,hp,hq,add_comm]⟩
  · have ok : mag c+mag b<(n:ℤ) := by omega
    obtain ⟨p,hp⟩:=horiz a c b ha ok
    obtain ⟨q,hq⟩:=vert b d c ok hc
    exact ⟨p.append q,by simp [taxi,hp,hq]⟩

lemma metric (n : ℕ) (u v : V n) : ((graph n).dist u v : ℤ)=taxi u.val v.val := by
  obtain ⟨p,hp⟩:=shortest u v
  have small:=SimpleGraph.dist_le p
  obtain ⟨w,hw⟩:=p.reachable.exists_walk_length_eq_dist
  suffices taxi u.val v.val≤(w.length:ℤ) by omega
  clear hp small hw p
  induction w with
  | nil => simp [taxi]
  | @cons u z v e w ih =>
    have h:=taxi_tri u.val z.val v.val
    have ee : taxi u.val z.val=1 := e
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega
end OMA.S_oeis_a358035

namespace OMA.S_oeis_a358035

abbrev Mag (n : ℕ) := (i:Fin n) × Fin (i.val+1)
abbrev Quad := Bool × Bool
abbrev Site (n : ℕ) := Quad × Mag n

def idx (b : Bool) (a : ℕ) : ℤ := if b then a else -(a:ℤ)-1
def sg (z : ℤ) : Bool := decide (0≤z)
lemma positiveMag (z : ℤ) : 0 ≤ mag z := by unfold mag;omega
lemma mag_idx (b : Bool) (a : ℕ) : mag (idx b a)=(a:ℤ) := by
  cases b <;> simp [idx,mag] <;> omega
lemma sig_idx (b : Bool) (a : ℕ) : sg (idx b a)=b := by
  cases b <;> simp [sg,idx]; omega
lemma idx_inverse (z : ℤ) : idx (sg z) (mag z).toNat=z := by
  unfold idx sg mag;split <;> simp_all; omega

def site {n : ℕ} (t : Site n) : V n :=
  ⟨(idx t.1.1 t.2.2.val,idx t.1.2 (t.2.1.val-t.2.2.val)), by
    simp only [mag_idx]
    have a:=t.2.2.isLt;have b:=t.2.1.isLt;omega⟩
def decode {n : ℕ} (p : V n) : Site n :=
  let a := (mag p.val.1).toNat
  let b := (mag p.val.2).toNat
  ((sg p.val.1,sg p.val.2),⟨⟨a+b,by
    have e:=p.property; have x:=positiveMag p.val.1;have y:=positiveMag p.val.2
    dsimp [a,b];omega⟩,⟨a,by change a<a+b+1;omega⟩⟩)

lemma decode_site {n : ℕ} (s : Site n) : decode (site s)=s := by
  obtain ⟨⟨a,b⟩,⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩:=s
  change j < i+1 at hj
  unfold decode site
  simp only [sig_idx,mag_idx,Int.toNat_natCast]
  congr 1
  apply Sigma.ext
  · apply Fin.ext;change (mag (idx a j)).toNat+(mag (idx b (i-j))).toNat=i; rw [mag_idx,mag_idx]; simp; omega
  · apply Fin.heq_ext_iff (by
      change (mag (idx a j)).toNat+(mag (idx b (i-j))).toNat+1=i+1
      rw [mag_idx,mag_idx];simp;omega) |>.2
    rfl

lemma site_decode {n : ℕ} (p : V n) : site (decode p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · exact idx_inverse _
  · change idx (sg p.val.2) (((mag p.val.1).toNat+(mag p.val.2).toNat)-(mag p.val.1).toNat)=p.val.2
    rw [Nat.add_sub_cancel_left,idx_inverse]

def equivSite (n:ℕ) : Site n ≃ V n := ⟨site,decode,decode_site,site_decode⟩
noncomputable instance (n : ℕ) : Fintype (V n) := Fintype.ofEquiv (Site n) (equivSite n)
def center (n : ℕ) (hn : 0<n) : Mag n := ⟨⟨0,hn⟩,0⟩
def radius {n : ℕ} (p:V n) : ℤ := mag p.val.1+mag p.val.2+1
lemma rad_pos {n : ℕ} (p:V n) : 1≤radius p := by
  have a:=positiveMag p.val.1;have b:=positiveMag p.val.2; unfold radius;omega
lemma site_rad {n : ℕ} (q:Quad) (m:Mag n) : radius (site (q,m))=(m.1.val:ℤ)+1 := by
  change mag (idx q.1 m.2.val)+mag (idx q.2 (m.1.val-m.2.val))+1=_
  rw [mag_idx,mag_idx]; have e:=m.2.isLt;omega
lemma center_rad {n : ℕ} (hn : 0<n) (q:Quad) : radius (site (q,center n hn))=1 := by rw [site_rad];rfl

lemma nodup_sum {α : Type*} [Fintype α] [DecidableEq α] (l:List α) (hl:l.Nodup)
    (all : ∀ a:α,a∈l) (f:α→ℤ) : (l.map f).sum=∑a,f a := by
  have e : l.toFinset=Finset.univ := by ext a;simp [all]
  rw [←e,List.sum_toFinset _ hl]

lemma total {n : ℕ} (l : List (V n)) (ord : Order l) :
    3*(l.map radius).sum=4*(n:ℤ)^3+6*(n:ℤ)^2+2*n := by
  classical
  rw [nodup_sum l ord.1 ord.2, ← (equivSite n).sum_comp]
  change 3 * (∑ s : Quad × Mag n,radius (site s))=_
  rw [Fintype.sum_prod_type]
  simp only [site_rad]
  have inner : (∑ m : Mag n, ((m.1.val:ℤ)+1))=∑ i ∈ Finset.range n,((i:ℤ)+1)^2 := by
    rw [Fintype.sum_sigma]
    simp [pow_two]
    exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>((i:ℤ)+1)*((i:ℤ)+1)) n
  rw [show (∑ q : Quad,∑ m : Mag n,((m.1.val:ℤ)+1))=4*(∑ m : Mag n,((m.1.val:ℤ)+1)) by
    simp [Fintype.card_prod]]
  rw [inner]
  clear l ord inner
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ];push_cast
    nlinarith

end OMA.S_oeis_a358035

namespace OMA.S_oeis_a358035

def loss {n:ℕ} (u v : V n) : ℤ := radius u+radius v-taxi u.val v.val
def color {n:ℕ} (u:V n) : Bool := (sg u.val.1 == sg u.val.2)
lemma boundAxis (a b : ℤ) : |a-b| ≤ mag a+mag b+1 := by unfold mag;rw [abs_le];omega
lemma boundSame (a b : ℤ) (h : sg a=sg b) : |a-b| ≤ mag a+mag b := by
  unfold sg at h; unfold mag; rw [abs_le];by_cases q:0≤a <;> by_cases p:0≤b <;> simp_all <;> omega
lemma differentAxis (a b : ℤ) (h:sg a≠sg b) : |a-b|=mag a+mag b+1 := by
  unfold sg at h;unfold mag;by_cases q:0≤a <;> by_cases p:0≤b <;> simp_all <;>
    rw [abs_eq_max_neg] <;> omega
lemma loss_nonnegative {n} (u v:V n) : 0≤loss u v := by
  have a:=boundAxis u.val.1 v.val.1; have b:=boundAxis u.val.2 v.val.2
  unfold loss radius taxi;omega
lemma loss_cross {n} (u v:V n) (h:color u≠color v) : 1≤loss u v := by
  have a:=boundAxis u.val.1 v.val.1;have b:=boundAxis u.val.2 v.val.2
  by_cases x:sg u.val.1=sg v.val.1
  · have small:=boundSame _ _ x; unfold loss radius taxi;omega
  · have y:sg u.val.2=sg v.val.2 := by
      have table : ∀ a b c d : Bool,(a==b)≠(c==d) → a≠c → b=d := by decide
      exact table _ _ _ _ h x
    have small:=boundSame _ _ y;unfold loss radius taxi;omega
lemma opposite {n} (q r:Quad) (i j:Mag n) (hx:q.1≠r.1) (hy:q.2≠r.2) :
  loss (site (q,i)) (site (r,j))=0 := by
  have x:=differentAxis (site (q,i)).val.1 (site (r,j)).val.1 (by simpa [site,sig_idx] using hx)
  have y:=differentAxis (site (q,i)).val.2 (site (r,j)).val.2 (by simpa [site,sig_idx] using hy)
  unfold loss radius taxi;omega
def lastV {α} (v:α) : List α → α
  | [] => v
  | w::t => lastV w t
def losses {n} (v:V n) : List (V n) → ℤ
  | [] => 0
  | w::t => loss v w + losses w t
lemma nonnegLosses {n} (v:V n) (l) : 0≤losses v l := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (loss_nonnegative v x) (ih x)
lemma color_constant {n} (v:V n) (l) (h : losses v l=0) :
    ∀ w∈v::l,color v=color w := by
  induction l generalizing v with
  | nil => simp
  | cons x xs ih =>
    have b:=nonnegLosses x xs;have a:=loss_nonnegative v x
    change loss v x+losses x xs=0 at h
    have same:color v=color x := by by_contra e;have := loss_cross _ _ e;omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · rfl
    · exact same.trans (ih x (by omega) w hw)

lemma identity {n} (v:V n) (l) :
    (lengthFrom (graph n).dist v l : ℤ) + radius v + radius (lastV v l) + losses v l =
      2*((v::l).map radius).sum := by
  induction l generalizing v with
  | nil => simp [lengthFrom,lastV,losses];ring
  | cons x xs ih =>
    have h:=ih x
    simp only [List.map_cons,List.sum_cons] at h ⊢
    change ((graph n).dist v x + lengthFrom (graph n).dist x xs : ℕ) + radius v +
      radius (lastV x xs) + (loss v x+losses x xs) = _
    rw [Nat.cast_add,metric]
    unfold loss;omega

lemma upper {n} (hn:0<n) (v:V n) (l) (ord:Order (v::l)) :
  (lengthFrom (graph n).dist v l:ℤ) ≤ 2*((v::l).map radius).sum-3 := by
  have a:=rad_pos v; have b:=rad_pos (lastV v l); have c:=nonnegLosses v l
  have h:=identity v l
  suffices losses v l≠0 by omega
  intro zero
  have same:=color_constant v l zero
  have NE:=same _ (ord.2 (site ((true,true),center n hn)))
  have NW:=same _ (ord.2 (site ((false,true),center n hn)))
  have e : color (site ((true,true),center n hn)) ≠ color (site ((false,true),center n hn)) := by
    simp [color,site,sig_idx]
  exact e (NE.symm.trans NW)
end OMA.S_oeis_a358035

namespace OMA.S_oeis_a358035

def weave {n} (q r : Quad) (c : Mag n) : List (Mag n) → List (V n) → List (V n)
  | [], l => site (r,c)::l
  | m::t, l => site (r,m)::site (q,m)::weave q r c t l

def ne : Quad := (true,true)
def sw : Quad := (false,false)
def nw : Quad := (false,true)
def se : Quad := (true,false)
noncomputable def rest {n : ℕ} (c:Mag n) := (Finset.univ.erase c).toList
def route {n} (c : Mag n) (l:List (Mag n)) :=
  site (ne,c)::weave ne sw c l (site (nw,c)::weave nw se c l [])

lemma weave_length {n} (q r:Quad) (c:Mag n) (t l) :
    (weave q r c t l).length=2*t.length+1+l.length := by
  induction t with
  | nil => simp [weave,add_comm]
  | cons m t ih => simp [weave,ih];omega
lemma weave_mem {n} (q r:Quad) (c:Mag n) (t l) (v:V n) :
    v∈weave q r c t l ↔ v=site (r,c) ∨ v∈l ∨ ∃ m∈t,v=site (r,m) ∨ v=site (q,m) := by
  induction t with
  | nil => simp [weave]
  | cons a t ih => simp only [weave,List.mem_cons,ih]; aesop
lemma covers {n} (c:Mag n) (p:V n) : p∈route c (rest c) := by
  classical
  obtain ⟨⟨⟨a,b⟩,m⟩,rfl⟩:=(equivSite n).surjective p
  change site ((a,b),m)∈route c (rest c)
  have mcase : m=c ∨ m∈rest c := by by_cases h:m=c <;> simp_all [rest]
  rcases mcase with rfl|hm
  · cases a <;> cases b <;> simp [route,weave_mem,ne,nw,sw,se]
  · cases a <;> cases b <;> simp only [route,List.mem_cons,weave_mem,List.not_mem_nil,ne,nw,sw,se] <;> aesop
lemma valid {n} (c:Mag n) : Order (route c (rest c)) := by
  classical
  let l:=route c (rest c)
  have all : ∀ p:V n,p∈l:=covers c
  have un : l.toFinset=Finset.univ := by ext p;simp [all]
  have card : Fintype.card (V n)=4*Fintype.card (Mag n) := by
    rw [←Fintype.card_congr (equivSite n)]
    simp [Site,Quad,Fintype.card_prod]
  have size : (rest c).length+1=Fintype.card (Mag n) := by
    rw [rest,Finset.length_toList];exact Finset.card_erase_add_one (Finset.mem_univ c)
  have hl : l.length=Fintype.card (V n) := by
    simp [l,route,weave_length];omega
  refine ⟨?_,all⟩
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(l:Multiset (V n)))).mp
  change l.toFinset.card=l.length
  rw [un,Finset.card_univ,hl]

lemma sweep {n} (q r : Quad) (c : Mag n) (x : q.1≠r.1) (b : q.2≠r.2) (m:Mag n) (t l) :
    losses (site (q,m)) (weave q r c t l)=losses (site (r,c)) l ∧
    lastV (site (q,m)) (weave q r c t l)=lastV (site (r,c)) l := by
  induction t generalizing m with
  | nil => simp [weave,losses,lastV,opposite q r m c x b]
  | cons z t ih =>
    obtain ⟨i,j⟩:=ih z
    simp [weave,losses,lastV,opposite q r m z x b,opposite r q z z x.symm b.symm,i,j]

lemma exactRoute {n} (hn:0<n) (t:List (Mag n)) :
    (length (graph n).dist (route (center n hn) t):ℤ)=2*((route (center n hn) t).map radius).sum-3 := by
  let o:=center n hn
  let finish:=weave nw se o t []
  have h₁:=sweep ne sw o (by decide) (by decide) o t (site (nw,o)::finish)
  have h₂:=sweep nw se o (by decide) (by decide) o t []
  have e:loss (site (sw,o)) (site (nw,o))=1 := by rfl
  have id:=identity (site (ne,o)) (weave ne sw o t (site (nw,o)::finish))
  change (lengthFrom (graph n).dist (site (ne,o)) (weave ne sw o t (site (nw,o)::finish)):ℤ) =
    2*((route o t).map radius).sum-3
  change _ + radius (site (ne,o)) + radius _ + _ = 2*((route o t).map radius).sum at id
  rw [h₁.1,h₁.2] at id
  change _ + radius (site (ne,o)) + radius (lastV (site (nw,o)) finish) +
    (loss (site (sw,o)) (site (nw,o))+losses (site (nw,o)) finish) = _ at id
  rw [show lastV (site (nw,o)) finish=site (se,o) from h₂.2,
    show losses (site (nw,o)) finish=0 from h₂.1,e,center_rad,center_rad] at id
  omega
end OMA.S_oeis_a358035

namespace OMA.S_oeis_a358035

lemma normalized {n} (hn:0<n) (l:List (V n)) (hl:Order l) :
  (((8*n^3+12*n^2+4*n)/3-3:ℕ):ℤ)=2*(l.map radius).sum-3 := by
  let num := 8*n^3+12*n^2+4*n
  have a:= total l hl
  have e : (num:ℤ)=6*(l.map radius).sum := by dsimp [num];linarith
  have b : 9≤num := by
    have hn1:1≤ n^2 := Nat.one_le_pow _ _ hn
    dsimp [num];omega
  change ((num/3-3:ℕ):ℤ)=_
  omega

theorem result : Statement := by
  refine ⟨metric,?_⟩
  intro n hn
  let c:=center n hn
  let w:=route c (rest c)
  have hw: Order w:= valid c
  have value := normalized hn w hw
  constructor
  · refine ⟨w,hw,?_⟩
    have e : (length (graph n).dist w:ℤ)=2*(w.map radius).sum-3:=exactRoute hn (rest c)
    omega
  · rintro m ⟨l,hl,rfl⟩
    have val := normalized hn l hl
    cases l with
    | nil => simp [length]
    | cons h t =>
      have u:=upper hn h t hl
      change lengthFrom (graph n).dist h t ≤ _
      omega
end OMA.S_oeis_a358035

theorem OMA.solution : type_of% @OMA.S_oeis_a358035.main := OMA.S_oeis_a358035.result
