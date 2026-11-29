import OMAStatements.S_oeis_a309156

namespace OMA.S_oeis_a309156

/-- The ones of e are enumerated by x. -/
structure JumpCode (c : ℕ) (a x e : ℕ → ℕ) : Prop where
  start : x 0=c
  bit : ∀ j, e j≤1
  ones : ∀ j, e j=1 ↔ ∃ i, x i=j
  position : ∀ i, a i=x i+i+2
  step : ∀ i, x (i+1)=x i+2+e i+e (2*i)+e (2*i+1)

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156
open Finset

private theorem spaced {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) {i j : ℕ} (ij : i<j) :
    a i + 3 ≤ a j := by
  have h1 := h.b_mono ij
  have h2 := h.b_mono (show 2*i < 2*i+1 by omega)
  have h3 := h.b_mono (show 2*i+1 < 2*j by omega)
  rw [h.equation_row i,h.equation_row j]
  omega

private theorem not_adjacent {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) (i j : ℕ) :
    a i + 1 ≠ a j := by
  intro e
  by_cases w : i<j
  · have := spaced h w
    omega
  · have := h.a_mono.monotone (Nat.le_of_not_gt w)
    omega

private theorem before_rank {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) {i j : ℕ}
    (hij : b j+1=a i) : a i = i+j+2 := by
  have apos (k : ℕ) : 1≤a k := by
    have := h.b_mono.monotone (Nat.zero_le k)
    rw [h.b_zero] at this
    rw [h.equation_row k]
    omega
  have bpos (k : ℕ) : 1≤b k := h.b_zero ▸ h.b_mono.monotone (Nat.zero_le k)
  have split : Ico 1 (a i) = (range i).image a ∪ (range (j+1)).image b := by
    ext t
    simp only [mem_Ico, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨ht,ht'⟩
      by_cases w : ∃ k, a k=t
      · obtain ⟨k,rfl⟩ := w
        exact Or.inl ⟨k,h.a_mono.lt_iff_lt.mp ht',rfl⟩
      · obtain ⟨k,rfl⟩ := not_not.mp (mt (h.partition_pos t ht).mpr w)
        exact Or.inr ⟨k,by have := h.b_mono.le_iff_le.mp (show b k≤b j by omega); omega,rfl⟩
    · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
      · exact ⟨apos k,h.a_mono hk⟩
      · exact ⟨bpos k,by have := h.b_mono.monotone (show k≤j by omega); omega⟩
  have dis : Disjoint ((range i).image a) ((range (j+1)).image b) := by
    rw [Finset.disjoint_left]
    intro z za zb
    obtain ⟨k,_,rfl⟩ := mem_image.mp za
    obtain ⟨l,_,hl⟩ := mem_image.mp zb
    exact (h.partition_pos (a k) (apos k)).mp ⟨k,rfl⟩ ⟨l,hl⟩
  have cnt := congrArg Finset.card split
  rw [card_union_of_disjoint dis, card_image_of_injective _ h.a_mono.injective,
    card_image_of_injective _ h.b_mono.injective, card_range,card_range,Nat.card_Ico] at cnt
  omega

theorem coding {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) :
    ∃ x e : ℕ → ℕ, JumpCode c a x e := by
  have blower (i : ℕ) : i+1≤b i := by
    induction i with
    | zero => simp [h.b_zero]
    | succ i ih =>
      have hi : b i < b (i+1) := h.b_mono (Nat.lt_succ_self i)
      change i+1+1 ≤ b (i+1)
      omega
  have apos (i : ℕ) : i+2 ≤ a i := by
    have h1 := blower i
    have h2 := blower (2*i)
    rw [h.equation_row i]
    omega
  have skipped (j v : ℕ) (hv : b j < v) (hv' : v < b (j+1)) : ∃ i, a i=v := by
    apply (h.partition_pos v (by omega)).mpr
    rintro ⟨l,rfl⟩
    have := h.b_mono.lt_iff_lt.mp hv
    have := h.b_mono.lt_iff_lt.mp hv'
    omega
  have small (j : ℕ) : b (j+1) ≤ b j+2 := by
    by_contra! hn
    obtain ⟨i,hi⟩ := skipped j (b j+1) (by omega) (by omega)
    obtain ⟨l,hl⟩ := skipped j (b j+2) (by omega) (by omega)
    exact not_adjacent h i l (by omega)
  let x := fun i => a i-i-2
  let e := fun j => b (j+1)-b j-1
  have xpos (i : ℕ) : a i=x i+i+2 := by dsimp [x]; have := apos i; omega
  have bsucc (j : ℕ) : b (j+1)=b j+1+e j := by
    dsimp [e]; have hj : b j < b (j+1) := h.b_mono (Nat.lt_succ_self j); omega
  refine ⟨x,e,?_,?_,?_,xpos,?_⟩
  · have hz := h.equation_row 0
    simp [h.b_zero] at hz
    have := xpos 0
    omega
  · intro j
    have := small j
    have := bsucc j
    omega
  · intro j
    constructor
    · intro hj
      have := bsucc j
      obtain ⟨i,hi⟩ := skipped j (b j+1) (by omega) (by omega)
      have := before_rank h hi.symm
      exact ⟨i,by have := xpos i; omega⟩
    · rintro ⟨i,hi⟩
      have ai := apos i
      obtain ⟨l,hl⟩ : ∃ l, b l=a i-1 := by
        apply not_not.mp
        intro hn
        obtain ⟨k,hk⟩ := (h.partition_pos (a i-1) (by omega)).mpr hn
        exact not_adjacent h k i (by omega)
      have hl' : b l+1=a i := by omega
      have := before_rank h hl'
      have := xpos i
      have eq : l=j := by omega
      subst l
      have neq : b (j+1)≠a i := fun hb =>
        (h.partition_pos (a i) (by omega)).mp ⟨i,rfl⟩ ⟨j+1,hb⟩
      have := h.b_mono (Nat.lt_succ_self j)
      have := small j
      have := bsucc j
      omega
  · intro i
    have h0 := h.equation_row i
    have h1 := h.equation_row (i+1)
    rw [show 2*(i+1) = (2*i+1)+1 by omega] at h1
    have := bsucc i
    have := bsucc (2*i)
    have := bsucc (2*i+1)
    have := xpos i
    have := xpos (i+1)
    omega
end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

theorem code_mono {c a x e} (h : JumpCode c a x e) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i; have := h.step i; omega

theorem code_growth {c a x e} (h : JumpCode c a x e) : ∀ n, 2*n+c≤x n := by
  intro n; induction n with
  | zero => simp [h.start]
  | succ n ih => have := h.step n; omega

theorem code_period {c a x e} (h : JumpCode c a x e) (rec : Recurrent a) :
    ∃ N d v : ℕ, 0<d ∧ 0<v ∧ ∀ n, N≤n → x (n+d)=x n+v := by
  obtain ⟨k,hk,r,N,hr⟩ := rec
  let g (n : ℕ) := a (n+1)-a n
  have hg (n : ℕ) : a (n+1)=a n+g n := by
    dsimp [g]; have := h.step n; have := h.position n; have := h.position (n+1); omega
  have hgd (n : ℕ) : x (n+1)+1=x n+g n := by
    have := hg n; have := h.position n; have := h.position (n+1); omega
  have hgb (n : ℕ) : g n<7 := by
    have := hgd n; have := h.step n
    have := h.bit n; have := h.bit (2*n); have := h.bit (2*n+1); omega
  have diff (n : ℕ) : (a (n+1):ℝ)-(a n:ℝ)=(g n:ℝ) := by rw [hg]; push_cast; ring
  have recur (n : ℕ) (hn : N≤n) :
      (g (n+k):ℝ)=∑ j : Fin k, r j*(g (n+j.val):ℝ) := by
    rw [←diff,show n+k+1=n+1+k by omega,hr _ (by omega),hr _ hn,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←diff,show n+1+j.val=n+j.val+1 by omega]; ring
  let S (i : ℕ) (j : Fin k) : Fin 7 := ⟨g (N+i+j.val),hgb _⟩
  have det (i j : ℕ) (eq : S i=S j) : S (i+1)=S (j+1) := by
    have he (l : Fin k) : g (N+i+l.val)=g (N+j+l.val) := congrArg Fin.val (congrFun eq l)
    funext l; apply Fin.ext
    change g (N+(i+1)+l.val)=g (N+(j+1)+l.val)
    by_cases hl : l.val+1<k
    · simpa only [Nat.add_assoc,Nat.add_comm 1 l.val] using he ⟨l.val+1,hl⟩
    · have hl' : 1+l.val=k := by omega
      rw [show N+(i+1)+l.val=(N+i)+k by omega,show N+(j+1)+l.val=(N+j)+k by omega]
      have p := recur (N+i) (by omega)
      have q := recur (N+j) (by omega)
      simp_rw [he] at p
      exact_mod_cast p.trans q.symm
  obtain ⟨i,j,hij,eq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f:=S) (fun _ => Set.mem_univ _)
  have all (n : ℕ) : S (i+n)=S (j+n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih => exact det _ _ ih
  have gv (n : ℕ) : g (N+i+n)=g (N+j+n) := by
    simpa [S,Nat.add_assoc] using congrArg Fin.val (congrFun (all n) ⟨0,hk⟩)
  have lt := code_mono h (show N+i<N+j by omega)
  refine ⟨N+i,j-i,x (N+j)-x (N+i),by omega,by omega,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have align : N+i+m+(j-i)=N+j+m := by omega
  rw [align]
  clear hn align
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have l := hgd (N+i+m)
    have u := hgd (N+j+m)
    have d := gv m
    change x (N+j+m+1)=x (N+i+m+1)+(x (N+j)-x (N+i))
    omega

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

structure Extension (x e : ℕ → ℕ) (X E : ℤ → ℤ) : Prop where
  strict : StrictMono X
  bit : ∀ j, 0 ≤ E j ∧ E j ≤ 1
  ones : ∀ j, E j=1 ↔ ∃ i, X i=j
  step : ∀ i, X (i+1)=X i+2+E i+E (2*i)+E (2*i+1)
  agrees : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → X n=(x n:ℤ) ∧ E n=(e n:ℤ)

private theorem farIndex (i : ℤ) (T p : ℕ) (hp : 0 < p) :
    ∃ k n : ℕ, T ≤ n ∧ (n:ℤ)=i+k*p := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((T:ℤ)-i)
  have l : (k:ℤ) ≤ k*(p:ℤ) := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p by omega) (Int.natCast_nonneg k)
  refine ⟨k,(i+k*p).toNat,by omega,by omega⟩

private theorem drift_iter (f : ℤ → ℤ) (p u : ℤ) (h : ∀ i, f (i+p)=f i+u)
    (i : ℤ) (k : ℕ) : f (i+k*p)=f i+k*u := by
  induction k with
  | zero => simp
  | succ k ih => 
    push_cast
    rw [show i+((k:ℤ)+1)*p=(i+k*p)+p by ring,h,ih]; ring

theorem make_extension {c a x e} (h : JumpCode c a x e) (r : Recurrent a) :
    ∃ X E : ℤ → ℤ, Extension x e X E := by
  classical
  obtain ⟨N,d,v,hd,hv,hp⟩ := code_period h r
  have iter (n k : ℕ) (hn : N ≤ n) : x (n+k*d)=x n+k*v := by
    induction k with
    | zero => simp
    | succ k ih => 
      rw [show n+(k+1)*d=(n+k*d)+d by ring,hp _ (by omega),ih]; ring
  let Val (i z : ℤ) := ∃ k n : ℕ, N ≤ n ∧ (n:ℤ)=i+k*d ∧ (x n:ℤ)=z+k*v
  have ex (i : ℤ) : ∃ z, Val i z := by
    obtain ⟨k,n,hn,eq⟩ := farIndex i N d hd
    exact ⟨(x n:ℤ)-k*v,k,n,hn,eq,by ring⟩
  have unique {i z w : ℤ} (hz : Val i z) (hw : Val i w) : z=w := by
    obtain ⟨k,n,hn,hn',hz'⟩ := hz
    obtain ⟨l,m,hm,hm',hw'⟩ := hw
    have eq : n+l*d=m+k*d := by exact_mod_cast (show (n:ℤ)+l*d=m+k*d by omega)
    have b := congrArg x eq
    rw [iter _ _ hn,iter _ _ hm] at b
    exact_mod_cast (show z=w by omega)
  let X (i : ℤ) := Classical.choose (ex i)
  have hx (i : ℤ) : Val i (X i) := Classical.choose_spec (ex i)
  have base (n : ℕ) (hn : N ≤ n) : X n=x n := by
    apply unique (hx _)
    exact ⟨0,n,hn,by simp,by simp⟩
  have xd (i : ℤ) : X (i+d)=X i+v := by
    apply unique (hx _)
    obtain ⟨k,n,hn,hn',hz'⟩ := hx i
    refine ⟨k,n+d,by omega,by push_cast; omega,?_⟩
    rw [hp n hn]; push_cast; omega
  have xi := drift_iter X d v xd
  have xm : StrictMono X := by
    apply strictMono_int_of_lt_succ
    intro i
    obtain ⟨k,n,hn,hn'⟩ := farIndex i N d hd
    have f := xi i k
    have g := xi (i+1) k
    rw [←hn',base n hn] at f
    rw [show i+1+k*d=((n+1:ℕ):ℤ) by push_cast; omega,base _ (by omega)] at g
    have lt : x n < x (n+1) := code_mono h (Nat.lt_succ_self n)
    omega
  let E (j : ℤ) : ℤ := if ∃ i, X i=j then 1 else 0
  have eb (j : ℤ) : 0 ≤ E j ∧ E j ≤ 1 := by dsimp [E]; split <;> omega
  have eo (j : ℤ) : E j=1 ↔ ∃ i, X i=j := by dsimp [E]; split <;> simp_all
  have ed (j : ℤ) : E (j+v)=E j+0 := by
    have eq : (∃ i, X i=j+v) ↔ ∃ i, X i=j := by
      constructor
      · rintro ⟨i,hi⟩; refine ⟨i-d,?_⟩
        have f := xd (i-d)
        rw [show i-(d:ℤ)+d=i by ring,hi] at f; omega
      · rintro ⟨i,hi⟩; exact ⟨i+d,by rw [xd,hi]⟩
    simp only [E,eq,add_zero]
  have ej (n : ℕ) (hn : x N ≤ n) : E n=e n := by
    have q : (∃ i, X i=(n:ℤ)) ↔ ∃ j, x j=n := by
      constructor
      · rintro ⟨i,hi⟩
        have l : (N:ℤ) ≤ i := by
          by_contra! hl; have := xm hl; rw [hi,base _ le_rfl] at this; omega
        refine ⟨i.toNat,?_⟩
        have b := base i.toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ i),hi] at b; omega
      · rintro ⟨j,hh⟩
        have l : N ≤ j := by by_contra! hl; have := code_mono h hl; omega
        exact ⟨j,by rw [base _ l,hh]⟩
    have o := (eo (n:ℤ)).trans (q.trans (h.ones n).symm)
    have := h.bit n; have := eb n
    omega
  refine ⟨X,E,xm,eb,eo,?_,max N (x N),fun n hn => ⟨base _ (by omega),ej _ (by omega)⟩⟩
  intro i
  obtain ⟨k,n,hn,hn'⟩ := farIndex i (max N (x N)) (d*v) (Nat.mul_pos hd hv)
  push_cast at hn'
  have xx (l : ℤ) : X (l+(k*v:ℕ)*d)=X l+(k*v:ℕ)*v := xi l (k*v)
  have ee (l : ℤ) (w : ℕ) : E (l+(w:ℤ)*v)=E l := by
    simpa using drift_iter E v 0 ed l w
  have p := xx i
  have p' := xx (i+1)
  have q := ee i (k*d)
  have q' := ee (2*i) (2*k*d)
  have q'' := ee (2*i+1) (2*k*d)
  push_cast at p p' q q' q''
  rw [show i+k*v*d=(n:ℤ) by rw [hn']; ring,base _ (by omega)] at p
  rw [show i+1+k*v*d=((n+1:ℕ):ℤ) by push_cast; rw [hn']; ring,base _ (by omega)] at p'
  rw [show i+k*d*v=(n:ℤ) by rw [hn']; ring,ej _ (by omega)] at q
  rw [show 2*i+2*k*d*v=((2*n:ℕ):ℤ) by push_cast; rw [hn']; ring,ej _ (by omega)] at q'
  rw [show 2*i+1+2*k*d*v=((2*n+1:ℕ):ℤ) by push_cast; rw [hn']; ring,ej _ (by omega)] at q''
  have s := h.step n
  omega

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

private theorem full_agree {c a x e X E} (h : JumpCode c a x e) (t : Extension x e X E) :
    ∀ n : ℕ, X n=(x n:ℤ) ∧ E n=(e n:ℤ) := by
  let P (n : ℕ) := X n=(x n:ℤ) ∧ E n=(e n:ℤ)
  have back (n : ℕ) (ih : ∀ j, n < j → P j) : P n := by
    have xs : X ((n:ℤ)+1)=x (n+1) := (ih (n+1) (by omega)).1
    have hxn := code_growth h n
    have esc (j : ℕ) (hj : n < j) : E j=e j := (ih j hj).2
    have upper : X n ≤ x n := by
      by_contra! hu
      have ei := (t.ones (X n)).mpr ⟨n,rfl⟩
      let u := (X n).toNat
      have cast : (u:ℤ)=X n := by dsimp [u]; omega
      have e1 := esc u (by omega)
      rw [cast,ei] at e1
      obtain ⟨i,hi⟩ := (h.ones u).mp (by omega)
      have l : n < i := (code_mono h).lt_iff_lt.mp (by omega)
      have le := (code_mono h).monotone (show n+1 ≤ i by omega)
      have lt := t.strict (show (n:ℤ) < n+1 by omega)
      omega
    have xe (hn : n < x n) : X n=x n := by
      have ei := (h.ones (x n)).mpr ⟨n,rfl⟩
      have e1 := esc (x n) hn
      obtain ⟨i,hi⟩ := (t.ones (x n)).mp (by simp [e1,ei])
      have l : i < (n:ℤ)+1 := t.strict.lt_iff_lt.mp (by rw [hi,xs]; exact_mod_cast code_mono h (Nat.lt_succ_self n))
      have le := t.strict.monotone (show i ≤ (n:ℤ) by omega)
      omega
    have s := t.step n
    have z := h.step n
    have e2 := esc (2*n+1) (by omega)
    push_cast at e2
    by_cases zero : n=0
    · subst n
      simp only [Nat.cast_zero, mul_zero,zero_add] at upper xs s e2 z ⊢
      by_cases pos : 0 < x 0
      · have eq := xe pos
        simp only [Nat.cast_zero] at eq
        dsimp only [P]; simp only [Nat.cast_zero]; exact ⟨eq,by omega⟩
      · have a0 : x 0=0 := by omega
        have e0 := (h.ones 0).mpr ⟨0,a0⟩
        have := t.bit 0
        dsimp only [P]; simp only [Nat.cast_zero]; constructor <;> omega
    · have eq := xe (by omega)
      have e' := esc (2*n) (by omega)
      push_cast at e'
      exact ⟨eq,by omega⟩
  obtain ⟨K,fin⟩ := t.agrees
  have extend (k : ℕ) : ∀ n, K ≤ n+k → P n := by
    induction k with
    | zero => simpa [P] using fin
    | succ k ih => 
      intro n hn; apply back n; intro j hj; exact ih j (by omega)
  exact fun n => extend K n (by omega)

private theorem isolated {x e X E} (t : Extension x e X E) (j : ℤ) : E j+E (j+1) ≤ 1 := by
  by_contra! bad
  have b := t.bit j
  have b' := t.bit (j+1)
  obtain ⟨i,hi⟩ := (t.ones j).mp (by omega)
  obtain ⟨k,hk⟩ := (t.ones (j+1)).mp (by omega)
  have lt : i < k := t.strict.lt_iff_lt.mp (by omega)
  have le := t.strict.monotone (show i+1 ≤ k by omega)
  have st := t.step i
  have := t.bit i; have := t.bit (2*i); have := t.bit (2*i+1)
  omega

private theorem between_zero {x e X E} (t : Extension x e X E) (i j : ℤ)
    (hl : X i < j) (hu : j < X (i+1)) : E j=0 := by
  have b := t.bit j
  by_contra! bad
  obtain ⟨k,hk⟩ := (t.ones j).mp (by omega)
  have ll : i < k := t.strict.lt_iff_lt.mp (by omega)
  have uu : k < i+1 := t.strict.lt_iff_lt.mp (by omega)
  omega

theorem recurrent_one {c a x e} (h : JumpCode c a x e) (r : Recurrent a) : c=1 := by
  obtain ⟨X,E,t⟩ := make_extension h r
  have all := full_agree h t
  have x0 : X 0=(c:ℤ) := by simpa [h.start] using (all 0).1
  have neg : X (-1) < 0 := by
    by_contra! bad
    let u := (X (-1)).toNat
    have cu : (u:ℤ)=X (-1) := by dsimp [u]; omega
    have fe := (all u).2
    rw [cu,(t.ones _).mpr ⟨-1,rfl⟩] at fe
    obtain ⟨j,hj⟩ := (h.ones u).mp (by omega)
    have b := (all j).1
    have lt := t.strict (show (-1:ℤ) < j by omega)
    omega
  have first := t.step (-1)
  have second := t.step (-2)
  have third := t.step (-3)
  norm_num at first second third
  have b1 := t.bit (-1); have b2 := t.bit (-2)
  have b3 := t.bit (-3); have b4 := t.bit (-4)
  have b5 := t.bit (-5); have b6 := t.bit (-6)
  have p34 := isolated t (-4)
  have p56 := isolated t (-6)
  norm_num at p34 p56
  by_cases l1 : X (-1)= -1
  · have e1 := (t.ones _).mpr ⟨-1,l1⟩
    have e2 := between_zero t (-2) (-2) (by omega) (by norm_num; omega)
    have x2 : X (-2)= -4 := by
      by_contra! bad
      have val : X (-2)= -3 := by omega
      have e3 := (t.ones _).mpr ⟨-2,val⟩
      omega
    have e3 := between_zero t (-2) (-3) (by omega) (by norm_num; omega)
    have x3 : X (-3)= -7 := by
      by_contra! bad
      have val : X (-3)= -6 := by omega
      have e6 := (t.ones _).mpr ⟨-3,val⟩
      omega
    have e5 := between_zero t (-3) (-5) (by omega) (by norm_num; omega)
    have e6 := between_zero t (-3) (-6) (by omega) (by norm_num; omega)
    omega
  · have e1 := between_zero t (-1) (-1) (by omega) (by norm_num; omega)
    by_cases l2 : X (-1)= -2
    · have e2 := (t.ones _).mpr ⟨-1,l2⟩
      omega
    · have e2 := between_zero t (-1) (-2) (by omega) (by norm_num; omega)
      omega

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

theorem one_row {a b : ℕ → ℕ} (h : IsRow 1 a b) : ∀ n, a n = 4*n+3 := by
  obtain ⟨x,e,hc⟩ := coding h
  have inc : StrictMono x := strictMono_nat_of_lt_succ (fun i => by have := hc.step i; omega)
  have prefix_x : ∀ n, ∀ i ≤ n, x i = 3*i+1 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i=0 := by omega
      simpa [this] using hc.start
    | succ n ih =>
      intro i hi
      by_cases hi' : i ≤ n
      · exact ih i hi'
      have heq : i=n+1 := by omega
      subst i
      have hx := ih n (le_refl _)
      have step := hc.step n
      have chk (j : ℕ) (hj : j ≤ 2*n+1) : e j = (if j%3=1 then 1 else 0) := by
        have hbit := hc.bit j
        have ho : e j = 1 ↔ j%3=1 := by
          rw [hc.ones]
          constructor
          · rintro ⟨t,ht⟩
            by_cases ht' : t ≤ n
            · have := ih t ht'
              omega
            · have := inc.monotone (show n+1≤t by omega)
              omega
          · intro hr
            exact ⟨j/3,by rw [ih (j/3) (by omega)]; omega⟩
        split <;> omega
      rw [chk n (by omega),chk (2*n) (by omega),chk (2*n+1) (by omega)] at step
      rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with hr|hr|hr <;>
        split_ifs at step <;> omega
  intro n
  have := prefix_x n n (le_refl _)
  have := hc.position n
  omega

theorem affine_recurrent {a : ℕ → ℕ} (h : ∀ n, a n = 4*n+3) : Recurrent a := by
  refine ⟨2,by decide,(fun j => if j=0 then -1 else 2),0,?_⟩
  intro n _
  simp [Fin.sum_univ_two,h]
  ring

theorem one_exists : ∃ a b, IsRow 1 a b := by
  refine ⟨fun n => 4*n+3, fun n => n+1+(n+1)/3, ?_⟩
  constructor
  · exact strictMono_nat_of_lt_succ (fun n => by omega)
  · exact strictMono_nat_of_lt_succ (fun n => by omega)
  · decide
  · intro m hm
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩
      omega
    · intro hn
      by_cases hr : m%4=3
      · exact ⟨m/4,by omega⟩
      · exfalso
        exact hn ⟨m-1-m/4,by omega⟩
  · intro n
    omega

end OMA.S_oeis_a309156

theorem OMA.solution : type_of% @OMA.S_oeis_a309156.main := by
  unfold OMA.S_oeis_a309156.Statement
  refine ⟨?_,fun _ _ h => OMA.S_oeis_a309156.one_row h,OMA.S_oeis_a309156.one_exists⟩
  intro c a b h
  constructor
  · intro r
    obtain ⟨x,e,j⟩ := OMA.S_oeis_a309156.coding h
    exact OMA.S_oeis_a309156.recurrent_one j r
  · rintro rfl
    exact OMA.S_oeis_a309156.affine_recurrent (OMA.S_oeis_a309156.one_row h)
