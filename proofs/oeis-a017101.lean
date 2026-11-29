import OMAStatements.S_oeis_a017101
import Mathlib

/- A certificate for the return of Kurkov’s two-ant-block pattern, MathOverflow 323164. -/


namespace OMA.AntColony

/-- A marker seen once in a complete orbit rules out every earlier return. -/
theorem leastReturn_of_unique_marker {State : Type*} (step : State → State)
    (start : State) (marker : State → Prop) {T s : ℕ} (hs : s < T)
    (closes : step^[T] start = start)
    (unique : ∀ t < T, marker (step^[t] start) ↔ t = s) :
    ∀ p, 0 < p → step^[p] start = start → T ≤ p := by
  intro p hp hreturn
  by_contra! hshort
  have shift (u : ℕ) : step^[u + p] start = step^[u] start := by
    rw [Function.iterate_add_apply, hreturn]
  have seen : marker (step^[s + p] start) := by
    rw [shift]
    exact (unique s hs).2 rfl
  by_cases h : s + p < T
  · have := (unique (s + p) h).1 seen
    omega
  · let u := s + p - T
    have hu : u < T := by dsimp [u]; omega
    have hsumeq : s + p = u + T := by dsimp [u]; omega
    rw [hsumeq, Function.iterate_add_apply, closes] at seen
    have := (unique u hu).1 seen
    dsimp [u] at this
    omega

end OMA.AntColony


namespace OMA.S_oeis_a017101

private theorem world_ext {a b : World} (hc : a.black=b.black) (ha : a.ants=b.ants) : a=b := by
  cases a; cases b; congr

@[simp] theorem mem_pack_iff {n : ℕ} {a : Fin n → Bool → Ant} {q : Ant} :
    q ∈ pack a ↔ ∃ i b, a i b = q := by
  simp [pack]

/-- A labelled schedule induces an unlabelled trajectory whenever arrivals are distinct. -/
theorem schedule_step {n : ℕ} (a a' : Fin n → Bool → Ant) (c c' : Cell → Bool)
    (ha : ∀ i b, a' i b = (a i b).advance (c (a i b).pos))
    (distinct : ∀ i b j d, (a' i b).pos = (a' j d).pos → i=j ∧ b=d)
    (hc : ∀ x, c' x = if ∃ i b, (a i b).pos = x then !(c x) else c x) :
    step ⟨c, pack a⟩ = ⟨c', pack a'⟩ := by
  classical
  apply world_ext
  · funext x
    change _ = c' x
    rw [hc]
    unfold step
    simp only
    have h : (∃ q ∈ pack a, q.pos = x) ↔ ∃ i b, (a i b).pos = x := by
      constructor
      · rintro ⟨q, hq, hpos⟩
        obtain ⟨i,b,rfl⟩ := mem_pack_iff.mp hq
        exact ⟨i,b,hpos⟩
      · rintro ⟨i,b,hpos⟩
        exact ⟨a i b, mem_pack_iff.mpr ⟨i,b,rfl⟩,hpos⟩
    simp only [h]
  · ext q
    simp only [step, Finset.mem_image, Finset.mem_filter, mem_pack_iff]
    constructor
    · rintro ⟨z, ⟨⟨i,b,rfl⟩,_⟩,rfl⟩
      exact ⟨i,b,ha i b⟩
    · rintro ⟨i,b,rfl⟩
      refine ⟨a i b, ⟨⟨i,b,rfl⟩,?_⟩, (ha i b).symm⟩
      rintro z ⟨j,d,rfl⟩ he
      rw [← ha, ← ha] at he
      obtain ⟨rfl,rfl⟩ := distinct j d i b he
      rfl

theorem schedule_solution {n : ℕ} (a : ℕ → Fin n → Bool → Ant)
    (black : ℕ → Cell → Bool) (turnL : ℕ → Fin n → Bool → Bool)
    (a0 : a 0 = seedAnt) (aT : pack (a (T n)) = pack (seedAnt (n:=n)))
    (b0 : ∀ x, black 0 x = false) (bT : ∀ x, black (T n) x = false)
    (move : ∀ t < T n, ∀ i b, a (t+1) i b = (a t i b).advance (turnL t i b))
    (color : ∀ t < T n, ∀ i b, black t (a t i b).pos = turnL t i b)
    (distinct : ∀ t ≤ T n, ∀ i b j d, (a t i b).pos = (a t j d).pos → i=j ∧ b=d)
    (flip : ∀ t < T n, ∀ x, black (t+1) x =
      if ∃ i b, (a t i b).pos = x then !(black t x) else black t x)
    (mark : ∀ t < T n, (∃ i b, a t i b = ⟨(0,3),.west⟩) ↔ t=20*n+3) :
    step^[T n] (initial n) = initial n ∧
    ∀ p : ℕ, 0 < p → step^[p] (initial n) = initial n → T n ≤ p := by
  let w := fun t => (⟨black t,pack (a t)⟩ : World)
  have trajectory : ∀ t, t ≤ T n → step^[t] (initial n) = w t := by
    intro t h
    induction t with
    | zero =>
        simp [initial, w, a0, funext b0]
    | succ t ih =>
        have ht : t < T n := by omega
        rw [Function.iterate_succ_apply', ih ht.le]
        exact schedule_step _ _ _ _ (fun i b => by rw [move t ht i b, color t ht i b])
          (distinct _ h) (flip t ht)
  have closes : step^[T n] (initial n) = initial n := by
    rw [trajectory _ le_rfl]
    simp [w, initial, funext bT, aT]
  refine ⟨closes, OMA.AntColony.leastReturn_of_unique_marker step (initial n)
    (fun z => (⟨(0,3),.west⟩ : Ant) ∈ z.ants) (s:=20*n+3) (by unfold T; omega) closes ?_⟩
  intro t ht
  rw [trajectory t ht.le]
  exact mem_pack_iff.trans (mark t ht)

end OMA.S_oeis_a017101


namespace OMA.AntAffine

inductive E
  | c (x : ℤ)
  | v (i : Fin 3)
  | add (a b : E)
  | neg (a : E)
  | scale (m : ℤ) (a : E)
  | div (a : E) (m : ℕ)
  | lt (a b yes no : E)
  | eq (a b yes no : E)
  | read (a : E) (f : ℤ → E)

def eval (e : E) (u : Fin 3 → ℕ) : ℤ :=
  match e with
  | .c x => x
  | .v i => u i
  | .add a b => eval a u + eval b u
  | .neg a => -eval a u
  | .scale m a => m * eval a u
  | .div a m => eval a u / m
  | .lt a b y n => if eval a u < eval b u then eval y u else eval n u
  | .eq a b y n => if eval a u = eval b u then eval y u else eval n u
  | .read a f => eval (f (eval a u)) u

inductive Cert
  | leaf
  | split (i : Fin 3) (zero succ : Cert)

private structure A where
  k : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

private def A.val (a : A) (u : Fin 3 → ℕ) : ℤ :=
  a.k + a.x*u 0 + a.y*u 1 + a.z*u 2
private def A.c (x : ℤ) : A := ⟨x,0,0,0⟩
private def A.var (i : Fin 3) : A := ⟨0,if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0⟩
private def A.add (a b : A) : A := ⟨a.k+b.k,a.x+b.x,a.y+b.y,a.z+b.z⟩
private def A.scale (r : ℤ) (a : A) : A := ⟨r*a.k,r*a.x,r*a.y,r*a.z⟩
private theorem A.val_c (x : ℤ) (u : Fin 3 → ℕ) : (A.c x).val u = x := by simp [A.c,A.val]
private theorem A.val_var (i : Fin 3) (u : Fin 3 → ℕ) : (A.var i).val u = u i := by
  fin_cases i <;> simp +decide [A.val,A.var]
private theorem A.val_add (a b : A) (u : Fin 3 → ℕ) : (a.add b).val u = a.val u + b.val u := by
  unfold A.val A.add; dsimp; ring
private theorem A.val_scale (r : ℤ) (a : A) (u : Fin 3 → ℕ) : (a.scale r).val u = r*a.val u := by
  unfold A.val A.scale; dsimp; ring

private def fixed (a : A) := a.x=0 ∧ a.y=0 ∧ a.z=0
private instance (a : A) : Decidable (fixed a) := by unfold fixed; infer_instance

private lemma fixed_val {a : A} (h : fixed a) (u : Fin 3 → ℕ) : a.val u = a.k := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp [A.val,h₁,h₂,h₃]

private def compare0 (a : A) : Option Bool :=
  if 0 ≤ a.k ∧ 0 ≤ a.x ∧ 0 ≤ a.y ∧ 0 ≤ a.z then some true
  else if a.k < 0 ∧ a.x ≤ 0 ∧ a.y ≤ 0 ∧ a.z ≤ 0 then some false
  else none

private lemma compare0_sound {a : A} {t : Bool} (h : compare0 a = some t)
    (u : Fin 3 → ℕ) : (t = true ↔ 0 ≤ a.val u) := by
  unfold compare0 at h
  split at h
  · rename_i hc
    obtain ⟨hk,hx,hy,hz⟩ := hc
    cases h
    simp only [true_iff, A.val]
    positivity
  · split at h
    · rename_i hc
      obtain ⟨hk,hx,hy,hz⟩ := hc
      cases h
      simp only [Bool.false_eq_true, false_iff, not_le, A.val]
      linarith [mul_nonpos_of_nonpos_of_nonneg hx (Int.natCast_nonneg (u 0)),
        mul_nonpos_of_nonpos_of_nonneg hy (Int.natCast_nonneg (u 1)),
        mul_nonpos_of_nonpos_of_nonneg hz (Int.natCast_nonneg (u 2))]
    · contradiction

private def equal0 (a : A) : Option Bool :=
  if fixed a then some (decide (a.k=0))
  else if (0 < a.k ∧ 0 ≤ a.x ∧ 0 ≤ a.y ∧ 0 ≤ a.z) ∨
          (a.k < 0 ∧ a.x ≤ 0 ∧ a.y ≤ 0 ∧ a.z ≤ 0) then some false
  else none

private lemma equal0_sound {a : A} {t : Bool} (h : equal0 a = some t)
    (u : Fin 3 → ℕ) : (t = true ↔ a.val u = 0) := by
  unfold equal0 at h
  split at h
  · rename_i hf
    cases h
    simp [fixed_val hf]
  · split at h
    · rename_i hs
      cases h
      simp only [Bool.false_eq_true, false_iff]
      rcases hs with ⟨hk,hx,hy,hz⟩ | ⟨hk,hx,hy,hz⟩
      · apply ne_of_gt
        unfold A.val
        positivity
      · apply ne_of_lt
        unfold A.val
        linarith [mul_nonpos_of_nonpos_of_nonneg hx (Int.natCast_nonneg (u 0)),
          mul_nonpos_of_nonpos_of_nonneg hy (Int.natCast_nonneg (u 1)),
          mul_nonpos_of_nonpos_of_nonneg hz (Int.natCast_nonneg (u 2))]
    · contradiction

private def divA (a : A) (m : ℕ) : Option A :=
  if m ≠ 0 ∧ (m:ℤ) ∣ a.x ∧ (m:ℤ) ∣ a.y ∧ (m:ℤ) ∣ a.z then
    some ⟨a.k/m,a.x/m,a.y/m,a.z/m⟩ else none

private lemma divA_sound {a b : A} {m : ℕ} (h : divA a m = some b) (u : Fin 3 → ℕ) :
    b.val u = a.val u / m := by
  unfold divA at h
  split at h
  · rename_i hd
    rcases hd with ⟨hm,hx,hy,hz⟩
    cases h
    unfold A.val
    dsimp
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨z,hz⟩ := hz
    rw [hx,hy,hz]
    have hm' : (m:ℤ) ≠ 0 := by exact_mod_cast hm
    simp only [Int.mul_ediv_cancel_left _ hm',mul_assoc,Int.add_mul_ediv_left _ _ hm']
  · contradiction

private abbrev Good (e : E) := {a : A // ∀ u, a.val u = eval e u}

private def compile (e : E) : Option (Good e) :=
  match e with
  | .c x => some ⟨A.c x, A.val_c x⟩
  | .v i => some ⟨A.var i, A.val_var i⟩
  | .add a b => do
    let aa ← compile a
    let bb ← compile b
    return ⟨aa.val.add bb.val, fun u => by rw [A.val_add, aa.property, bb.property]; rfl⟩
  | .neg a => do
    let aa ← compile a
    return ⟨aa.val.scale (-1), fun u => by rw [A.val_scale, aa.property]; simp [eval]⟩
  | .scale m a => do
    let aa ← compile a
    return ⟨aa.val.scale m, fun u => by rw [A.val_scale, aa.property]; rfl⟩
  | .div a m => do
    let aa ← compile a
    match hv : divA aa.val m with
    | none => none
    | some q => some ⟨q, fun u => by rw [divA_sound hv, aa.property]; rfl⟩
  | .lt a b y n => do
    let aa ← compile a
    let bb ← compile b
    let d := aa.val.add (bb.val.scale (-1))
    have hd (u) : d.val u = eval a u - eval b u := by
      simp [d,A.val_add,A.val_scale,aa.property,bb.property,sub_eq_add_neg]
    match hc : compare0 d with
    | none => none
    | some true => do
      let nn ← compile n
      return ⟨nn.val,fun u => by
        have h := (compare0_sound hc u).1 rfl
        rw [hd] at h
        simp only [nn.property,eval,if_neg (by omega : ¬eval a u < eval b u)]⟩
    | some false => do
      let yy ← compile y
      return ⟨yy.val,fun u => by
        have h : ¬0 ≤ d.val u := fun z => Bool.noConfusion ((compare0_sound hc u).2 z)
        rw [hd] at h
        simp only [yy.property,eval,if_pos (by omega : eval a u < eval b u)]⟩
  | .eq a b y n => do
    let aa ← compile a
    let bb ← compile b
    let d := aa.val.add (bb.val.scale (-1))
    have hd (u) : d.val u = eval a u - eval b u := by
      simp [d,A.val_add,A.val_scale,aa.property,bb.property,sub_eq_add_neg]
    match hc : equal0 d with
    | none => none
    | some true => do
      let yy ← compile y
      return ⟨yy.val,fun u => by
        have h := (equal0_sound hc u).1 rfl
        rw [hd] at h
        simp only [yy.property,eval,if_pos (sub_eq_zero.mp h)]⟩
    | some false => do
      let nn ← compile n
      return ⟨nn.val,fun u => by
        have h : d.val u ≠ 0 := fun z => Bool.noConfusion ((equal0_sound hc u).2 z)
        rw [hd] at h
        simp only [nn.property,eval,if_neg (fun hh => h (sub_eq_zero.mpr hh))]⟩
  | .read a f => do
    let aa ← compile a
    if hf : fixed aa.val then
      let q ← compile (f aa.val.k)
      return ⟨q.val,fun u => by
        have h := (fixed_val hf u).symm.trans (aa.property u)
        simp only [q.property,eval,h]⟩
    else none

private def replaceVar (e : E) (i : Fin 3) (withSucc : Bool) : E :=
  match e with
  | .c k => .c k
  | .v j => if j=i then (if withSucc then .add (.v j) (.c 1) else .c 0) else .v j
  | .add a b => .add (replaceVar a i withSucc) (replaceVar b i withSucc)
  | .neg a => .neg (replaceVar a i withSucc)
  | .scale m a => .scale m (replaceVar a i withSucc)
  | .div a m => .div (replaceVar a i withSucc) m
  | .lt a b y n => .lt (replaceVar a i withSucc) (replaceVar b i withSucc) (replaceVar y i withSucc) (replaceVar n i withSucc)
  | .eq a b y n => .eq (replaceVar a i withSucc) (replaceVar b i withSucc) (replaceVar y i withSucc) (replaceVar n i withSucc)
  | .read a f => .read (replaceVar a i withSucc) (fun x => replaceVar (f x) i withSucc)

private theorem replaceVal (e : E) (i : Fin 3) (s : Bool) (u : Fin 3 → ℕ) :
    eval (replaceVar e i s) u = eval e (Function.update u i (if s then u i+1 else 0)) := by
  induction e with
  | v j =>
    by_cases eq : j=i
    · subst j
      cases s <;> simp [replaceVar,eval]
    · simp [replaceVar,eval,eq, Function.update_of_ne eq]
  | _ => simp_all [replaceVar,eval]

def check (e : E) : Cert → Bool
  | .leaf => match compile e with
             | none => false
             | some q => decide (q.val = A.c 1)
  | .split i z s => check (replaceVar e i false) z && check (replaceVar e i true) s

theorem check_sound {e : E} {c : Cert} (hc : check e c = true) (u : Fin 3 → ℕ) :
    eval e u = 1 := by
  induction c generalizing e u with
  | leaf =>
    unfold check at hc
    split at hc
    · contradiction
    · rename_i q hq
      have he := of_decide_eq_true hc
      rw [← q.property u,he,A.val_c]
  | split i z s ihz ihs =>
    obtain ⟨hz,hs⟩ := Bool.and_eq_true_iff.mp hc
    cases h : u i with
    | zero =>
      have result := ihz hz u
      simpa [replaceVal, ← h] using result
    | succ k =>
      let w := Function.update u i k
      have result := ihs hs w
      rw [replaceVal] at result
      simpa [w,Function.update_idem,← h] using result

end OMA.AntAffine


namespace OMA.S_oeis_a017101.Kurkov

/-- Arithmetic operations shared by the integer schedule and its affine certificate. -/
structure Ops (Z : Type) where
  c : ℤ → Z
  add : Z → Z → Z
  neg : Z → Z
  scale : ℤ → Z → Z
  div : Z → ℕ → Z
  lt : Z → Z → Z → Z → Z
  eq : Z → Z → Z → Z → Z
  read : Z → (ℤ → Z) → Z

def integers : Ops ℤ where
  c := id
  add := (·+·)
  neg := (-·)
  scale := (·*·)
  div := fun a m => a/(m:ℤ)
  lt a b x y := if a<b then x else y
  eq a b x y := if a=b then x else y
  read a f := f a

def Ops.sub (o : Ops Z) (a b : Z) := o.add a (o.neg b)
def Ops.shift (o : Ops Z) (a : Z) (m : ℤ) := o.add a (o.c m)
def Ops.mod (o : Ops Z) (a : Z) (m : ℕ) := o.sub a (o.scale m (o.div a m))
def Ops.sgn (o : Ops Z) (turn : Bool) (a : Z) := if turn then o.neg a else a

inductive Kind | aa | ac | bd | ef | cc
  deriving DecidableEq, Inhabited, Repr

/-- Relative walk recorded after t previous turns. -/
def micros (s : List Bool) (bottom : Bool) : List (Ant × Bool) :=
  let init : Ant := ⟨(if bottom then 1 else 0, if bottom then 2 else 0),.north⟩
  let rec walk (a : Ant) : List Bool → List (Ant × Bool)
    | [] => []
    | l :: cs => (a,l)::walk (a.advance l) cs
  walk init s

def words : Kind → Bool → List Bool
  | .aa, _ => [false,false,false,false,true,false]
  | .ac, false => [false,false,false,false,true,false]
  | .ac, true => [true,false,true,true,true,true]
  | .bd, false => [false,false,false,false,true,true,true,false,true,false]
  | .bd, true => [true,false,true,false,false,false,true,true,true,true]
  | .ef, false => [true,false,true,true,true,false,true,false,true,false]
  | .ef, true => [true,false,true,false,true,false,false,false,true,false]
  | .cc, _ => [true,false,true,true,true,true]

def micro (k : Kind) (r : ℕ) (b : Bool) : Ant × Bool :=
  ((micros (words k b) b)[r]?).getD (⟨(0,0),.north⟩,false)

def footprint (k : Kind) (r : ℕ) : List Cell :=
  ((List.range r).flatMap fun h => [(micro k h false).1.pos,(micro k h true).1.pos])

def S0 : List Cell := [(-1,0),(0,1),(0,2),(1,0),(1,1),(1,3),(2,2),(2,3)]
def V : List Cell := [(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]

structure Frame (Z : Type) where
  kind : Kind
  tick : ℕ
  x : Z
  y : Z
  flipped : Bool
  origX : Z
  origY : Z
  half : Bool
  base : Bool
  depth : Z

def lengthP (o : Ops Z) (p z : Z) := o.shift (o.add (o.scale 12 p) (o.scale 20 z)) 22

def passage {Z} (o : Ops Z) (i p z tm : Z) (half : Bool) (ret : Frame Z → Z) : Z :=
  let ox := o.shift (o.scale 3 i) (if half then 1 else 0)
  let oy := o.c (if half then 3 else 0)
  let mk (k : Kind) (q : ℤ) (x y : Z) (v base : Bool) (h : Z) :=
    ret ⟨k,q.toNat,o.add ox (o.sgn half x),o.add oy (o.sgn half y),
      half.xor v,ox,oy,half,base,h⟩
  let start := o.shift (o.scale 6 p) 6
  let back := o.shift (o.add (o.scale 6 p) (o.scale 20 z)) 16
  let tail := o.shift (o.add (o.scale 12 p) (o.scale 20 z)) 16
  o.lt tm (o.c 6) (o.read tm fun q => mk .aa q (o.c 0) (o.c 0) false false (o.c 0)) <|
  o.lt tm start (let dt := o.shift tm (-6); let h := o.div dt 6
    let a := o.shift (o.neg h) (-1)
    o.read (o.mod dt 6) fun q => mk .ac q a a false true h) <|
  o.lt tm back (let dt := o.sub tm start
    o.read (o.mod dt 20) fun q => if q<10 then
      let a := o.shift (o.neg p) (-1)
      mk .bd q a a false true p
    else
      let go (k : Kind) := mk k (q-10) (o.neg p) (o.shift (o.neg p) 2) true true p
      o.eq p (o.c 0) (go .ef) (go .bd)) <|
  o.lt tm tail (let dt := o.sub tm back; let h := o.div dt 6
    let a := o.sub h p
    o.read (o.mod dt 6) fun q => mk .ac q a (o.shift a 2) true true (o.sub p h))
    (o.read (o.sub tm tail) fun q => mk .cc q (o.c 0) (o.c 2) true true (o.c 0))

def withFrame (o : Ops Z) (i j t : Z) (ret : Frame Z → Z) : Z :=
  let l := lengthP o i j
  o.lt t l (passage o i i j t false ret)
    (o.lt t (o.add l (lengthP o j i)) (passage o i j i (o.sub t l) true ret)
      (passage o i i j (o.c 0) false ret))

/-- The literal integer frame underlying withFrame. -/
def frameAt (i j t : ℤ) : Frame ℤ := Id.run do
  let t := if t < lengthP integers i j + lengthP integers j i then t else 0
  let half := decide (lengthP integers i j ≤ t)
  let p := if half then j else i
  let z := if half then i else j
  let dt := if half then t-lengthP integers i j else t
  let ox := 3*i + if half then 1 else 0
  let oy := if half then 3 else 0
  let mk (k : Kind) (q x y : ℤ) (v base : Bool) (h : ℤ) : Frame ℤ :=
    ⟨k,q.toNat,ox+(if half then -x else x),oy+(if half then -y else y),
     half.xor v,ox,oy,half,base,h⟩
  if dt<6 then return mk .aa dt 0 0 false false 0
  if dt<6*p+6 then
    let h := (dt-6)/6
    return mk .ac ((dt-6)-6*h) (-h-1) (-h-1) false true h
  if dt<6*p+20*z+16 then
    let w := dt-(6*p+6)
    let u := w-20*(w/20)
    if u<10 then return mk .bd u (-p-1) (-p-1) false true p
    return mk (if p=0 then .ef else .bd) (u-10) (-p) (-p+2) true true p
  if dt<12*p+20*z+16 then
    let w := dt-(6*p+20*z+16)
    let h := w/6
    return mk .ac (w-6*h) (h-p) (h-p+2) true true (p-h)
  return mk .cc (dt-(12*p+20*z+16)) 0 2 true true 0

def direction (f : Bool) (d : Dir) : Dir := if f then
  match d with | .north=>.south | .east=>.west | .south=>.north | .west=>.east else d

def fpos (o : Ops Z) (a : Frame Z) (b : Bool) : Z × Z :=
  let p := (micro a.kind a.tick b).1.pos
  (o.add a.x (o.c (if a.flipped then -p.1 else p.1)),
   o.add a.y (o.c (if a.flipped then -p.2 else p.2)))

def antF (a : Frame ℤ) (b : Bool) : Ant :=
  ⟨fpos integers a b, direction a.flipped (micro a.kind a.tick b).1.dir⟩
def turnF (a : Frame Z) (b : Bool) : Bool := (micro a.kind a.tick b).2
end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov
def Ops.bit (o : Ops Z) (b : Bool) : Z := o.c (if b then 1 else 0)
def Ops.both (o : Ops Z) (a b : Z) := o.eq a (o.c 0) (o.c 0) b
def Ops.either (o : Ops Z) (a b : Z) := o.eq a (o.c 0) b (o.c 1)
def Ops.xor (o : Ops Z) (a b : Z) := o.eq a b (o.c 0) (o.c 1)
def Ops.isEq (o : Ops Z) (a b : Z) := o.eq a b (o.c 1) (o.c 0)
def Ops.isLt (o : Ops Z) (a b : Z) := o.lt a b (o.c 1) (o.c 0)
def Ops.all (o : Ops Z) (xs : List Z) := xs.foldr o.both (o.c 1)

def oddPoints (k : Kind) (r : ℕ) : List Cell :=
  (footprint k r).eraseDups.filter fun a => (footprint k r).count a % 2 == 1

def patch (o : Ops Z) (ps : List Cell) (x y : Z) : Z :=
  ps.foldr (fun p z => o.eq (o.sub x y) (o.c (p.1-p.2))
    (o.eq x (o.c p.1) (o.c 1) z) z) (o.c 0)

def ribbon (o : Ops Z) (h x y : Z) (d : ℤ) : Z :=
  let l := o.sub x y
  let k := o.sub (o.c (d-1)) x
  o.lt (o.c d) l (o.c 0) <| o.lt l (o.c (d-2)) (o.c 0) <|
    o.lt k (o.c 0) (o.c 0) (o.isLt k h)

def ink (o : Ops Z) (f : Frame Z) (x y : Z) : Z :=
  let u := o.sgn f.half (o.sub x f.origX)
  let w := o.sgn f.half (o.sub y f.origY)
  let base := if f.base then patch o S0 u w else o.c 0
  let a := ribbon o f.depth u w (-1)
  let b := ribbon o f.depth u w 1
  let c := patch o (oddPoints f.kind f.tick)
    (o.sgn f.flipped (o.sub x f.x)) (o.sgn f.flipped (o.sub y f.y))
  o.xor (o.xor (o.xor base a) b) c

def pointEq (o : Ops Z) (p q : Z × Z) :=
  o.eq p.1 q.1 (o.isEq p.2 q.2) (o.c 0)

def dirCode : Dir → ℤ | .north=>0 | .east=>1 | .south=>2 | .west=>3

def dframe (f : Frame Z) (b : Bool) : Dir := direction f.flipped (micro f.kind f.tick b).1.dir

def posAdd (o : Ops Z) (p : Z × Z) (d : Dir) : Z × Z :=
  match d with
  | .north => (p.1,o.shift p.2 (-1))
  | .east => (o.shift p.1 1,p.2)
  | .south => (p.1,o.shift p.2 1)
  | .west => (o.shift p.1 (-1),p.2)

/-- Neighbour-independent and shared-cell consistency for one visit. -/
def localTest (o : Ops Z) (i j t : Z) (b : Bool) : Z :=
  withFrame o i j t fun f =>
  let p := fpos o f b
  let q := fpos o f (!b)
  let l := o.sub (o.sub p.1 p.2) (o.scale 3 i)
  let a := ink o f p.1 p.2
  let want := o.bit (turnF f b)
  let n := o.shift (o.add i j) 1
  let actualMarker := if dframe f b = .west then pointEq o p (o.c 0,o.c 3) else o.c 0
  let expectedMarker := if b then o.c 0 else o.eq i (o.c 0) (o.isEq t (o.shift (o.scale 20 n) 3)) (o.c 0)
  let checkNeighbour (u v : Z) := withFrame o u v t fun g =>
    o.all [o.isEq (pointEq o p (fpos o g false)) (o.c 0),
      o.isEq (pointEq o p (fpos o g true)) (o.c 0),
      o.isEq (o.xor a (ink o g p.1 p.2)) want]
  let solo := o.isEq a want
  let near := o.lt l (o.c 0)
    (o.lt l (o.c (-1)) (o.lt (o.c 0) i (checkNeighbour (o.shift i (-1)) (o.shift j 1)) solo) solo)
    (o.lt (o.c 0) j (checkNeighbour (o.shift i 1) (o.shift j (-1))) solo)
  let d := (dframe f b).turn (turnF f b)
  let motion := withFrame o i j (o.shift t 1) fun g =>
    o.both (o.bit (dframe g b == d)) (pointEq o (fpos o g b) (posAdd o p d))
  o.all [o.isEq (pointEq o p q) (o.c 0), o.lt l (o.c (-3)) (o.c 0) (o.c 1),
    o.lt (o.c 1) l (o.c 0) (o.c 1),near,o.isEq actualMarker expectedMarker,motion]

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

def moved (o : Ops Z) (x y : Z) (f : Bool) (ls : List Cell) : List (Z × Z) :=
  ls.map fun p => (o.shift x (if f then -p.1 else p.1),o.shift y (if f then -p.2 else p.2))

def basePts (o : Ops Z) (f : Frame Z) :=
  if f.base then moved o f.origX f.origY f.half S0 else []
def nowPts (o : Ops Z) (f : Frame Z) :=
  moved o f.x f.y f.flipped (oddPoints f.kind f.tick)
def sweepPts (o : Ops Z) (f : Frame Z) (h : Z) :=
  let a := o.sgn f.half (o.shift (o.neg h) (-1))
  moved o (o.add f.origX a) (o.add f.origY a) f.half V

def sameOrig (o : Ops Z) (f g : Frame Z) :=
  if f.half==g.half then pointEq o (f.origX,f.origY) (g.origX,g.origY) else o.c 0

def parityAt (o : Ops Z) (p : Z × Z) (ls : List (Z × Z)) : Z :=
  ls.foldr (fun q b => o.xor (pointEq o p q) b) (o.c 0)

def allEven (o : Ops Z) (ls : List (Z × Z)) : Z :=
  o.all (ls.map fun p => o.isEq (parityAt o p ls) (o.c 0))

def deltaOK (o : Ops Z) (f g : Frame Z) : Z :=
  let rem := nowPts o f ++ nowPts o g ++ [fpos o f false,fpos o f true]
  let bases := basePts o f ++ basePts o g
  let baseSame := if f.base==g.base then [] else bases
  o.eq (sameOrig o f g) (o.c 1)
    (o.eq f.depth g.depth (allEven o (rem++baseSame))
      (o.eq (o.shift f.depth 1) g.depth
        (allEven o (rem++baseSame++sweepPts o f f.depth))
        (o.eq (o.shift g.depth 1) f.depth
          (allEven o (rem++baseSame++sweepPts o f g.depth)) (o.c 0))))
    (o.eq f.depth (o.c 0) (o.eq g.depth (o.c 0) (allEven o (rem++bases)) (o.c 0)) (o.c 0))

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

private def digit (b : Bool) : ℤ := if b then 1 else 0

private lemma xor_digit (a b : Bool) : integers.xor (digit a) (digit b) = digit (a ^^ b) := by
  cases a <;> cases b <;> decide

private lemma eq_point (p q : Cell) : pointEq integers p q = digit (decide (p=q)) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  by_cases e₁ : x=u <;> by_cases e₂ : y=v <;> simp [pointEq,Ops.isEq,integers,digit,e₁,e₂]

private def oddAt (p : Cell) (s : List Cell) : Bool :=
  s.foldr (fun q b => decide (p=q) ^^ b) false

private lemma parity_val (p : Cell) (s : List Cell) : parityAt integers p s = digit (oddAt p s) := by
  induction s with
  | nil => rfl
  | cons p' s ih =>
    change integers.xor (pointEq integers p p') (parityAt integers p s) = _
    rw [eq_point, ih, xor_digit]
    rfl

private lemma odd_append (p : Cell) (a b : List Cell) :
    oddAt p (a++b) = (oddAt p a ^^ oddAt p b) := by
  induction a with
  | nil => simp [oddAt]
  | cons q a ih =>
    change (decide (p=q) ^^ oddAt p (a++b)) = ((decide (p=q) ^^ oddAt p a) ^^ oddAt p b)
    rw [ih,Bool.xor_assoc]

private lemma odd_absent {p : Cell} {s : List Cell} (h : p ∉ s) : oddAt p s = false := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    simp only [List.mem_cons,not_or] at h
    change (decide (p=q) ^^ oddAt p s) = false
    simp [h.1,ih h.2]

private lemma all_present {l : List ℤ} (h : integers.all l = 1) {v : ℤ} (hv : v ∈ l) : v ≠ 0 := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    change integers.both a (integers.all l) = 1 at h
    by_cases ha : a=0
    · simp [ha,Ops.both,integers] at h
    · simp [Ops.both,integers,ha] at h
      rcases List.mem_cons.mp hv with rfl|hmem
      · exact ha
      · exact ih h hmem

private lemma allEven_sound {s : List Cell} (h : allEven integers s = 1) (p : Cell) :
    oddAt p s = false := by
  by_cases hp : p ∈ s
  · have hn := all_present h (List.mem_map_of_mem (f:=fun q => integers.isEq (parityAt integers q s) (integers.c 0)) hp)
    rw [parity_val] at hn
    cases ho : oddAt p s <;> simp_all [digit,Ops.isEq,integers]
  · exact odd_absent hp

private lemma patch_val (p : Cell) (s : List Cell) :
    patch integers s p.1 p.2 = digit (decide (p ∈ s)) := by
  induction s with
  | nil => simp [patch, digit,integers]
  | cons q s ih =>
    change (if p.1 + -p.2 = q.1-q.2 then (if p.1=q.1 then 1 else patch integers s p.1 p.2)
      else patch integers s p.1 p.2) = _
    by_cases h : p=q
    · subst q; simp [sub_eq_add_neg, digit]
    · rw [ih]
      simp only [List.mem_cons,h,false_or]
      split
      · split
        · rename_i A B
          exact False.elim (h (Prod.ext B (by omega)))
        · rfl
      · rfl

private lemma nodup_odd_here (p : Cell) (s : List Cell) (hs : s.Nodup) :
    oddAt p s = decide (p ∈ s) := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    obtain ⟨hq,hh⟩ := List.nodup_cons.mp hs
    change (decide (p=q) ^^ oddAt p s) = _
    by_cases h:p=q
    · subst q; simp [ih hh,hq]
    · simp [ih hh,h]

private def rel (x y : ℤ) (rev : Bool) (p : Cell) : Cell :=
  (integers.sgn rev (p.1-x), integers.sgn rev (p.2-y))

private lemma odd_moved (x y : ℤ) (r : Bool) (s : List Cell) (p : Cell) :
    oddAt p (moved integers x y r s) = oddAt (rel x y r p) s := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    change (decide (p=(x+(if r then -q.1 else q.1),y+(if r then -q.2 else q.2))) ^^
      oddAt p (moved integers x y r s)) = (decide (rel x y r p = q) ^^ oddAt (rel x y r p) s)
    rw [ih]
    congr 2
    rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
    cases r <;> simp [rel,Ops.sgn,integers,Prod.mk.injEq] <;> omega

private lemma base_val (p : Cell) (f : Frame ℤ) :
    (if f.base then patch integers S0 (rel f.origX f.origY f.half p).1
        (rel f.origX f.origY f.half p).2 else 0) =
    digit (oddAt p (basePts integers f)) := by
  by_cases hb : f.base=true
  · simp only [hb,if_true,basePts,odd_moved,patch_val,
      nodup_odd_here _ S0 (by decide)]
  · simp [hb,basePts,oddAt,digit]

private def stripe (depth : ℤ) (q : Cell) (d : ℤ) : Bool :=
  decide (d-2 ≤ q.1-q.2 ∧ q.1-q.2 ≤ d ∧ 0 ≤ d-1-q.1 ∧ d-1-q.1 < depth)

private lemma ribbon_val (h : ℤ) (q : Cell) (d : ℤ) :
    ribbon integers h q.1 q.2 d = digit (stripe h q d) := by
  unfold ribbon stripe Ops.sub integers Ops.isLt digit
  dsimp
  split_ifs <;> simp_all <;> omega

private def stripes (f : Frame ℤ) (p : Cell) (h : ℤ) :=
  let q := rel f.origX f.origY f.half p
  stripe h q (-1) ^^ stripe h q 1

private lemma stripes_zero (f : Frame ℤ) (p : Cell) : stripes f p 0 = false := by
  unfold stripes stripe
  simp only [show ∀ x : ℤ, ¬(0 ≤ x ∧ x < 0) from fun x => by omega]
  simp

private lemma noDupOdd (k : Kind) (r : ℕ) : (oddPoints k r).Nodup := by
  apply List.Nodup.filter
  change (List.eraseDupsBy.loop (fun a b : Cell => a == b) (footprint k r) []).Nodup
  generalize footprint k r = l
  suffices H : ∀ a : List Cell, a.Nodup →
      (List.eraseDupsBy.loop (fun c d : Cell => c == d) l a).Nodup by exact H [] (by simp)
  induction l with
  | nil => simp [List.eraseDupsBy.loop]
  | cons p l ih =>
    intro a ha
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ ha
    · apply ih
      simp_all
      rcases p with ⟨x,y⟩
      grind

private lemma ink_val (f : Frame ℤ) (p : Cell) :
    ink integers f p.1 p.2 =
      digit (oddAt p (basePts integers f) ^^ stripes f p f.depth ^^ oddAt p (nowPts integers f)) := by
  have hc : patch integers (oddPoints f.kind f.tick)
      (rel f.x f.y f.flipped p).1 (rel f.x f.y f.flipped p).2 =
      digit (oddAt p (nowPts integers f)) := by
    rw [patch_val,nowPts,odd_moved,nodup_odd_here _ _ (noDupOdd _ _)]
  have hb : (if f.base then patch integers S0 (rel f.origX f.origY f.half p).1
      (rel f.origX f.origY f.half p).2 else integers.c 0) = digit (oddAt p (basePts integers f)) := by
    cases h : f.base
    · simp [h,basePts,oddAt,digit,integers]
    · simp only [basePts,h,if_true,odd_moved,patch_val,nodup_odd_here _ S0 (by decide)]
  let q := rel f.origX f.origY f.half p
  change integers.xor (integers.xor (integers.xor _ (ribbon integers f.depth q.1 q.2 (-1)))
    (ribbon integers f.depth q.1 q.2 1)) _ = _
  change integers.xor (integers.xor (integers.xor
    (if f.base then patch integers S0 q.1 q.2 else integers.c 0) (ribbon integers f.depth q.1 q.2 (-1))) (ribbon integers f.depth q.1 q.2 1))
    (patch integers (oddPoints f.kind f.tick) (rel f.x f.y f.flipped p).1 (rel f.x f.y f.flipped p).2) = _
  rw [hc,hb,ribbon_val,ribbon_val,xor_digit,xor_digit,xor_digit]
  simp only [stripes,q,Bool.xor_assoc]

private lemma xor_extend (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (eqv : P ↔ Q ∨ R) (dis : ¬(Q ∧ R)) : decide P = (decide Q ^^ decide R) := by
  by_cases hq : Q <;> by_cases hr : R <;> simp_all

/-- Incrementing the common depth adds just the six sites in the next translated layer. -/
private lemma stripe_step (f : Frame ℤ) (p : Cell) {h : ℤ} (hh : 0 ≤ h) :
    stripes f p (h+1) = (stripes f p h ^^ oddAt p (sweepPts integers f h)) := by
  rw [sweepPts, odd_moved]
  let q := rel f.origX f.origY f.half p
  have hrel : rel (integers.add f.origX (integers.sgn f.half (integers.shift (integers.neg h) (-1))))
      (integers.add f.origY (integers.sgn f.half (integers.shift (integers.neg h) (-1))))
      f.half p = (q.1+h+1,q.2+h+1) := by
    ext <;> cases hf : f.half <;> simp [q,rel,Ops.sgn,Ops.shift,integers,hf] <;> omega
  rw [hrel,nodup_odd_here _ V (by decide)]
  change (stripe (h+1) q (-1) ^^ stripe (h+1) q 1) =
    ((stripe h q (-1) ^^ stripe h q 1) ^^ decide ((q.1+h+1,q.2+h+1) ∈ V))
  have one (d : ℤ) : stripe (h+1) q d = (stripe h q d ^^
      decide (q.1+h+1=d ∧ (q.2+h+1=0 ∨ q.2+h+1=1 ∨ q.2+h+1=2))) := by
    unfold stripe
    apply xor_extend <;> omega
  rw [one (-1),one 1]
  have fin : decide ((q.1+h+1,q.2+h+1) ∈ V) =
    (decide (q.1+h+1=(-1) ∧ (q.2+h+1=0 ∨ q.2+h+1=1 ∨ q.2+h+1=2)) ^^
     decide (q.1+h+1=1 ∧ (q.2+h+1=0 ∨ q.2+h+1=1 ∨ q.2+h+1=2))) := by
    by_cases a : q.1+h+1=(-1) <;> by_cases b : q.1+h+1=1 <;>
      simp_all [V,Prod.mk.injEq]
  rw [fin]
  generalize stripe h q (-1) = a, stripe h q 1 = b
  generalize decide (q.1+h+1=(-1) ∧ (q.2+h+1=0 ∨ q.2+h+1=1 ∨ q.2+h+1=2)) = u
  generalize decide (q.1+h+1=1 ∧ (q.2+h+1=0 ∨ q.2+h+1=1 ∨ q.2+h+1=2)) = v
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

private lemma cancelBits (bf bg cf cg sf sg fired : Bool)
    (eq : (cf ^^ (cg ^^ fired) ^^ (bf ^^ bg) ^^ (sf ^^ sg)) = false) :
    digit (bg ^^ sg ^^ cg)=1 ↔ Xor' (digit (bf ^^ sf ^^ cf)=1) (fired=true) := by
  unfold Xor' Xor
  decide +revert

theorem delta_sound (f g : Frame ℤ) (hf : 0 ≤ f.depth) (hg : 0 ≤ g.depth)
    (h : deltaOK integers f g = 1) (hd : fpos integers f false ≠ fpos integers f true)
    (x y : ℤ) : (ink integers g x y = 1) ↔
      Xor' (ink integers f x y = 1) ((x,y) = fpos integers f false ∨ (x,y) = fpos integers f true) := by
  let p : Cell := (x,y)
  let bf := oddAt p (basePts integers f)
  let bg := oddAt p (basePts integers g)
  let cf := oddAt p (nowPts integers f)
  let cg := oddAt p (nowPts integers g)
  let sf := stripes f p f.depth
  let sg := stripes g p g.depth
  let fired := decide (p = fpos integers f false ∨ p = fpos integers f true)
  let rem := nowPts integers f ++ nowPts integers g ++ [fpos integers f false,fpos integers f true]
  let bases := basePts integers f ++ basePts integers g
  let baseSame := if f.base==g.base then [] else bases
  have firedP : oddAt p [fpos integers f false,fpos integers f true] = fired := by
    rw [nodup_odd_here _ _ (by simpa using hd)]
    simp [fired]
  have r0 : oddAt p rem = (cf ^^ (cg ^^ fired)) := by
    simp only [rem,odd_append, firedP,Bool.xor_assoc]; rfl
  have b0 : oddAt p bases = (bf ^^ bg) := odd_append p _ _
  have finish : (cf ^^ (cg ^^ fired) ^^ (bf ^^ bg) ^^ (sf ^^ sg)) = false →
      ((ink integers g x y = 1) ↔ Xor' (ink integers f x y = 1)
        ((x,y) = fpos integers f false ∨ (x,y) = fpos integers f true)) := by
    intro cancel
    change (ink integers g p.1 p.2=1) ↔ Xor' (ink integers f p.1 p.2=1) _
    rw [ink_val,ink_val]
    change (digit (bg ^^ sg ^^ cg) = 1) ↔ Xor' (digit (bf ^^ sf ^^ cf)=1) _
    have firedSpec : (p=fpos integers f false ∨ p=fpos integers f true) ↔ fired=true := by simp [fired]
    change _ ↔ Xor' _ (p=fpos integers f false ∨ p=fpos integers f true)
    rw [firedSpec]
    exact cancelBits _ _ _ _ _ _ _ cancel
  apply finish
  change (if sameOrig integers f g = 1 then
    (if f.depth=g.depth then allEven integers (rem++baseSame)
     else if f.depth+1=g.depth then allEven integers (rem++baseSame++sweepPts integers f f.depth)
     else if g.depth+1=f.depth then allEven integers (rem++baseSame++sweepPts integers f g.depth)
     else 0)
    else if f.depth=0 then (if g.depth=0 then allEven integers (rem++bases) else 0) else 0) = 1 at h
  by_cases ho : sameOrig integers f g = 1
  · simp only [ho,if_true] at h
    have hcomp : f.half=g.half ∧ f.origX=g.origX ∧ f.origY=g.origY := by
      by_cases hb : f.half=g.half
      · refine ⟨hb,?_⟩
        by_cases A : f.origX=g.origX <;> by_cases D : f.origY=g.origY <;> simp_all [sameOrig,pointEq,Ops.isEq,integers]
      · simp [sameOrig,hb,integers] at ho
    obtain ⟨hh,hx,hy⟩ := hcomp
    have hs (a : ℤ) : stripes g p a = stripes f p a := by simp [stripes,hh,hx,hy,rel]
    have bs : oddAt p baseSame = (bf ^^ bg) := by
      by_cases eb : f.base=g.base
      · have same : bf=bg := by simp [bf,bg,basePts,hh,hx,hy,eb]
        simp [baseSame,eb,same,oddAt]
      · simpa [baseSame,eb] using b0
    by_cases ed : f.depth=g.depth
    · rw [if_pos ed] at h
      have eq := allEven_sound h p
      rw [odd_append,r0,bs] at eq
      have hi : sf=sg := by simp [sf,sg,ed,hs]
      simpa [hi] using eq
    · rw [if_neg ed] at h
      by_cases inc : f.depth+1=g.depth
      · rw [if_pos inc] at h
        have eq := allEven_sound h p
        simp only [odd_append,r0,bs] at eq
        have hi : sg = (sf ^^ oddAt p (sweepPts integers f f.depth)) := by
          dsimp [sg,sf]; rw [hs,← inc,stripe_step f p hf]
        simpa [hi,Bool.xor_assoc] using eq
      · rw [if_neg inc] at h
        by_cases dec : g.depth+1=f.depth
        · rw [if_pos dec] at h
          have eq := allEven_sound h p
          simp only [odd_append,r0,bs] at eq
          have hi : sf = (sg ^^ oddAt p (sweepPts integers f g.depth)) := by
            dsimp [sg,sf]; rw [← dec,stripe_step f p hg, hs]
          simpa [hi,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using eq
        · simp [dec] at h
  · simp only [ho,if_false] at h
    by_cases zf : f.depth=0 <;> by_cases zg : g.depth=0 <;> simp [zf,zg] at h
    have eq := allEven_sound h p
    rw [odd_append,r0,b0] at eq
    simpa [sf,sg,zf,zg,stripes_zero] using eq

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine

def expressions : Ops E := ⟨E.c,E.add,E.neg,E.scale,E.div,E.lt,E.eq,E.read⟩

inductive Stage | start | go | wait | wait2 | turn | back | last
  deriving DecidableEq, Inhabited, Repr

def Stage.width : Stage → ℕ
  | .wait | .wait2 | .turn => 10
  | _ => 6

def params (o : Ops Z) (half : Bool) (s : Stage) (r : ℕ) (a b c : Z) : Z × Z × Z :=
  let (p,z,h) := match s with
    | .go | .back => (o.shift (o.add a b) 1, c, a)
    | .wait | .wait2 => (a, o.shift (o.add b c) 1, b)
    | _ => (a,b,o.c 0)
  let i := if half then z else p
  let j := if half then p else z
  let u := o.scale 6 p
  let v := o.scale 20 z
  let start := match s with
    | .start => o.c 0
    | .go => o.shift (o.scale 6 h) 6
    | .wait => o.shift (o.add u (o.scale 20 h)) 6
    | .wait2 => o.shift (o.add u (o.scale 20 h)) 16
    | .turn => o.shift (o.add u v) 6
    | .back => o.shift (o.add (o.add u v) (o.scale 6 h)) 16
    | .last => o.shift (o.add (o.scale 12 p) v) 16
  (i,j,o.add (if half then lengthP o i j else o.c 0) (o.shift start r))

def frameCheck (o : Ops Z) (i : Z) (f : Frame Z) :=
  o.all [o.lt f.depth (o.c 0) (o.c 0) (o.c 1),
    o.isEq (o.sub f.x f.y) (o.shift (o.scale 3 i) (if f.flipped then -2 else 0)),
    o.isEq (o.sub f.origX f.origY) (o.shift (o.scale 3 i) (if f.half then -2 else 0)),
    o.bit (decide (f.tick < 10))]

def deltaTest (o : Ops Z) (i j t : Z) :=
  withFrame o i j t fun f => withFrame o i j (o.shift t 1) fun g =>
    o.all [frameCheck o i f,frameCheck o i g,deltaOK o f g]

inductive TaskKind | top | bottom | field
  deriving DecidableEq, Inhabited

def query (o : Ops Z) (task : TaskKind) (i j t : Z) := match task with
  | .top => localTest o i j t false
  | .bottom => localTest o i j t true
  | .field => deltaTest o i j t

def problem (h : Bool) (s : Stage) (r : ℕ) (u : TaskKind) :=
  let (i,j,t) := params expressions h s r (.v 0) (.v 1) (.v 2)
  query expressions u i j t
end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine

def Frame.map (m : X → Y) (f : Frame X) : Frame Y :=
  ⟨f.kind,f.tick,m f.x,m f.y,f.flipped,m f.origX,m f.origY,f.half,f.base,m f.depth⟩

def valAt (v : Fin 3 → ℕ) (e : E) := eval e v

private theorem va_c : valAt v (expressions.c a) = integers.c a := rfl
private theorem va_add : valAt v (expressions.add a b) = integers.add (valAt v a) (valAt v b) := rfl
private theorem va_neg : valAt v (expressions.neg a) = integers.neg (valAt v a) := rfl
private theorem va_scale : valAt v (expressions.scale d a) = integers.scale d (valAt v a) := rfl
private theorem va_div : valAt v (expressions.div a d) = integers.div (valAt v a) d := rfl
private theorem va_lt : valAt v (expressions.lt a b c d) = integers.lt (valAt v a) (valAt v b) (valAt v c) (valAt v d) := by
  change (if _ then _ else _) = _; rfl
private theorem va_eq : valAt v (expressions.eq a b c d) = integers.eq (valAt v a) (valAt v b) (valAt v c) (valAt v d) := rfl
private theorem va_read : valAt v (expressions.read a f) = (valAt v (f (valAt v a))) := rfl
private theorem va_shift : valAt v (expressions.shift a d) = integers.shift (valAt v a) d := rfl
private theorem va_sub : valAt v (expressions.sub a b) = integers.sub (valAt v a) (valAt v b) := rfl
private theorem va_mod : valAt v (expressions.mod a d) = integers.mod (valAt v a) d := rfl
private theorem va_sgn (b : Bool) : valAt v (expressions.sgn b a) = integers.sgn b (valAt v a) := by cases b <;> rfl
private theorem va_bit : valAt v (expressions.bit b) = integers.bit b := rfl
private theorem va_both : valAt v (expressions.both a b) = integers.both (valAt v a) (valAt v b) := rfl
private theorem va_xor : valAt v (expressions.xor a b) = integers.xor (valAt v a) (valAt v b) := rfl
private theorem va_isEq : valAt v (expressions.isEq a b) = integers.isEq (valAt v a) (valAt v b) := rfl
private theorem va_isLt : valAt v (expressions.isLt a b) = integers.isLt (valAt v a) (valAt v b) := rfl
private theorem va_all (v : Fin 3 → ℕ) (xs : List E) : valAt v (expressions.all xs) = integers.all (xs.map (valAt v)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change valAt v (expressions.both a (expressions.all xs)) = integers.both _ _
    rw [va_both,ih]; rfl
private theorem va_ite (v : Fin 3 → ℕ) (p : Prop) [Decidable p] (a b : E) :
    valAt v (if p then a else b) = if p then valAt v a else valAt v b := by split <;> rfl
private theorem va_length : valAt v (lengthP expressions i j) = lengthP integers (valAt v i) (valAt v j) := rfl

private theorem read_int (a : ℤ) (f : ℤ → ℤ) : integers.read a f = f a := rfl

private theorem va_passage (v) (i p z tm : E) (half : Bool) (ret : Frame E → E) (ret' : Frame ℤ → ℤ)
    (hr : ∀ f, valAt v (ret f) = ret' (f.map (valAt v))) :
    valAt v (passage expressions i p z tm half ret) =
      passage integers (valAt v i) (valAt v p) (valAt v z) (valAt v tm) half ret' := by
  by_cases h : integers.mod (integers.sub (valAt v tm) (integers.shift (integers.scale 6 (valAt v p)) 6)) 20 < 10 <;>
    simp only [passage,read_int,va_lt,va_eq,va_read,va_ite,hr,Frame.map,va_shift,va_add,va_neg,va_scale,
    va_c,va_div,va_sub,va_mod,va_sgn,h,ite_true,ite_false] <;> rfl

private theorem va_frame (v) (i j t : E) (ret : Frame E → E) (ret' : Frame ℤ → ℤ)
    (hr : ∀ f, valAt v (ret f) = ret' (f.map (valAt v))) :
    valAt v (withFrame expressions i j t ret) =
      withFrame integers (valAt v i) (valAt v j) (valAt v t) ret' := by
  simp only [withFrame,va_lt,va_length,va_add,va_passage v _ _ _ _ _ ret ret' hr,va_sub,va_c]

private theorem va_point (p q : E × E) : valAt v (pointEq expressions p q) =
    pointEq integers (Prod.map (valAt v) (valAt v) p) (Prod.map (valAt v) (valAt v) q) := rfl
private theorem va_fpos (v) (f : Frame E) (b : Bool) :
    Prod.map (valAt v) (valAt v) (fpos expressions f b) = fpos integers (f.map (valAt v)) b := rfl
private theorem va_posAdd (v) (p : E × E) (d : Dir) :
    Prod.map (valAt v) (valAt v) (posAdd expressions p d) = posAdd integers (Prod.map (valAt v) (valAt v) p) d := by cases d <;> rfl

private theorem va_patch (ps : List Cell) (x y : E) : valAt v (patch expressions ps x y) =
    patch integers ps (valAt v x) (valAt v y) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [patch,List.foldr_cons] at ih ⊢
    rw [va_eq,va_eq,ih]; rfl
private theorem va_ribbon : valAt v (ribbon expressions h x y d) =
    ribbon integers (valAt v h) (valAt v x) (valAt v y) d := rfl
private theorem va_ink (v) (f : Frame E) (x y : E) :
    valAt v (ink expressions f x y) = ink integers (f.map (valAt v)) (valAt v x) (valAt v y) := by
  simp only [ink,va_xor,va_patch,va_ribbon,va_ite,va_sub,va_c,va_sgn,Frame.map] <;> rfl

private abbrev pv (v : Fin 3 → ℕ) := Prod.map (valAt v) (valAt v)
private theorem va_fst (p : E × E) : valAt v p.1 = (pv v p).1 := rfl
private theorem va_snd (p : E × E) : valAt v p.2 = (pv v p).2 := rfl
private theorem va_coord (x y : E) : pv v (x,y) = (valAt v x,valAt v y) := rfl
private theorem va_dframe (v) (f : Frame E) (b : Bool) :
    dframe f b = dframe (f.map (valAt v)) b := rfl
private theorem va_turn (v) (f : Frame E) (b : Bool) :
    turnF f b = turnF (f.map (valAt v)) b := rfl

private theorem va_near (v) (p : E × E) (u v' t a want : E) :
    valAt v (withFrame expressions u v' t fun g => expressions.all
      [expressions.isEq (pointEq expressions p (fpos expressions g false)) (expressions.c 0),
       expressions.isEq (pointEq expressions p (fpos expressions g true)) (expressions.c 0),
       expressions.isEq (expressions.xor a (ink expressions g p.1 p.2)) want]) =
    withFrame integers (valAt v u) (valAt v v') (valAt v t) fun g => integers.all
      [integers.isEq (pointEq integers (pv v p) (fpos integers g false)) (integers.c 0),
       integers.isEq (pointEq integers (pv v p) (fpos integers g true)) (integers.c 0),
       integers.isEq (integers.xor (valAt v a) (ink integers g (pv v p).1 (pv v p).2)) (valAt v want)] := by
  apply va_frame
  intro f
  simp only [va_all,List.map_cons,List.map_nil,va_isEq,va_point,va_c,va_fpos,va_xor,va_ink]
  rfl

private theorem va_motion (v) (p : E × E) (b : Bool) (d : Dir) (i j t : E) :
    valAt v (withFrame expressions i j t fun g =>
      expressions.both (expressions.bit (dframe g b == d)) (pointEq expressions (fpos expressions g b) (posAdd expressions p d))) =
    withFrame integers (valAt v i) (valAt v j) (valAt v t) fun g =>
      integers.both (integers.bit (dframe g b == d)) (pointEq integers (fpos integers g b) (posAdd integers (pv v p) d)) := by
  apply va_frame
  intro f
  simp only [va_both,va_bit,va_point,va_fpos,va_posAdd]
  rfl

private theorem va_local (v) (i j t : E) (b : Bool) :
    valAt v (localTest expressions i j t b) = localTest integers (valAt v i) (valAt v j) (valAt v t) b := by
  unfold localTest
  apply va_frame
  intro f
  simp only [va_all,List.map_cons,List.map_nil,va_isEq,va_point,va_c,va_lt,va_sub,va_scale,va_fpos,va_eq,
    va_ink,va_bit,va_shift,va_add,va_ite,va_near,va_motion,pv,va_fst (fpos expressions f b), va_snd (fpos expressions f b)]
  rfl

private theorem va_moved (v) (x y : E) (b : Bool) (ls : List Cell) :
    (moved expressions x y b ls).map (pv v) = moved integers (valAt v x) (valAt v y) b ls := by
  simp only [moved,List.map_map]; rfl
private theorem va_now (v) (f : Frame E) : (nowPts expressions f).map (pv v) = nowPts integers (f.map (valAt v)) := by
  apply va_moved
private theorem va_base (v) (f : Frame E) : (basePts expressions f).map (pv v) = basePts integers (f.map (valAt v)) := by
  unfold basePts; cases h : f.base <;> simp [Frame.map,h,va_moved]
private theorem va_sweep (v) (f : Frame E) (h : E) : (sweepPts expressions f h).map (pv v) = sweepPts integers (f.map (valAt v)) (valAt v h) := by
  unfold sweepPts
  rw [va_moved,va_add,va_add,va_sgn,va_shift,va_neg]
  rfl
private theorem va_orig (v) (f g : Frame E) :
    valAt v (sameOrig expressions f g) = sameOrig integers (f.map (valAt v)) (g.map (valAt v)) := by
  simp only [sameOrig,va_ite,va_point,va_c,Frame.map]; rfl
private theorem va_parity (v) (p : E × E) (l : List (E × E)) :
    valAt v (parityAt expressions p l) = parityAt integers (pv v p) (l.map (pv v)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [parityAt,List.map_cons,List.foldr_cons] at ih ⊢
    rw [va_xor,va_point,ih]
private theorem va_even (v) (ls : List (E × E)) :
    valAt v (allEven expressions ls) = allEven integers (ls.map (pv v)) := by
  simp only [allEven,va_all,List.map_map,Function.comp_def,va_isEq,va_parity,va_c]
private theorem va_delta (v) (f g : Frame E) :
    valAt v (deltaOK expressions f g) = deltaOK integers (f.map (valAt v)) (g.map (valAt v)) := by
  simp only [deltaOK,va_eq,va_orig,va_c,va_even,List.map_append,List.map_cons,List.map_nil,
    va_sweep,va_now,va_base,va_shift,pv,va_fpos,apply_ite (List.map _)]
  rfl
private theorem va_frameCheck (v) (i : E) (f : Frame E) :
    valAt v (frameCheck expressions i f) = frameCheck integers (valAt v i) (f.map (valAt v)) := by
  simp only [frameCheck,va_all,List.map_nil,List.map_cons,va_lt,va_c,va_isEq,va_sub,va_shift,va_scale,va_bit]; rfl
private theorem va_deltaTest (v) (i j t : E) :
    valAt v (deltaTest expressions i j t) = deltaTest integers (valAt v i) (valAt v j) (valAt v t) := by
  unfold deltaTest
  apply va_frame
  intro f
  rw [va_frame v _ _ _ _ (fun g => integers.all [frameCheck integers (valAt v i) (f.map (valAt v)),
    frameCheck integers (valAt v i) g,deltaOK integers (f.map (valAt v)) g])]
  · rfl
  · intro g
    simp only [va_all,List.map_cons,List.map_nil,va_frameCheck,va_delta]

theorem transfer (v : Fin 3 → ℕ) (h : Bool) (s : Stage) (r : ℕ) (u : TaskKind) :
    eval (problem h s r u) v = let (i,j,t) := params integers h s r (v 0) (v 1) (v 2); query integers u i j t := by
  have hq (i j t : E) : valAt v (query expressions u i j t) =
      query integers u (valAt v i) (valAt v j) (valAt v t) := by
    cases u with
    | top => exact va_local v i j t false
    | bottom => exact va_local v i j t true
    | field => exact va_deltaTest v i j t
  cases h <;> cases s <;> apply hq

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

def passageI (i p z tm : ℤ) (half : Bool) : Frame ℤ :=
  let ox := 3*i+(if half then 1 else 0)
  let oy := if half then 3 else 0
  let mk (k : Kind) (q x y : ℤ) (v base : Bool) (h : ℤ) :=
    (⟨k,q.toNat,ox+integers.sgn half x,oy+integers.sgn half y,
      half.xor v,ox,oy,half,base,h⟩ : Frame ℤ)
  let start := 6*p+6
  let back := 6*p+20*z+16
  let tail := 12*p+20*z+16
  if tm<6 then mk .aa tm 0 0 false false 0 else
  if tm<start then
    let dt := tm+(-6); let h := dt/6
    let a := -h+(-1)
    mk .ac (dt-6*h) a a false true h else
  if tm<back then
    let dt := tm-start; let q := dt-20*(dt/20)
    if q<10 then mk .bd q (-p+(-1)) (-p+(-1)) false true p
    else mk (if p=0 then .ef else .bd) (q-10) (-p) (-p+2) true true p else
  if tm<tail then
    let dt := tm-back; let h := dt/6; let a := h-p
    mk .ac (dt-6*h) a (a+2) true true (p-h)
  else mk .cc (tm-tail) 0 2 true true 0

def frameI (i j t : ℤ) : Frame ℤ :=
  if t<lengthP integers i j then passageI i i j t false else
  if t<lengthP integers i j+lengthP integers j i then passageI i j i (t-lengthP integers i j) true
  else passageI i i j 0 false

private theorem passageI_correct (i p z tm : ℤ) (b : Bool) (ret : Frame ℤ → ℤ) :
    passage integers i p z tm b ret = ret (passageI i p z tm b) := by
  unfold passage passageI
  simp only [Ops.shift,Ops.mod,Ops.sub,integers,id_eq, ← sub_eq_add_neg]
  split_ifs <;> first | rfl | contradiction

theorem integer_frame (i j t : ℤ) (ret : Frame ℤ → ℤ) :
    withFrame integers i j t ret = ret (frameI i j t) := by
  unfold withFrame
  simp only [passageI_correct]
  change (if _ then _ else if _ then _ else _) = _
  unfold frameI
  split_ifs <;> first | rfl | contradiction

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

theorem ink_bit (f : Frame ℤ) (p : Cell) :
    ink integers f p.1 p.2 = 0 ∨ ink integers f p.1 p.2 = 1 := by
  have h (a b : ℤ) : integers.xor a b = 0 ∨ integers.xor a b = 1 := by
    change (if a=b then _ else _) = _ ∨ _; by_cases he : a=b <;> simp [he,Ops.xor,integers]
  exact h _ _

def inStrip (i : ℕ) (p : Cell) : Prop := -3 ≤ p.1-p.2-3*(i:ℤ) ∧ p.1-p.2-3*(i:ℤ) ≤ 1
instance (i : ℕ) (p : Cell) : Decidable (inStrip i p) := inferInstanceAs <| Decidable (_ ∧ _)

private def narrow (ps : List Cell) : Prop := ∀ p ∈ ps, -3 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 1
private instance (ps : List Cell) : Decidable (narrow ps) := by unfold narrow; infer_instance
private lemma patch_zero (ps : List Cell) (hs : narrow ps) (x y : ℤ) (hw : x-y < -3 ∨ 1 < x-y) :
    patch integers ps x y = 0 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have h := hs a (by simp)
    have hn : x-y ≠ a.1-a.2 := by omega
    have hr : narrow ps := fun p hp => hs p (by simp [hp])
    simpa [patch,Ops.sub,integers,hn,←sub_eq_add_neg] using ih hr

private lemma narrow_odd (k : Kind) (r : ℕ) (hr : r<10) : narrow (oddPoints k r) := by
  cases k <;> interval_cases r <;> decide +kernel

private lemma ribbon_zero (h x y d : ℤ) (hl : -1 ≤ d) (hu : d ≤ 1)
    (hw : x-y < -3 ∨ 1 < x-y) : ribbon integers h x y d = 0 := by
  simp only [ribbon,Ops.sub,Ops.isLt,integers,id_eq,←sub_eq_add_neg]
  split_ifs <;> omega

private lemma local_wide (f : Bool) (x y a b i : ℤ) (h : a-b=3*i+(if f then -2 else 0))
    (hx : x-y-3*i < -3 ∨ 1 < x-y-3*i) :
    integers.sgn f (integers.sub x a)-integers.sgn f (integers.sub y b) < -3 ∨
    1 < integers.sgn f (integers.sub x a)-integers.sgn f (integers.sub y b) := by
  cases f <;> simp [Ops.sgn,Ops.sub,integers] at * <;> omega

theorem ink_support (i : ℕ) (f : Frame ℤ) (p : Cell) (ht : f.tick<10)
    (hx : f.x-f.y=3*(i:ℤ)+(if f.flipped then -2 else 0))
    (ho : f.origX-f.origY=3*(i:ℤ)+(if f.half then -2 else 0))
    (hh : ¬inStrip i p) : ink integers f p.1 p.2 = 0 := by
  have outside : p.1-p.2-3*(i:ℤ) < -3 ∨ 1 < p.1-p.2-3*i := by unfold inStrip at hh; omega
  have hw := local_wide f.half p.1 p.2 _ _ _ ho outside
  have ht' := local_wide f.flipped p.1 p.2 _ _ _ hx outside
  have hs : narrow S0 := by decide
  simp only [ink,patch_zero _ hs _ _ hw,ribbon_zero _ _ _ (-1) (by decide) (by decide) hw,
    ribbon_zero _ _ _ 1 (by decide) (by decide) hw,patch_zero _ (narrow_odd _ _ ht) _ _ ht']
  cases f.base <;> rfl

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov
private theorem coverPass (half : Bool) (p z dt : ℕ) (ht : dt < 12*p+20*z+22) :
    ∃ s : Stage, ∃ r : ℕ, r < s.width ∧ ∃ a b c : ℕ,
      params integers half s r a b c =
        ((↑(if half then z else p) : ℤ), (↑(if half then p else z) : ℤ),
          (↑((if half then 12*z+20*p+22 else 0)+dt) : ℤ)) := by
  by_cases h0 : dt < 6
  · refine ⟨.start,dt,h0,p,z,0,?_⟩
    cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift] <;> omega
  by_cases h1 : dt < 6+6*p
  · let rep := (dt-6)/6
    let r := (dt-6)%6
    refine ⟨.go,r,Nat.mod_lt _ (by decide),rep,p-rep-1,z,?_⟩
    cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift,r,rep] <;> omega
  by_cases h2 : dt < 6+6*p+20*z
  · let q := (dt-(6+6*p))/20
    let u := (dt-(6+6*p))%20
    by_cases hu : u < 10
    · refine ⟨.wait,u,hu,p,q,z-q-1,?_⟩
      cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift,u,q] <;> omega
    · refine ⟨.wait2,u-10,by change u-10 < 10; dsimp [u]; omega,p,q,z-q-1,?_⟩
      cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift,u,q] <;> omega
  by_cases h3 : dt < 16+6*p+20*z
  · refine ⟨.turn,dt-(6+6*p+20*z),by change _ < 10; omega,p,z,0,?_⟩
    cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift] <;> omega
  by_cases h4 : dt < 16+12*p+20*z
  · let q := (dt-(16+6*p+20*z))/6
    let u := (dt-(16+6*p+20*z))%6
    refine ⟨.back,u,Nat.mod_lt _ (by decide),q,p-q-1,z,?_⟩
    cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift,u,q] <;> omega
  · refine ⟨.last,dt-(16+12*p+20*z),by change _ < 6; omega,p,z,0,?_⟩
    cases half <;> unfold params <;> simp [integers,lengthP,Ops.shift] <;> omega

theorem covered (i j t : ℕ) (ht : t < 32*(i+j)+44) :
    ∃ h : Bool, ∃ s : Stage, ∃ r : ℕ, r < s.width ∧ ∃ a b c : ℕ,
      params integers h s r a b c = ((i:ℤ),(j:ℤ),(t:ℤ)) := by
  by_cases ht' : t<12*i+20*j+22
  · obtain ⟨s,r,hr,a,b,c,h⟩ := coverPass false i j t ht'
    exact ⟨false,s,r,hr,a,b,c,by simpa using h⟩
  · let v := 12*i+20*j+22
    obtain ⟨s,r,hr,a,b,c,h⟩ := coverPass true j i (t-v) (by dsimp [v]; omega)
    refine ⟨true,s,r,hr,a,b,c,?_⟩
    rw [h]; simp [v]; omega
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_0_0 (v : Fin 3 → ℕ) : eval (problem false .start 0 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_0_1 (v : Fin 3 → ℕ) : eval (problem false .start 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_0_2 (v : Fin 3 → ℕ) : eval (problem false .start 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_1_0 (v : Fin 3 → ℕ) : eval (problem false .start 1 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_1_1 (v : Fin 3 → ℕ) : eval (problem false .start 1 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_1_2 (v : Fin 3 → ℕ) : eval (problem false .start 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_2_0 (v : Fin 3 → ℕ) : eval (problem false .start 2 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_2_1 (v : Fin 3 → ℕ) : eval (problem false .start 2 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_2_2 (v : Fin 3 → ℕ) : eval (problem false .start 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_3_0 (v : Fin 3 → ℕ) : eval (problem false .start 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_3_1 (v : Fin 3 → ℕ) : eval (problem false .start 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_3_2 (v : Fin 3 → ℕ) : eval (problem false .start 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_4_0 (v : Fin 3 → ℕ) : eval (problem false .start 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_4_1 (v : Fin 3 → ℕ) : eval (problem false .start 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_4_2 (v : Fin 3 → ℕ) : eval (problem false .start 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_5_0 (v : Fin 3 → ℕ) : eval (problem false .start 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_5_1 (v : Fin 3 → ℕ) : eval (problem false .start 5 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_start_5_2 (v : Fin 3 → ℕ) : eval (problem false .start 5 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_start (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .start r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_start_0_0 v
  · exact case_0_start_0_1 v
  · exact case_0_start_0_2 v
  · exact case_0_start_1_0 v
  · exact case_0_start_1_1 v
  · exact case_0_start_1_2 v
  · exact case_0_start_2_0 v
  · exact case_0_start_2_1 v
  · exact case_0_start_2_2 v
  · exact case_0_start_3_0 v
  · exact case_0_start_3_1 v
  · exact case_0_start_3_2 v
  · exact case_0_start_4_0 v
  · exact case_0_start_4_1 v
  · exact case_0_start_4_2 v
  · exact case_0_start_5_0 v
  · exact case_0_start_5_1 v
  · exact case_0_start_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_0_0 (v : Fin 3 → ℕ) : eval (problem false .go 0 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_0_1 (v : Fin 3 → ℕ) : eval (problem false .go 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_0_2 (v : Fin 3 → ℕ) : eval (problem false .go 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_1_0 (v : Fin 3 → ℕ) : eval (problem false .go 1 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_1_1 (v : Fin 3 → ℕ) : eval (problem false .go 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_1_2 (v : Fin 3 → ℕ) : eval (problem false .go 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_2_0 (v : Fin 3 → ℕ) : eval (problem false .go 2 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_2_1 (v : Fin 3 → ℕ) : eval (problem false .go 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_2_2 (v : Fin 3 → ℕ) : eval (problem false .go 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_3_0 (v : Fin 3 → ℕ) : eval (problem false .go 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_3_1 (v : Fin 3 → ℕ) : eval (problem false .go 3 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_3_2 (v : Fin 3 → ℕ) : eval (problem false .go 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_4_0 (v : Fin 3 → ℕ) : eval (problem false .go 4 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_4_1 (v : Fin 3 → ℕ) : eval (problem false .go 4 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_4_2 (v : Fin 3 → ℕ) : eval (problem false .go 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_5_0 (v : Fin 3 → ℕ) : eval (problem false .go 5 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_5_1 (v : Fin 3 → ℕ) : eval (problem false .go 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf (.split 0 .leaf .leaf)) (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_go_5_2 (v : Fin 3 → ℕ) : eval (problem false .go 5 .field) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_go (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .go r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_go_0_0 v
  · exact case_0_go_0_1 v
  · exact case_0_go_0_2 v
  · exact case_0_go_1_0 v
  · exact case_0_go_1_1 v
  · exact case_0_go_1_2 v
  · exact case_0_go_2_0 v
  · exact case_0_go_2_1 v
  · exact case_0_go_2_2 v
  · exact case_0_go_3_0 v
  · exact case_0_go_3_1 v
  · exact case_0_go_3_2 v
  · exact case_0_go_4_0 v
  · exact case_0_go_4_1 v
  · exact case_0_go_4_2 v
  · exact case_0_go_5_0 v
  · exact case_0_go_5_1 v
  · exact case_0_go_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_0_0 (v : Fin 3 → ℕ) : eval (problem false .wait 0 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_0_1 (v : Fin 3 → ℕ) : eval (problem false .wait 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_0_2 (v : Fin 3 → ℕ) : eval (problem false .wait 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_1_0 (v : Fin 3 → ℕ) : eval (problem false .wait 1 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_1_1 (v : Fin 3 → ℕ) : eval (problem false .wait 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_1_2 (v : Fin 3 → ℕ) : eval (problem false .wait 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_2_0 (v : Fin 3 → ℕ) : eval (problem false .wait 2 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_2_1 (v : Fin 3 → ℕ) : eval (problem false .wait 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_2_2 (v : Fin 3 → ℕ) : eval (problem false .wait 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_3_0 (v : Fin 3 → ℕ) : eval (problem false .wait 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_3_1 (v : Fin 3 → ℕ) : eval (problem false .wait 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_3_2 (v : Fin 3 → ℕ) : eval (problem false .wait 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_4_0 (v : Fin 3 → ℕ) : eval (problem false .wait 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_4_1 (v : Fin 3 → ℕ) : eval (problem false .wait 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_4_2 (v : Fin 3 → ℕ) : eval (problem false .wait 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_5_0 (v : Fin 3 → ℕ) : eval (problem false .wait 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_5_1 (v : Fin 3 → ℕ) : eval (problem false .wait 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_5_2 (v : Fin 3 → ℕ) : eval (problem false .wait 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_6_0 (v : Fin 3 → ℕ) : eval (problem false .wait 6 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_6_1 (v : Fin 3 → ℕ) : eval (problem false .wait 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_6_2 (v : Fin 3 → ℕ) : eval (problem false .wait 6 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_7_0 (v : Fin 3 → ℕ) : eval (problem false .wait 7 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_7_1 (v : Fin 3 → ℕ) : eval (problem false .wait 7 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_7_2 (v : Fin 3 → ℕ) : eval (problem false .wait 7 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_8_0 (v : Fin 3 → ℕ) : eval (problem false .wait 8 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_8_1 (v : Fin 3 → ℕ) : eval (problem false .wait 8 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_8_2 (v : Fin 3 → ℕ) : eval (problem false .wait 8 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_9_0 (v : Fin 3 → ℕ) : eval (problem false .wait 9 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_9_1 (v : Fin 3 → ℕ) : eval (problem false .wait 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait_9_2 (v : Fin 3 → ℕ) : eval (problem false .wait 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_wait (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .wait r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_wait_0_0 v
  · exact case_0_wait_0_1 v
  · exact case_0_wait_0_2 v
  · exact case_0_wait_1_0 v
  · exact case_0_wait_1_1 v
  · exact case_0_wait_1_2 v
  · exact case_0_wait_2_0 v
  · exact case_0_wait_2_1 v
  · exact case_0_wait_2_2 v
  · exact case_0_wait_3_0 v
  · exact case_0_wait_3_1 v
  · exact case_0_wait_3_2 v
  · exact case_0_wait_4_0 v
  · exact case_0_wait_4_1 v
  · exact case_0_wait_4_2 v
  · exact case_0_wait_5_0 v
  · exact case_0_wait_5_1 v
  · exact case_0_wait_5_2 v
  · exact case_0_wait_6_0 v
  · exact case_0_wait_6_1 v
  · exact case_0_wait_6_2 v
  · exact case_0_wait_7_0 v
  · exact case_0_wait_7_1 v
  · exact case_0_wait_7_2 v
  · exact case_0_wait_8_0 v
  · exact case_0_wait_8_1 v
  · exact case_0_wait_8_2 v
  · exact case_0_wait_9_0 v
  · exact case_0_wait_9_1 v
  · exact case_0_wait_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_0_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 0 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_0_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_0_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 0 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_1_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 1 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_1_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_1_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 1 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_2_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 2 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_2_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_2_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 2 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_3_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_3_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_3_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 3 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_4_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 4 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_4_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 4 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_4_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 4 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_5_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_5_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 5 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_5_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 5 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_6_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 6 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_6_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_6_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 6 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_7_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 7 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_7_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 7 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_7_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 7 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_8_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 8 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_8_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 8 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_8_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 8 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_9_0 (v : Fin 3 → ℕ) : eval (problem false .wait2 9 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_9_1 (v : Fin 3 → ℕ) : eval (problem false .wait2 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_wait2_9_2 (v : Fin 3 → ℕ) : eval (problem false .wait2 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_wait2 (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .wait2 r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_wait2_0_0 v
  · exact case_0_wait2_0_1 v
  · exact case_0_wait2_0_2 v
  · exact case_0_wait2_1_0 v
  · exact case_0_wait2_1_1 v
  · exact case_0_wait2_1_2 v
  · exact case_0_wait2_2_0 v
  · exact case_0_wait2_2_1 v
  · exact case_0_wait2_2_2 v
  · exact case_0_wait2_3_0 v
  · exact case_0_wait2_3_1 v
  · exact case_0_wait2_3_2 v
  · exact case_0_wait2_4_0 v
  · exact case_0_wait2_4_1 v
  · exact case_0_wait2_4_2 v
  · exact case_0_wait2_5_0 v
  · exact case_0_wait2_5_1 v
  · exact case_0_wait2_5_2 v
  · exact case_0_wait2_6_0 v
  · exact case_0_wait2_6_1 v
  · exact case_0_wait2_6_2 v
  · exact case_0_wait2_7_0 v
  · exact case_0_wait2_7_1 v
  · exact case_0_wait2_7_2 v
  · exact case_0_wait2_8_0 v
  · exact case_0_wait2_8_1 v
  · exact case_0_wait2_8_2 v
  · exact case_0_wait2_9_0 v
  · exact case_0_wait2_9_1 v
  · exact case_0_wait2_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_0_0 (v : Fin 3 → ℕ) : eval (problem false .turn 0 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_0_1 (v : Fin 3 → ℕ) : eval (problem false .turn 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_0_2 (v : Fin 3 → ℕ) : eval (problem false .turn 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_1_0 (v : Fin 3 → ℕ) : eval (problem false .turn 1 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_1_1 (v : Fin 3 → ℕ) : eval (problem false .turn 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_1_2 (v : Fin 3 → ℕ) : eval (problem false .turn 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_2_0 (v : Fin 3 → ℕ) : eval (problem false .turn 2 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_2_1 (v : Fin 3 → ℕ) : eval (problem false .turn 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_2_2 (v : Fin 3 → ℕ) : eval (problem false .turn 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_3_0 (v : Fin 3 → ℕ) : eval (problem false .turn 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_3_1 (v : Fin 3 → ℕ) : eval (problem false .turn 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_3_2 (v : Fin 3 → ℕ) : eval (problem false .turn 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_4_0 (v : Fin 3 → ℕ) : eval (problem false .turn 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_4_1 (v : Fin 3 → ℕ) : eval (problem false .turn 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_4_2 (v : Fin 3 → ℕ) : eval (problem false .turn 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_5_0 (v : Fin 3 → ℕ) : eval (problem false .turn 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_5_1 (v : Fin 3 → ℕ) : eval (problem false .turn 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_5_2 (v : Fin 3 → ℕ) : eval (problem false .turn 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_6_0 (v : Fin 3 → ℕ) : eval (problem false .turn 6 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_6_1 (v : Fin 3 → ℕ) : eval (problem false .turn 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_6_2 (v : Fin 3 → ℕ) : eval (problem false .turn 6 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_7_0 (v : Fin 3 → ℕ) : eval (problem false .turn 7 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_7_1 (v : Fin 3 → ℕ) : eval (problem false .turn 7 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_7_2 (v : Fin 3 → ℕ) : eval (problem false .turn 7 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_8_0 (v : Fin 3 → ℕ) : eval (problem false .turn 8 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_8_1 (v : Fin 3 → ℕ) : eval (problem false .turn 8 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_8_2 (v : Fin 3 → ℕ) : eval (problem false .turn 8 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_9_0 (v : Fin 3 → ℕ) : eval (problem false .turn 9 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_9_1 (v : Fin 3 → ℕ) : eval (problem false .turn 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_turn_9_2 (v : Fin 3 → ℕ) : eval (problem false .turn 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_turn (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .turn r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_turn_0_0 v
  · exact case_0_turn_0_1 v
  · exact case_0_turn_0_2 v
  · exact case_0_turn_1_0 v
  · exact case_0_turn_1_1 v
  · exact case_0_turn_1_2 v
  · exact case_0_turn_2_0 v
  · exact case_0_turn_2_1 v
  · exact case_0_turn_2_2 v
  · exact case_0_turn_3_0 v
  · exact case_0_turn_3_1 v
  · exact case_0_turn_3_2 v
  · exact case_0_turn_4_0 v
  · exact case_0_turn_4_1 v
  · exact case_0_turn_4_2 v
  · exact case_0_turn_5_0 v
  · exact case_0_turn_5_1 v
  · exact case_0_turn_5_2 v
  · exact case_0_turn_6_0 v
  · exact case_0_turn_6_1 v
  · exact case_0_turn_6_2 v
  · exact case_0_turn_7_0 v
  · exact case_0_turn_7_1 v
  · exact case_0_turn_7_2 v
  · exact case_0_turn_8_0 v
  · exact case_0_turn_8_1 v
  · exact case_0_turn_8_2 v
  · exact case_0_turn_9_0 v
  · exact case_0_turn_9_1 v
  · exact case_0_turn_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_0_0 (v : Fin 3 → ℕ) : eval (problem false .back 0 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf))) (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_0_1 (v : Fin 3 → ℕ) : eval (problem false .back 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_0_2 (v : Fin 3 → ℕ) : eval (problem false .back 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_1_0 (v : Fin 3 → ℕ) : eval (problem false .back 1 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_1_1 (v : Fin 3 → ℕ) : eval (problem false .back 1 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_1_2 (v : Fin 3 → ℕ) : eval (problem false .back 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_2_0 (v : Fin 3 → ℕ) : eval (problem false .back 2 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_2_1 (v : Fin 3 → ℕ) : eval (problem false .back 2 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_2_2 (v : Fin 3 → ℕ) : eval (problem false .back 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_3_0 (v : Fin 3 → ℕ) : eval (problem false .back 3 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_3_1 (v : Fin 3 → ℕ) : eval (problem false .back 3 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_3_2 (v : Fin 3 → ℕ) : eval (problem false .back 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_4_0 (v : Fin 3 → ℕ) : eval (problem false .back 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf (.split 0 .leaf .leaf)) (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_4_1 (v : Fin 3 → ℕ) : eval (problem false .back 4 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 1 .leaf (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_4_2 (v : Fin 3 → ℕ) : eval (problem false .back 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_5_0 (v : Fin 3 → ℕ) : eval (problem false .back 5 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_5_1 (v : Fin 3 → ℕ) : eval (problem false .back 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_back_5_2 (v : Fin 3 → ℕ) : eval (problem false .back 5 .field) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

theorem solution_0_back (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .back r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_back_0_0 v
  · exact case_0_back_0_1 v
  · exact case_0_back_0_2 v
  · exact case_0_back_1_0 v
  · exact case_0_back_1_1 v
  · exact case_0_back_1_2 v
  · exact case_0_back_2_0 v
  · exact case_0_back_2_1 v
  · exact case_0_back_2_2 v
  · exact case_0_back_3_0 v
  · exact case_0_back_3_1 v
  · exact case_0_back_3_2 v
  · exact case_0_back_4_0 v
  · exact case_0_back_4_1 v
  · exact case_0_back_4_2 v
  · exact case_0_back_5_0 v
  · exact case_0_back_5_1 v
  · exact case_0_back_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_0_0 (v : Fin 3 → ℕ) : eval (problem false .last 0 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_0_1 (v : Fin 3 → ℕ) : eval (problem false .last 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_0_2 (v : Fin 3 → ℕ) : eval (problem false .last 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_1_0 (v : Fin 3 → ℕ) : eval (problem false .last 1 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_1_1 (v : Fin 3 → ℕ) : eval (problem false .last 1 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_1_2 (v : Fin 3 → ℕ) : eval (problem false .last 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_2_0 (v : Fin 3 → ℕ) : eval (problem false .last 2 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_2_1 (v : Fin 3 → ℕ) : eval (problem false .last 2 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_2_2 (v : Fin 3 → ℕ) : eval (problem false .last 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_3_0 (v : Fin 3 → ℕ) : eval (problem false .last 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_3_1 (v : Fin 3 → ℕ) : eval (problem false .last 3 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_3_2 (v : Fin 3 → ℕ) : eval (problem false .last 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_4_0 (v : Fin 3 → ℕ) : eval (problem false .last 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_4_1 (v : Fin 3 → ℕ) : eval (problem false .last 4 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_4_2 (v : Fin 3 → ℕ) : eval (problem false .last 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_5_0 (v : Fin 3 → ℕ) : eval (problem false .last 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_5_1 (v : Fin 3 → ℕ) : eval (problem false .last 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_0_last_5_2 (v : Fin 3 → ℕ) : eval (problem false .last 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

theorem solution_0_last (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem false .last r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_0_last_0_0 v
  · exact case_0_last_0_1 v
  · exact case_0_last_0_2 v
  · exact case_0_last_1_0 v
  · exact case_0_last_1_1 v
  · exact case_0_last_1_2 v
  · exact case_0_last_2_0 v
  · exact case_0_last_2_1 v
  · exact case_0_last_2_2 v
  · exact case_0_last_3_0 v
  · exact case_0_last_3_1 v
  · exact case_0_last_3_2 v
  · exact case_0_last_4_0 v
  · exact case_0_last_4_1 v
  · exact case_0_last_4_2 v
  · exact case_0_last_5_0 v
  · exact case_0_last_5_1 v
  · exact case_0_last_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_0_0 (v : Fin 3 → ℕ) : eval (problem true .start 0 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_0_1 (v : Fin 3 → ℕ) : eval (problem true .start 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_0_2 (v : Fin 3 → ℕ) : eval (problem true .start 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_1_0 (v : Fin 3 → ℕ) : eval (problem true .start 1 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_1_1 (v : Fin 3 → ℕ) : eval (problem true .start 1 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_1_2 (v : Fin 3 → ℕ) : eval (problem true .start 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_2_0 (v : Fin 3 → ℕ) : eval (problem true .start 2 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_2_1 (v : Fin 3 → ℕ) : eval (problem true .start 2 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_2_2 (v : Fin 3 → ℕ) : eval (problem true .start 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_3_0 (v : Fin 3 → ℕ) : eval (problem true .start 3 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_3_1 (v : Fin 3 → ℕ) : eval (problem true .start 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_3_2 (v : Fin 3 → ℕ) : eval (problem true .start 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_4_0 (v : Fin 3 → ℕ) : eval (problem true .start 4 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_4_1 (v : Fin 3 → ℕ) : eval (problem true .start 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_4_2 (v : Fin 3 → ℕ) : eval (problem true .start 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_5_0 (v : Fin 3 → ℕ) : eval (problem true .start 5 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_5_1 (v : Fin 3 → ℕ) : eval (problem true .start 5 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_start_5_2 (v : Fin 3 → ℕ) : eval (problem true .start 5 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_start (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .start r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_start_0_0 v
  · exact case_1_start_0_1 v
  · exact case_1_start_0_2 v
  · exact case_1_start_1_0 v
  · exact case_1_start_1_1 v
  · exact case_1_start_1_2 v
  · exact case_1_start_2_0 v
  · exact case_1_start_2_1 v
  · exact case_1_start_2_2 v
  · exact case_1_start_3_0 v
  · exact case_1_start_3_1 v
  · exact case_1_start_3_2 v
  · exact case_1_start_4_0 v
  · exact case_1_start_4_1 v
  · exact case_1_start_4_2 v
  · exact case_1_start_5_0 v
  · exact case_1_start_5_1 v
  · exact case_1_start_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_0_0 (v : Fin 3 → ℕ) : eval (problem true .go 0 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_0_1 (v : Fin 3 → ℕ) : eval (problem true .go 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_0_2 (v : Fin 3 → ℕ) : eval (problem true .go 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_1_0 (v : Fin 3 → ℕ) : eval (problem true .go 1 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_1_1 (v : Fin 3 → ℕ) : eval (problem true .go 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf (.split 1 .leaf .leaf)) (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_1_2 (v : Fin 3 → ℕ) : eval (problem true .go 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_2_0 (v : Fin 3 → ℕ) : eval (problem true .go 2 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_2_1 (v : Fin 3 → ℕ) : eval (problem true .go 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_2_2 (v : Fin 3 → ℕ) : eval (problem true .go 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_3_0 (v : Fin 3 → ℕ) : eval (problem true .go 3 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_3_1 (v : Fin 3 → ℕ) : eval (problem true .go 3 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_3_2 (v : Fin 3 → ℕ) : eval (problem true .go 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_4_0 (v : Fin 3 → ℕ) : eval (problem true .go 4 .top) v = 1 :=
  check_sound (c := (.split 2 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_4_1 (v : Fin 3 → ℕ) : eval (problem true .go 4 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_4_2 (v : Fin 3 → ℕ) : eval (problem true .go 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_5_0 (v : Fin 3 → ℕ) : eval (problem true .go 5 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_5_1 (v : Fin 3 → ℕ) : eval (problem true .go 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 0 .leaf (.split 0 .leaf .leaf)) (.split 0 (.split 1 .leaf (.split 1 .leaf .leaf)) (.split 1 (.split 0 .leaf .leaf) (.split 1 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_go_5_2 (v : Fin 3 → ℕ) : eval (problem true .go 5 .field) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_go (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .go r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_go_0_0 v
  · exact case_1_go_0_1 v
  · exact case_1_go_0_2 v
  · exact case_1_go_1_0 v
  · exact case_1_go_1_1 v
  · exact case_1_go_1_2 v
  · exact case_1_go_2_0 v
  · exact case_1_go_2_1 v
  · exact case_1_go_2_2 v
  · exact case_1_go_3_0 v
  · exact case_1_go_3_1 v
  · exact case_1_go_3_2 v
  · exact case_1_go_4_0 v
  · exact case_1_go_4_1 v
  · exact case_1_go_4_2 v
  · exact case_1_go_5_0 v
  · exact case_1_go_5_1 v
  · exact case_1_go_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_0_0 (v : Fin 3 → ℕ) : eval (problem true .wait 0 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_0_1 (v : Fin 3 → ℕ) : eval (problem true .wait 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_0_2 (v : Fin 3 → ℕ) : eval (problem true .wait 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_1_0 (v : Fin 3 → ℕ) : eval (problem true .wait 1 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_1_1 (v : Fin 3 → ℕ) : eval (problem true .wait 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_1_2 (v : Fin 3 → ℕ) : eval (problem true .wait 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_2_0 (v : Fin 3 → ℕ) : eval (problem true .wait 2 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_2_1 (v : Fin 3 → ℕ) : eval (problem true .wait 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_2_2 (v : Fin 3 → ℕ) : eval (problem true .wait 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_3_0 (v : Fin 3 → ℕ) : eval (problem true .wait 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_3_1 (v : Fin 3 → ℕ) : eval (problem true .wait 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_3_2 (v : Fin 3 → ℕ) : eval (problem true .wait 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_4_0 (v : Fin 3 → ℕ) : eval (problem true .wait 4 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_4_1 (v : Fin 3 → ℕ) : eval (problem true .wait 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_4_2 (v : Fin 3 → ℕ) : eval (problem true .wait 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_5_0 (v : Fin 3 → ℕ) : eval (problem true .wait 5 .top) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_5_1 (v : Fin 3 → ℕ) : eval (problem true .wait 5 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_5_2 (v : Fin 3 → ℕ) : eval (problem true .wait 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_6_0 (v : Fin 3 → ℕ) : eval (problem true .wait 6 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_6_1 (v : Fin 3 → ℕ) : eval (problem true .wait 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_6_2 (v : Fin 3 → ℕ) : eval (problem true .wait 6 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_7_0 (v : Fin 3 → ℕ) : eval (problem true .wait 7 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_7_1 (v : Fin 3 → ℕ) : eval (problem true .wait 7 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_7_2 (v : Fin 3 → ℕ) : eval (problem true .wait 7 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_8_0 (v : Fin 3 → ℕ) : eval (problem true .wait 8 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_8_1 (v : Fin 3 → ℕ) : eval (problem true .wait 8 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_8_2 (v : Fin 3 → ℕ) : eval (problem true .wait 8 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_9_0 (v : Fin 3 → ℕ) : eval (problem true .wait 9 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_9_1 (v : Fin 3 → ℕ) : eval (problem true .wait 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait_9_2 (v : Fin 3 → ℕ) : eval (problem true .wait 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_wait (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .wait r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_wait_0_0 v
  · exact case_1_wait_0_1 v
  · exact case_1_wait_0_2 v
  · exact case_1_wait_1_0 v
  · exact case_1_wait_1_1 v
  · exact case_1_wait_1_2 v
  · exact case_1_wait_2_0 v
  · exact case_1_wait_2_1 v
  · exact case_1_wait_2_2 v
  · exact case_1_wait_3_0 v
  · exact case_1_wait_3_1 v
  · exact case_1_wait_3_2 v
  · exact case_1_wait_4_0 v
  · exact case_1_wait_4_1 v
  · exact case_1_wait_4_2 v
  · exact case_1_wait_5_0 v
  · exact case_1_wait_5_1 v
  · exact case_1_wait_5_2 v
  · exact case_1_wait_6_0 v
  · exact case_1_wait_6_1 v
  · exact case_1_wait_6_2 v
  · exact case_1_wait_7_0 v
  · exact case_1_wait_7_1 v
  · exact case_1_wait_7_2 v
  · exact case_1_wait_8_0 v
  · exact case_1_wait_8_1 v
  · exact case_1_wait_8_2 v
  · exact case_1_wait_9_0 v
  · exact case_1_wait_9_1 v
  · exact case_1_wait_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_0_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 0 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_0_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_0_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 0 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_1_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 1 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_1_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_1_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 1 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_2_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 2 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_2_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_2_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 2 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_3_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 3 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_3_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_3_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 3 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_4_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 4 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_4_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 4 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_4_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 4 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_5_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 5 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_5_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 5 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_5_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 5 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_6_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 6 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_6_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_6_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 6 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_7_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 7 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_7_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 7 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_7_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 7 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_8_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 8 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_8_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 8 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_8_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 8 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_9_0 (v : Fin 3 → ℕ) : eval (problem true .wait2 9 .top) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_9_1 (v : Fin 3 → ℕ) : eval (problem true .wait2 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf (.split 0 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_wait2_9_2 (v : Fin 3 → ℕ) : eval (problem true .wait2 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_wait2 (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .wait2 r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_wait2_0_0 v
  · exact case_1_wait2_0_1 v
  · exact case_1_wait2_0_2 v
  · exact case_1_wait2_1_0 v
  · exact case_1_wait2_1_1 v
  · exact case_1_wait2_1_2 v
  · exact case_1_wait2_2_0 v
  · exact case_1_wait2_2_1 v
  · exact case_1_wait2_2_2 v
  · exact case_1_wait2_3_0 v
  · exact case_1_wait2_3_1 v
  · exact case_1_wait2_3_2 v
  · exact case_1_wait2_4_0 v
  · exact case_1_wait2_4_1 v
  · exact case_1_wait2_4_2 v
  · exact case_1_wait2_5_0 v
  · exact case_1_wait2_5_1 v
  · exact case_1_wait2_5_2 v
  · exact case_1_wait2_6_0 v
  · exact case_1_wait2_6_1 v
  · exact case_1_wait2_6_2 v
  · exact case_1_wait2_7_0 v
  · exact case_1_wait2_7_1 v
  · exact case_1_wait2_7_2 v
  · exact case_1_wait2_8_0 v
  · exact case_1_wait2_8_1 v
  · exact case_1_wait2_8_2 v
  · exact case_1_wait2_9_0 v
  · exact case_1_wait2_9_1 v
  · exact case_1_wait2_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_0_0 (v : Fin 3 → ℕ) : eval (problem true .turn 0 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_0_1 (v : Fin 3 → ℕ) : eval (problem true .turn 0 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_0_2 (v : Fin 3 → ℕ) : eval (problem true .turn 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_1_0 (v : Fin 3 → ℕ) : eval (problem true .turn 1 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_1_1 (v : Fin 3 → ℕ) : eval (problem true .turn 1 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_1_2 (v : Fin 3 → ℕ) : eval (problem true .turn 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_2_0 (v : Fin 3 → ℕ) : eval (problem true .turn 2 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_2_1 (v : Fin 3 → ℕ) : eval (problem true .turn 2 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_2_2 (v : Fin 3 → ℕ) : eval (problem true .turn 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_3_0 (v : Fin 3 → ℕ) : eval (problem true .turn 3 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_3_1 (v : Fin 3 → ℕ) : eval (problem true .turn 3 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf (.split 0 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_3_2 (v : Fin 3 → ℕ) : eval (problem true .turn 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_4_0 (v : Fin 3 → ℕ) : eval (problem true .turn 4 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_4_1 (v : Fin 3 → ℕ) : eval (problem true .turn 4 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_4_2 (v : Fin 3 → ℕ) : eval (problem true .turn 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_5_0 (v : Fin 3 → ℕ) : eval (problem true .turn 5 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_5_1 (v : Fin 3 → ℕ) : eval (problem true .turn 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_5_2 (v : Fin 3 → ℕ) : eval (problem true .turn 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_6_0 (v : Fin 3 → ℕ) : eval (problem true .turn 6 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_6_1 (v : Fin 3 → ℕ) : eval (problem true .turn 6 .bottom) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_6_2 (v : Fin 3 → ℕ) : eval (problem true .turn 6 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_7_0 (v : Fin 3 → ℕ) : eval (problem true .turn 7 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_7_1 (v : Fin 3 → ℕ) : eval (problem true .turn 7 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_7_2 (v : Fin 3 → ℕ) : eval (problem true .turn 7 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_8_0 (v : Fin 3 → ℕ) : eval (problem true .turn 8 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_8_1 (v : Fin 3 → ℕ) : eval (problem true .turn 8 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_8_2 (v : Fin 3 → ℕ) : eval (problem true .turn 8 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_9_0 (v : Fin 3 → ℕ) : eval (problem true .turn 9 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_9_1 (v : Fin 3 → ℕ) : eval (problem true .turn 9 .bottom) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_turn_9_2 (v : Fin 3 → ℕ) : eval (problem true .turn 9 .field) v = 1 :=
  check_sound (c := (.split 0 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_turn (r : ℕ) (hr : r < 10) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .turn r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_turn_0_0 v
  · exact case_1_turn_0_1 v
  · exact case_1_turn_0_2 v
  · exact case_1_turn_1_0 v
  · exact case_1_turn_1_1 v
  · exact case_1_turn_1_2 v
  · exact case_1_turn_2_0 v
  · exact case_1_turn_2_1 v
  · exact case_1_turn_2_2 v
  · exact case_1_turn_3_0 v
  · exact case_1_turn_3_1 v
  · exact case_1_turn_3_2 v
  · exact case_1_turn_4_0 v
  · exact case_1_turn_4_1 v
  · exact case_1_turn_4_2 v
  · exact case_1_turn_5_0 v
  · exact case_1_turn_5_1 v
  · exact case_1_turn_5_2 v
  · exact case_1_turn_6_0 v
  · exact case_1_turn_6_1 v
  · exact case_1_turn_6_2 v
  · exact case_1_turn_7_0 v
  · exact case_1_turn_7_1 v
  · exact case_1_turn_7_2 v
  · exact case_1_turn_8_0 v
  · exact case_1_turn_8_1 v
  · exact case_1_turn_8_2 v
  · exact case_1_turn_9_0 v
  · exact case_1_turn_9_1 v
  · exact case_1_turn_9_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_0_0 (v : Fin 3 → ℕ) : eval (problem true .back 0 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_0_1 (v : Fin 3 → ℕ) : eval (problem true .back 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_0_2 (v : Fin 3 → ℕ) : eval (problem true .back 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_1_0 (v : Fin 3 → ℕ) : eval (problem true .back 1 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_1_1 (v : Fin 3 → ℕ) : eval (problem true .back 1 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_1_2 (v : Fin 3 → ℕ) : eval (problem true .back 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_2_0 (v : Fin 3 → ℕ) : eval (problem true .back 2 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_2_1 (v : Fin 3 → ℕ) : eval (problem true .back 2 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_2_2 (v : Fin 3 → ℕ) : eval (problem true .back 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_3_0 (v : Fin 3 → ℕ) : eval (problem true .back 3 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_3_1 (v : Fin 3 → ℕ) : eval (problem true .back 3 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_3_2 (v : Fin 3 → ℕ) : eval (problem true .back 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_4_0 (v : Fin 3 → ℕ) : eval (problem true .back 4 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 0 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_4_1 (v : Fin 3 → ℕ) : eval (problem true .back 4 .bottom) v = 1 :=
  check_sound (c := (.split 2 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_4_2 (v : Fin 3 → ℕ) : eval (problem true .back 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_5_0 (v : Fin 3 → ℕ) : eval (problem true .back 5 .top) v = 1 :=
  check_sound (c := (.split 1 (.split 2 .leaf .leaf) (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_5_1 (v : Fin 3 → ℕ) : eval (problem true .back 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_back_5_2 (v : Fin 3 → ℕ) : eval (problem true .back 5 .field) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

theorem solution_1_back (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .back r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_back_0_0 v
  · exact case_1_back_0_1 v
  · exact case_1_back_0_2 v
  · exact case_1_back_1_0 v
  · exact case_1_back_1_1 v
  · exact case_1_back_1_2 v
  · exact case_1_back_2_0 v
  · exact case_1_back_2_1 v
  · exact case_1_back_2_2 v
  · exact case_1_back_3_0 v
  · exact case_1_back_3_1 v
  · exact case_1_back_3_2 v
  · exact case_1_back_4_0 v
  · exact case_1_back_4_1 v
  · exact case_1_back_4_2 v
  · exact case_1_back_5_0 v
  · exact case_1_back_5_1 v
  · exact case_1_back_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_0_0 (v : Fin 3 → ℕ) : eval (problem true .last 0 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_0_1 (v : Fin 3 → ℕ) : eval (problem true .last 0 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_0_2 (v : Fin 3 → ℕ) : eval (problem true .last 0 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_1_0 (v : Fin 3 → ℕ) : eval (problem true .last 1 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_1_1 (v : Fin 3 → ℕ) : eval (problem true .last 1 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_1_2 (v : Fin 3 → ℕ) : eval (problem true .last 1 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_2_0 (v : Fin 3 → ℕ) : eval (problem true .last 2 .top) v = 1 :=
  check_sound (c := (.split 0 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_2_1 (v : Fin 3 → ℕ) : eval (problem true .last 2 .bottom) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_2_2 (v : Fin 3 → ℕ) : eval (problem true .last 2 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_3_0 (v : Fin 3 → ℕ) : eval (problem true .last 3 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_3_1 (v : Fin 3 → ℕ) : eval (problem true .last 3 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_3_2 (v : Fin 3 → ℕ) : eval (problem true .last 3 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_4_0 (v : Fin 3 → ℕ) : eval (problem true .last 4 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_4_1 (v : Fin 3 → ℕ) : eval (problem true .last 4 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_4_2 (v : Fin 3 → ℕ) : eval (problem true .last 4 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_5_0 (v : Fin 3 → ℕ) : eval (problem true .last 5 .top) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_5_1 (v : Fin 3 → ℕ) : eval (problem true .last 5 .bottom) v = 1 :=
  check_sound (c := (.split 1 .leaf .leaf)) (by decide +kernel) v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem case_1_last_5_2 (v : Fin 3 → ℕ) : eval (problem true .last 5 .field) v = 1 :=
  check_sound (c := .leaf) (by decide +kernel) v

theorem solution_1_last (r : ℕ) (hr : r < 6) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem true .last r u) v = 1 := by
  interval_cases r <;> cases u
  · exact case_1_last_0_0 v
  · exact case_1_last_0_1 v
  · exact case_1_last_0_2 v
  · exact case_1_last_1_0 v
  · exact case_1_last_1_1 v
  · exact case_1_last_1_2 v
  · exact case_1_last_2_0 v
  · exact case_1_last_2_1 v
  · exact case_1_last_2_2 v
  · exact case_1_last_3_0 v
  · exact case_1_last_3_1 v
  · exact case_1_last_3_2 v
  · exact case_1_last_4_0 v
  · exact case_1_last_4_1 v
  · exact case_1_last_4_2 v
  · exact case_1_last_5_0 v
  · exact case_1_last_5_1 v
  · exact case_1_last_5_2 v
end OMA.S_oeis_a017101.Kurkov

namespace OMA.S_oeis_a017101.Kurkov
open OMA.AntAffine
theorem table (h : Bool) (p : Stage) (r : ℕ) (hr : r < p.width) (u : TaskKind) (v : Fin 3 → ℕ) :
    eval (problem h p r u) v = 1 := by
  cases h <;> cases p
  · exact solution_0_start r hr u v
  · exact solution_0_go r hr u v
  · exact solution_0_wait r hr u v
  · exact solution_0_wait2 r hr u v
  · exact solution_0_turn r hr u v
  · exact solution_0_back r hr u v
  · exact solution_0_last r hr u v
  · exact solution_1_start r hr u v
  · exact solution_1_go r hr u v
  · exact solution_1_wait r hr u v
  · exact solution_1_wait2 r hr u v
  · exact solution_1_turn r hr u v
  · exact solution_1_back r hr u v
  · exact solution_1_last r hr u v
end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

private theorem universal (i j t : ℕ) (ht : t < 32*(i+j)+44) (task : TaskKind) :
    query integers task i j t = 1 := by
  obtain ⟨h,s,r,hr,a,b,c,hp⟩ := covered i j t ht
  let v : Fin 3 → ℕ := ![a,b,c]
  have h0 := table h s r hr task v
  rw [transfer] at h0
  change (let (x,y,z) := params integers h s r a b c; query integers task x y z) = 1 at h0
  simpa only [hp] using h0

def wf (n i t : ℤ) := frameI i (n-1-i) t
def bitAt (f : Frame ℤ) (p : Cell) := decide (ink integers f p.1 p.2 = 1)

private lemma all_cons_ne (a : ℤ) (l : List ℤ) :
    integers.all (a::l) ≠ 0 ↔ a ≠ 0 ∧ integers.all l ≠ 0 := by
  change (if a=0 then 0 else integers.all l) ≠ 0 ↔ _
  by_cases hh : a=0 <;> simp [hh]
private lemma isEq_ne (a b : ℤ) : integers.isEq a b ≠ 0 ↔ a=b := by
  change (if a=b then 1 else 0) ≠ 0 ↔ a=b; split <;> simp_all
private lemma bit_ne (b : Bool) : integers.bit b ≠ 0 ↔ b=true := by cases b <;> decide
private lemma pt_ne (p q : Cell) : pointEq integers p q ≠ 0 ↔ p=q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨z,w⟩
  simp only [pointEq,Ops.isEq,integers,id_eq,Prod.mk.injEq]
  split_ifs <;> omega
private lemma pt_zero (p q : Cell) : pointEq integers p q = 0 ↔ p ≠ q := by
  have h := not_congr (pt_ne p q)
  simpa only [not_not] using h

structure FrameBounds (i : ℤ) (f : Frame ℤ) : Prop where
  depth : 0 ≤ f.depth
  xy : f.x-f.y = 3*i+(if f.flipped then -2 else 0)
  origin : f.origX-f.origY = 3*i+(if f.half then -2 else 0)
  tick : f.tick<10

private theorem unpackBounds (i : ℤ) (f : Frame ℤ) (h : frameCheck integers i f ≠ 0) : FrameBounds i f := by
  simp only [frameCheck,all_cons_ne,isEq_ne,bit_ne,decide_eq_true_eq] at h
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hh := h.1
  change (if f.depth < 0 then (0:ℤ) else 1) ≠ 0 at hh
  split at hh <;> omega

theorem frames_checked (n t : ℕ) (i : Fin n) (ht : t<T n) :
    FrameBounds i.val (wf n i.val t) ∧ FrameBounds i.val (wf n i.val (t+1)) ∧
    deltaOK integers (wf n i.val t) (wf n i.val (t+1)) ≠ 0 := by
  have hj : ((n-1-i.val : ℕ) : ℤ) = n-1-(i.val:ℤ) := by omega
  have hh := universal i.val (n-1-i.val) t (by unfold T at ht; omega) .field
  change deltaTest integers _ _ _ = 1 at hh
  rw [hj] at hh
  have hn : deltaTest integers i.val ((n:ℤ)-1-i.val) t ≠ 0 := by omega
  simp only [deltaTest,integer_frame,all_cons_ne] at hn
  exact ⟨unpackBounds _ _ hn.1,unpackBounds _ _ hn.2.1,hn.2.2.1⟩

def foreign (n i : ℤ) (p : Cell) : Option ℤ :=
  let l := p.1-p.2-3*i
  if l<0 then
    if l < (-1) then (if 0 < i then some (i-1) else none) else none
  else if 0 < n-1-i then some (i+1) else none

def neighborsOK (n i t : ℤ) (p : Cell) (b : Bool) : Prop :=
  match foreign n i p with
  | none => bitAt (wf n i t) p = b
  | some j => p ≠ fpos integers (wf n j t) false ∧ p ≠ fpos integers (wf n j t) true ∧
    (bitAt (wf n i t) p ^^ bitAt (wf n j t) p) = b

structure Facts (n i t : ℕ) (b : Bool) : Prop where
  separated : (fpos integers (wf n i t) b) ≠ fpos integers (wf n i t) (!b)
  inside : inStrip i (fpos integers (wf n i t) b)
  neighbor : neighborsOK n i t (fpos integers (wf n i t) b) (turnF (wf n i t) b)
  marker : antF (wf n i t) b = ⟨(0,3),.west⟩ ↔ i=0 ∧ b=false ∧ t=20*n+3
  adv : antF (wf n i (t+1)) b = (antF (wf n i t) b).advance (turnF (wf n i t) b)

private lemma ink_as_bit (f : Frame ℤ) (p : Cell) :
    ink integers f p.1 p.2 = integers.bit (bitAt f p) := by
  unfold bitAt
  rcases ink_bit f p with hh|hh <;> rw [hh] <;> decide
private lemma bit_inj (x y : Bool) : integers.bit x = integers.bit y ↔ x=y := by cases x <;> cases y <;> decide
private lemma xor_bit (a b : Bool) : integers.xor (integers.bit a) (integers.bit b) = integers.bit (a ^^ b) := by cases a <;> cases b <;> decide

private theorem near_unpack (n i t : ℤ) (p : Cell) (b : Bool)
    (h : let a := ink integers (wf n i t) p.1 p.2
         let want := integers.bit b
         let chk := fun u v => withFrame integers u v t fun g =>
      integers.all [integers.isEq (pointEq integers p (fpos integers g false)) (integers.c 0),
        integers.isEq (pointEq integers p (fpos integers g true)) (integers.c 0),
        integers.isEq (integers.xor a (ink integers g p.1 p.2)) want]
         let l := p.1-p.2-3*i
         integers.lt l 0 (integers.lt l (-1)
       (integers.lt 0 i (chk (i-1) (n-1-i+1)) (integers.isEq a want)) (integers.isEq a want))
      (integers.lt 0 (n-1-i) (chk (i+1) (n-1-i-1)) (integers.isEq a want)) ≠ 0) :
    neighborsOK n i t p b := by
  unfold neighborsOK foreign
  have hm : n-1-i+1 = n-1-(i-1) := by ring
  have hp : n-1-i-1 = n-1-(i+1) := by ring
  revert h
  dsimp only
  have ltI (x y a b : ℤ) : integers.lt x y a b = if x < y then a else b := rfl
  simp only [ltI]
  have fr (a : ℤ) : frameI a (n-1-a) t = wf n a t := rfl
  split_ifs <;> simp only [integer_frame,hm,hp,fr,all_cons_ne,isEq_ne,show integers.c 0 = 0 from rfl,pt_zero,ink_as_bit _ p,
    xor_bit,bit_inj] <;> tauto

private theorem lessNo (x y : ℤ) (h : integers.lt x y 0 1 ≠ 0) : y ≤ x := by
  change (if x<y then (0:ℤ) else 1) ≠ 0 at h
  split at h <;> omega

private theorem mark_unpack (n i t : ℕ) (b : Bool) (f : Frame ℤ)
    (h : (if dframe f b = .west then pointEq integers (fpos integers f b) (0,3) else 0) =
      (if b then 0 else integers.eq i 0 (integers.isEq t (20*n+3)) 0)) :
    antF f b = ⟨(0,3),.west⟩ ↔ i=0 ∧ b=false ∧ t=20*n+3 := by
  have hpt : (fpos integers f b = (0,3) ∧ dframe f b = .west) ↔
      i=0 ∧ b=false ∧ t=20*n+3 := by
    have hn := congrArg (fun z : ℤ => z ≠ 0) h
    by_cases hd : dframe f b = .west <;> cases b <;>
      simp only [hd,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true,pt_ne] at * <;>
      change _ at hn <;>
      simp_all [isEq_ne,integers,Ops.isEq] <;> omega
  change (Ant.mk _ _ = Ant.mk _ _) ↔ _
  simpa only [Ant.mk.injEq,dframe] using hpt

private theorem adv_unpack (f g : Frame ℤ) (b : Bool)
    (h : integers.both (integers.bit (dframe g b == (dframe f b).turn (turnF f b)))
      (pointEq integers (fpos integers g b) (posAdd integers (fpos integers f b) ((dframe f b).turn (turnF f b)))) ≠ 0) :
    antF g b = (antF f b).advance (turnF f b) := by
  let d := (dframe f b).turn (turnF f b)
  have hh : dframe g b = d ∧ fpos integers g b = posAdd integers (fpos integers f b) d := by
    by_cases hd : dframe g b = d
    · refine ⟨hd,(pt_ne _ _).mp ?_⟩
      change (if integers.bit (dframe g b == d)=0 then 0 else _) ≠ 0 at h
      simpa [hd,Ops.bit,integers] using h
    · change (if integers.bit (dframe g b == d)=0 then 0 else _) ≠ 0 at h
      simp only [beq_eq_false_iff_ne.mpr hd] at h
      contradiction
  have hm : posAdd integers (fpos integers f b) d = d.move (fpos integers f b) := by cases d <;> rfl
  exact congrArg₂ Ant.mk (hh.2.trans hm) hh.1

theorem visits_checked (n t : ℕ) (i : Fin n) (ht : t<T n) (b : Bool) : Facts n i.val t b := by
  have hj : ((n-1-i.val : ℕ) : ℤ) = n-1-(i.val:ℤ) := by omega
  have h0 : localTest integers i.val ((n:ℤ)-1-i.val) t b ≠ 0 := by
    cases b with
    | false =>
      have h := universal i.val (n-1-i.val) t (by unfold T at ht; omega) .top
      change localTest integers _ _ _ false = 1 at h
      rw [hj] at h; omega
    | true =>
      have h := universal i.val (n-1-i.val) t (by unfold T at ht; omega) .bottom
      change localTest integers _ _ _ true = 1 at h
      rw [hj] at h; omega
  simp only [localTest,integer_frame,all_cons_ne,isEq_ne] at h0
  obtain ⟨hp,hl,hu,hn,hm,ha,_⟩ := h0
  have har : (i.val:ℤ)+((n:ℤ)-1-i.val)+1=n := by ring
  refine ⟨(pt_zero _ _).mp hp,⟨lessNo _ _ hl,lessNo _ _ hu⟩,?_,?_,adv_unpack _ _ _ ha⟩
  · apply near_unpack
    simp only [integer_frame]
    exact hn
  · apply mark_unpack
    change (if _ then _ else _) = (if b then _ else integers.eq _ _ (integers.isEq _ (20*((i.val:ℤ)+(n-1-i.val)+1)+3)) _) at hm
    rwa [har] at hm

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

def paint {ι : Type*} [Fintype ι] (B : ι → Bool) : ZMod 2 :=
  ∑ i, if B i then 1 else 0

theorem paint_update {ι : Type*} [Fintype ι] (B B' A : ι → Bool)
    (uniq : ∀ i j, A i = true → A j = true → i=j)
    (upd : ∀ i, B' i = (B i ^^ A i)) :
    decide (paint B' ≠ 0) = (decide (paint B ≠ 0) ^^ decide (∃ i, A i = true)) := by
  classical
  have H : paint B' = paint B + paint A := by
    unfold paint
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [upd]
    cases B i <;> cases A i <;> decide
  by_cases hh : ∃ i, A i = true
  · obtain ⟨j,hj⟩ := hh
    have U : paint A = 1 := by
      unfold paint
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ ne
        have : A i = false := Bool.eq_false_iff.mpr (fun hi => ne (uniq i j hi hj))
        simp [this]
      · simp
    simp only [H,U,decide_eq_true (show ∃ i, A i = true from ⟨j,hj⟩), Bool.xor_true]
    generalize paint B = v
    fin_cases v <;> decide
  · have Z : paint A = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [Bool.eq_false_iff.mpr (fun hi => hh ⟨i,hi⟩)]
    simp [H,Z,hh]

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

def ants (n t : ℕ) (i : Fin n) (b : Bool) := antF (wf n i.val t) b
def blockInk (n t : ℕ) (p : Cell) (i : Fin n) := bitAt (wf n i.val t) p
def field (n t : ℕ) (p : Cell) := decide (paint (blockInk n t p) ≠ 0)
def turns (n t : ℕ) (i : Fin n) (b : Bool) := turnF (wf n i.val t) b

private theorem choose_foreign {n} (i k : Fin n) (p : Cell) (hi : inStrip i.val p)
    (hk : inStrip k.val p) (ne : k≠i) : foreign n i.val p = some (k.val:ℤ) := by
  have hne : k.val ≠ i.val := fun e => ne (Fin.ext e)
  unfold inStrip at hi hk
  unfold foreign
  dsimp only
  split_ifs <;> (try simp only [Option.some.injEq]) <;> first | omega | contradiction

private theorem foreign_valid {n} (i : Fin n) (p : Cell) {j : ℤ} (h : foreign n i.val p=some j) :
    ∃ k : Fin n, (k.val:ℤ)=j ∧ k≠i := by
  unfold foreign at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  · refine ⟨⟨i.val-1,by omega⟩,by dsimp only; omega,?_⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨⟨i.val+1,by omega⟩,by dsimp only; omega,?_⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma unpainted {n} (t : ℕ) (ht : t<T n) (p : Cell) (i : Fin n) (h : ¬ inStrip i.val p) :
    blockInk n t p i = false := by
  have b := (frames_checked n t i ht).1
  have v := ink_support i.val _ p b.tick b.xy b.origin h
  simp [blockInk,bitAt,v]

private theorem onePaint {ι : Type*} [Fintype ι] (B : ι → Bool) (i : ι)
    (h : ∀ j, j≠i → B j = false) : decide (paint B ≠ 0) = B i := by
  classical
  unfold paint
  rw [Finset.sum_eq_single i]
  · cases B i <;> decide
  · intro j _ hn; simp [h j hn]
  · simp

private theorem twoPaint {ι : Type*} [Fintype ι] (B : ι → Bool) (i j : ι) (hne : j≠i)
    (h : ∀ k, k≠i → k≠j → B k=false) : decide (paint B ≠ 0) = (B i ^^ B j) := by
  classical
  have eqs : paint B = ∑ k ∈ ({i,j} : Finset ι), (if B k then 1 else 0 : ZMod 2) := by
    unfold paint
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    simp [h k (fun z => hn (Or.inl z)) (fun z => hn (Or.inr z))]
  rw [eqs]
  simp only [Finset.sum_insert (by simpa using hne.symm : i ∉ ({j} : Finset ι)),Finset.sum_singleton]
  cases B i <;> cases B j <;> decide

theorem field_color {n t} (ht : t<T n) (i : Fin n) (b : Bool) :
    field n t (ants n t i b).pos = turns n t i b := by
  let p := (ants n t i b).pos
  have H := visits_checked n t i ht b
  have near := H.neighbor
  change neighborsOK n i.val t p (turns n t i b) at near
  unfold neighborsOK at near
  cases hh : foreign n i.val p with
  | none =>
    rw [hh] at near
    apply Eq.trans (onePaint (blockInk n t p) i _) near
    intro k hk
    apply unpainted t ht p k
    intro hs
    have := choose_foreign i k p H.inside hs hk
    simp [hh] at this
  | some j =>
    obtain ⟨k,rfl,hki⟩ := foreign_valid i p hh
    rw [hh] at near
    apply Eq.trans (twoPaint (blockInk n t p) i k hki _) near.2.2
    intro z hzi hzk
    apply unpainted t ht p z
    intro hs
    have hj := choose_foreign i z p H.inside hs hzi
    rw [hh] at hj
    exact hzk (Fin.ext (by simpa using hj.symm))

theorem distinct_before {n t} (ht : t<T n) (i : Fin n) (b : Bool) (j : Fin n) (d : Bool)
    (he : (ants n t i b).pos = (ants n t j d).pos) : i=j ∧ b=d := by
  by_cases hij : i=j
  · subst j
    refine ⟨rfl,?_⟩
    by_contra h
    have hb : d = !b := by cases d <;> cases b <;> simp_all
    exact (visits_checked n t i ht b).separated (hb ▸ he)
  · have H := visits_checked n t i ht b
    let p := (ants n t i b).pos
    have hs : inStrip j.val p := by
      change inStrip j.val (ants n t i b).pos
      rw [he]; exact (visits_checked n t j ht d).inside
    have hj := choose_foreign i j p H.inside hs (Ne.symm hij)
    have hh := H.neighbor
    change neighborsOK n i.val t p _ at hh
    unfold neighborsOK at hh
    rw [hj] at hh
    cases d
    · exact False.elim (hh.1 he)
    · exact False.elim (hh.2.1 he)

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

private lemma L_int (i j : ℤ) : lengthP integers i j = 12*i+20*j+22 := rfl
private theorem init_frame {n} (i : Fin n) : wf n i.val 0 = passageI i.val i.val (n-1-i.val) 0 false := by
  unfold wf frameI
  simp [L_int,show (0:ℤ)<12*i.val+20*((n:ℤ)-1-i.val)+22 by omega]

private theorem end_frame {n} (i : Fin n) : wf n i.val (T n) = wf n i.val 0 := by
  rw [init_frame]
  unfold wf frameI
  simp only [L_int,T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  split_ifs <;> first | rfl | omega

private lemma seed_pos {n} (i : Fin n) (b : Bool) : ants n 0 i b = seedAnt i b := by
  unfold ants
  simp only [Nat.cast_zero,init_frame]
  have m0 : micro .aa 0 false = (⟨(0,0),.north⟩,false) := by decide +kernel
  have m1 : micro .aa 0 true = (⟨(1,2),.north⟩,false) := by decide +kernel
  cases b <;> simp [passageI,antF,fpos,m0,m1,seedAnt,Ops.sgn,integers,direction]


private lemma field_start {n} (x : Cell) : field n 0 x = false := by
  have h (i : Fin n) : blockInk n 0 x i = false := by
    unfold blockInk bitAt
    simp only [Nat.cast_zero,init_frame]
    have hh : ribbon integers 0 x.1 x.2 1 = 0 := by
      simp only [ribbon,Ops.sub,Ops.isLt,integers,id_eq]
      split_ifs <;> omega
    have rz (a b d : ℤ) : ribbon integers 0 a b d=0 := by
      simp only [ribbon,Ops.sub,Ops.isLt,integers,id_eq]
      split_ifs <;> omega
    change decide (integers.xor (integers.xor (integers.xor 0 (ribbon integers 0 _ _ (-1)))
      (ribbon integers 0 _ _ 1)) 0 = 1) = false
    rw [rz,rz]; decide
  simp [field,paint,h]

theorem kernel_return {n} (i : Fin n) (b : Bool) : ants n (T n) i b = ants n 0 i b := by
  simp only [ants,end_frame,Nat.cast_zero]

theorem kernel_field_return {n} (x : Cell) : field n (T n) x = field n 0 x := by
  simp only [field,paint,blockInk,end_frame,Nat.cast_zero]

theorem origin_ants {n} : ants n 0 = seedAnt := funext fun i => funext (seed_pos i)
theorem origin_clear (n : ℕ) (x : Cell) : field n 0 x = false := field_start x

end OMA.S_oeis_a017101.Kurkov


namespace OMA.S_oeis_a017101.Kurkov

private lemma even_bits (ls : List Cell) : allEven integers ls = 0 ∨ allEven integers ls = 1 := by
  have H (xs : List ℤ) : integers.all xs=0 ∨ integers.all xs=1 := by
    induction xs with
    | nil => exact Or.inr rfl
    | cons a ls ih =>
      change (if a=0 then 0 else integers.all ls) = 0 ∨ (if a=0 then 0 else integers.all ls) = 1
      by_cases h : a=0 <;> simp_all
  exact H _
private lemma delta_one (f g : Frame ℤ) (h : deltaOK integers f g ≠ 0) : deltaOK integers f g=1 := by
  have H (x y a b : ℤ) : integers.eq x y a b = (if x=y then a else b) := rfl
  unfold deltaOK at h ⊢
  dsimp only at h ⊢
  simp only [H] at h ⊢
  split_ifs at h ⊢ <;> first | contradiction | exact (even_bits _).resolve_left h

private def fired (n t : ℕ) (p : Cell) (i : Fin n) : Bool :=
  decide (p=(ants n t i false).pos ∨ p=(ants n t i true).pos)

private lemma fired_iff {n t} (i : Fin n) (p : Cell) :
    fired n t p i=true ↔ ∃ b, (ants n t i b).pos=p := by
  simp only [fired,decide_eq_true_eq]; constructor
  · rintro (h|h)
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  · rintro ⟨b,h⟩; cases b <;> simp [h]

private theorem flip_block {n t} (ht : t<T n) (i : Fin n) (p : Cell) :
    blockInk n (t+1) p i = (blockInk n t p i ^^ fired n t p i) := by
  have ⟨hf,hg,hd⟩ := frames_checked n t i ht
  have he := delta_sound _ _ hf.depth hg.depth (delta_one _ _ hd)
    (visits_checked n t i ht false).separated p.1 p.2
  unfold blockInk bitAt fired ants
  simp only [Nat.cast_add,Nat.cast_one]
  change decide (_ = (1:ℤ)) = (decide (_ = (1:ℤ)) ^^ decide (p=fpos _ _ false ∨ p=fpos _ _ true))
  rw [show (p.1,p.2)=p from Prod.mk.eta] at he
  by_cases h : ink integers (wf n i.val t) p.1 p.2 = 1 <;>
  by_cases k : p=fpos integers (wf n i.val t) false ∨ p=fpos integers (wf n i.val t) true <;>
    simp_all [Xor']

private theorem flip_field {n t} (ht : t<T n) (p : Cell) :
    field n (t+1) p = if ∃ i b, (ants n t i b).pos=p then !(field n t p) else field n t p := by
  classical
  have hu (i j : Fin n) (hi : fired n t p i=true) (hj : fired n t p j=true) : i=j := by
    obtain ⟨b,hb⟩ := (fired_iff i p).mp hi
    obtain ⟨d,hd⟩ := (fired_iff j p).mp hj
    exact (distinct_before ht i b j d (hb.trans hd.symm)).1
  have hfun := paint_update (blockInk n t p) (blockInk n (t+1) p) (fired n t p) hu
    (fun i => flip_block ht i p)
  have evt : (∃ i, fired n t p i=true) ↔ ∃ i b, (ants n t i b).pos=p :=
    exists_congr (fun i => fired_iff i p)
  unfold field
  rw [hfun]
  by_cases h : ∃ i b, (ants n t i b).pos=p
  · simp only [if_pos h,evt.mpr h,decide_true,Bool.xor_true]
  · have ha : ¬ ∃ i, fired n t p i=true := fun he => h (evt.mp he)
    simp only [if_neg h,ha,decide_false,Bool.xor_false]

theorem result : Statement := by
  intro n hn
  apply schedule_solution (ants n) (field n) (turns n)
  · exact origin_ants
  · have h : ants n (T n) = ants n 0 := funext fun i => funext (kernel_return i)
    rw [h,origin_ants]
  · exact origin_clear n
  · intro x; rw [kernel_field_return,origin_clear]
  · intro t ht i b; exact (visits_checked n t i ht b).adv
  · intro t ht i b; exact field_color ht i b
  · intro t ht i b j d h
    rcases lt_or_eq_of_le ht with hh | rfl
    · exact distinct_before hh i b j d h
    · rw [kernel_return,kernel_return] at h
      exact distinct_before (by unfold T; omega) i b j d h
  · exact fun t ht p => flip_field ht p
  · intro t ht; constructor
    · rintro ⟨i,b,h⟩
      exact ((visits_checked n t i ht b).marker.mp h).2.2
    · intro he
      exact ⟨⟨0,hn⟩,false,(visits_checked n t ⟨0,hn⟩ ht false).marker.mpr ⟨rfl,rfl,he⟩⟩

end OMA.S_oeis_a017101.Kurkov

theorem OMA.solution : type_of% @OMA.S_oeis_a017101.main := OMA.S_oeis_a017101.Kurkov.result
