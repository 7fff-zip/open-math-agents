import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.

/-! Erdős problem 1052, step R1.H3.R1.H3 (core 3^5, 2^33 | a): a verified exhaustive search.
A computable checker (namespace C1052) recomputes the dyadic-window search of the near-miss
method; its soundness is proved below, and the search itself runs in the kernel, cut into
chunks (theorems g<i>) to bound kernel memory. -/

namespace C1052

/-- Search tree of composite values with a divisor witness. -/
inductive Tr where
  | e : Tr
  | n : Tr → Nat → Nat → Tr → Tr

def Tr.mem (v : Nat) : Tr → Bool
  | .e => false
  | .n l k _ r => if v == k then true else if v < k then Tr.mem v l else Tr.mem v r

def Tr.ok : Tr → Bool
  | .e => true
  | .n l k w r => (1 < w && w < k && k % w == 0) && Tr.ok l && Tr.ok r

def lcmUpTo : Nat → Nat
  | 0 => 1
  | f+1 => Nat.lcm (f+1) (lcmUpTo f)

def SB : Nat := 4095
/-- lcm(1..4095), written out; `LS_eq` checks it -/
def LS : Nat := 15387534408350567149103713484978124732444746125379805004476971435979172511803707825859280820038431294144575580507457442919191797500294718765889545608859222206521130466900293387865686178340009161674666819982089523043835462128422016511988178647232804918725448146735046181923298697059795573520910473864255788954298629468720224345514287056596541096128141260811570684861058282288145503386466341921611510267888721987391383342522794363868915031274757972243038160121256632322662525425157017575761051822681927590260715099906272268392540287399772707447658106576532853695753737324974247015506989887421164886664263809793636532511687920718394043680776936191762080456390529239986601823862869108416248465349726572977430335676800070661802175378233189835005080877764817399105328469197485228477073883947479441673771966754159040588223689010518519215068974465087369595907971658188728868007602217338273764508305410391727885128674240828641912698034725534894044553132197089341937191111387845980601531582038852791385410230037830356230784067126523146746677919942406937937182680068003181196413105005006449779340058123259203949900501484744022074555122486314104530624481946560183597617814875930433205370854703740492859143675779153174576142299803695283147952056752259349950376785835974956858939891067478744965526607331478779764507890694474219711654044293122268224307170242886705138319557074601348952699258214617105065526369237167368927548911889984378652152122110181361722790561163811802636330571112174965800583928563475940340131870593759819350931589914786771762351528679054321610612460032817644429969966856516530207980489669078553860234536490302255322403022670722513822672657095445444063298522644080125214257341776116800379644635550729607333101506718370895215590420329557158279633620622537998547651217631571200000

def isComp (t : Tr) (v : Nat) : Bool := (SB < v && Nat.gcd v LS != 1) || t.mem v

structure Cand where
  v : Nat
  j : Nat
  l : List Nat
  rl : Bool

structure St where
  wn : Nat
  wd : Nat
  used : Nat
  opens : List Nat
  resv : Bool
  xs : List Nat
deriving DecidableEq

def RMOD : Nat := 17179869184
def WMN : Nat := 4482558809911421042688
def WMD : Nat := 2250502776992565297274

/-- subset products of `os` bounded by `B`, with their prime lists -/
def sp : List Nat → Nat → List (Nat × List Nat)
  | [], _ => [(1, [])]
  | o :: os, B => sp os B ++ (if o ≤ B then (sp os (B / o)).map (fun p => (o * p.1, o :: p.2)) else [])

def mkC (t : Tr) (N lam j : Nat) (acc : List Cand) (p : Nat × List Nat) : List Cand :=
  let b := lam * p.1
  let tt := Nat.log2 (N / b)
  let v := (b <<< (tt + 1)) - 1
  if v + 1 < 2 * N && v != 31 && v != 61 && !isComp t v then
    { v := v, j := j, l := p.2, rl := tt == 0 && v % RMOD == 1 } :: acc
  else acc

/-- all subset products of `os` (times d) bounded via `B`, fed to `mkC` -/
noncomputable def enumS (t : Tr) (N lam j : Nat) (os : List Nat) : Nat → Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List Cand → List Cand)
    (fun _ d l acc => mkC t N lam j acc (d, l))
    (fun o _ ih B d l acc =>
      if o ≤ B then ih (B / o) (o * d) (o :: l) (ih B d l acc) else ih B d l acc)
    os

/-- candidates for j = j0, j0+1, ..., j0 + f (lam = 3^j0) -/
noncomputable def genJ (t : Tr) (N : Nat) (os : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih j lam acc =>
      if lam < N then ih (j+1) (3*lam) (enumS t N lam j os ((N-1) / lam) 1 [] acc) else acc)
    f

def cle (a b : Cand) : Bool := a.v ≤ b.v

def ins (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => if c.v ≤ d.v then c :: d :: ds else d :: ins c ds

def srt : List Cand → List Cand
  | [] => []
  | c :: cs => ins c (srt cs)

noncomputable def gen (t : Tr) (N : Nat) (s : St) : List Cand :=
  srt (genJ t N s.opens (5 - s.used + 1) 0 1 [])

def lowKill (s : St) (pos : Nat) : Bool :=
  let e := s.opens.length + (5 - s.used)
  s.wn * (pos + 1) ^ (e + 1) * WMD < WMN * s.wd * ((pos - 1) ^ e * (pos - 3))

def allowed (j : Nat) (rl : Bool) (k : Nat) (resv : Bool) : Bool :=
  j ≤ k && (!(resv && j == k) || (rl && 1 ≤ j))

def valid (s : St) (c : Cand) : Bool :=
  c.l.all (fun o => s.opens.contains o) && allowed c.j c.rl (5 - s.used) s.resv

def insC (s : St) (c : Cand) : St :=
  { wn := s.wn * (c.v + 1), wd := s.wd * c.v, used := s.used + c.j,
    opens := s.opens.filter (fun o => !c.l.contains o) ++ [c.v],
    resv := s.resv && !(c.rl && 1 ≤ c.j), xs := c.v :: s.xs }

def upKill (s : St) : Bool := 243 * s.wd ≤ 122 * s.wn
def resKill (s : St) : Bool := s.resv && 5 ≤ s.used

structure Cut where
  N : Nat
  xs : List Nat

def v3 : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, m => if m % 3 == 0 then v3 f (m / 3) + 1 else 0

def stStep (s : St) (x : Nat) : St :=
  { wn := s.wn * (x + 1), wd := s.wd * x, used := s.used + v3 64 (x + 1),
    opens := s.opens.filter (fun o => (x + 1) % o != 0) ++ [x],
    resv := s.resv && !((x + 1) % 4 == 2 && x % RMOD == 1 && (x + 1) % 3 == 0),
    xs := x :: s.xs }

def st0 : St := { wn := 1984, wd := 1891, used := 0, opens := [], resv := true, xs := [] }

/-- state from the inserted primes, listed newest first -/
def stOf (xs : List Nat) : St := xs.reverse.foldl stStep st0

/-- the branch where candidate `c` is put into the set -/
def inc (ih : Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (N : Nat) (s : St) (c : Cand) (L' : List Cand) (cs : List Cut) : Option (List Cut) :=
  if valid s c then
    (if upKill (insC s c) || resKill (insC s c) then some cs else ih N (c.v + 1) (insC s c) L' cs)
  else some cs

/-- one step of the search, given the recursive call `ih` -/
noncomputable def step (t : Tr) (ih : Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (N pos : Nat) (s : St) (L : List Cand) (cs : List Cut) : Option (List Cut) :=
  if lowKill s pos then some cs else
  match L with
  | [] =>
    match cs with
    | c :: cs' =>
      if 2 * N - 1 == c.N && s.xs == c.xs then (if s == stOf c.xs then some cs' else none)
      else ih (2 * N - 1) (2 * N - 1) s (gen t (2 * N - 1) s) cs
    | [] => ih (2 * N - 1) (2 * N - 1) s (gen t (2 * N - 1) s) cs
  | c :: L' =>
    if c.v < pos then ih N pos s L' cs else
    match inc ih N s c L' cs with
    | none => none
    | some cs1 => ih N (c.v + 1) s L' cs1

noncomputable def dfs (t : Tr) (fuel : Nat) : Nat → Nat → St → List Cand → List Cut → Option (List Cut) :=
  Nat.rec (motive := fun _ => Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (fun _ _ _ _ _ => none) (fun _ ih => step t ih) fuel

noncomputable def checkCut (t : Tr) (fuel : Nat) (c : Cut) (cs : List Cut) : Bool :=
  let s := stOf c.xs
  match dfs t fuel c.N c.N s (gen t c.N s) cs with
  | some [] => true
  | _ => false


/- Part A: elementary facts about the computable checker. -/

theorem tr_sound : ∀ (t : Tr), Tr.ok t = true → ∀ v, Tr.mem v t = true → ¬ v.Prime := by
  intro t
  induction t with
  | e => intro _ v h; simp [Tr.mem] at h
  | n l k w r ihl ihr =>
    intro hok v hm hp
    simp only [Tr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, hr⟩ := hok
    simp only [Tr.mem] at hm
    by_cases hv : v = k
    · subst hv
      have hdvd : w ∣ v := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    · simp only [beq_iff_eq, hv, if_false] at hm
      split_ifs at hm
      · exact ihl hl v hm hp
      · exact ihr hr v hm hp

theorem lcm_prime : ∀ n p : ℕ, p.Prime → p ∣ lcmUpTo n → p ≤ n := by
  intro n
  induction n with
  | zero => intro p hp h; simp [lcmUpTo] at h; exact absurd h hp.ne_one
  | succ f ih =>
    intro p hp h
    simp only [lcmUpTo] at h
    have h2 : p ∣ (f + 1) * lcmUpTo f := h.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact Nat.le_of_dvd (by omega) h3
    · exact (ih p hp h3).trans (by omega)

theorem LS_eq : LS = lcmUpTo SB := by decide +kernel

theorem isComp_sound (t : Tr) (ht : Tr.ok t = true) (v : ℕ) (h : isComp t v = true) :
    ¬ v.Prime := by
  intro hp
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · apply h2
    rcases (Nat.coprime_or_dvd_of_prime hp LS) with hc | hd
    · exact hc
    · rw [LS_eq] at hd
      exact absurd (lcm_prime SB v hp hd) (by omega)
  · exact tr_sound t ht v h hp

/- insertion sort -/

theorem mem_ins (c : Cand) : ∀ (L : List Cand) (x : Cand), x ∈ ins c L ↔ x = c ∨ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [ins]
  | cons d ds ih =>
    intro x
    simp only [ins]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem mem_srt : ∀ (L : List Cand) (x : Cand), x ∈ srt L ↔ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [srt]
  | cons c cs ih => intro x; simp [srt, mem_ins, ih]

theorem sorted_ins (c : Cand) : ∀ (L : List Cand), L.Pairwise (fun a b => a.v ≤ b.v) →
    (ins c L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => intro _; simp [ins]
  | cons d ds ih =>
    intro h
    rw [List.pairwise_cons] at h
    simp only [ins]
    split_ifs with hcd
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcd
      · exact hcd.trans (h.1 y hy)
    · rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro y hy
      rcases (mem_ins c ds y).mp hy with rfl | hy
      · omega
      · exact h.1 y hy

theorem sorted_srt : ∀ (L : List Cand), (srt L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => simp [srt]
  | cons c cs ih => exact sorted_ins c _ ih

/- candidate construction -/

/-- the value built from `b = lam * d` in the window starting at `N` -/
def mkV (N b : ℕ) : ℕ := (b <<< (Nat.log2 (N / b) + 1)) - 1

def condV (t : Tr) (N v : ℕ) : Bool := v + 1 < 2 * N && v != 31 && v != 61 && !isComp t v

theorem mem_mkC (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand) :
    c ∈ mkC t N lam j acc p ↔ c ∈ acc ∨
      (condV t N (mkV N (lam * p.1)) = true ∧
        c = { v := mkV N (lam * p.1), j := j, l := p.2,
              rl := Nat.log2 (N / (lam * p.1)) == 0 && mkV N (lam * p.1) % RMOD == 1 }) := by
  unfold mkC
  simp only [condV, mkV]
  split_ifs with h
  · simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨_, h1⟩)
      · exact Or.inr h1
      · exact Or.inl h1
  · constructor
    · intro h1; exact Or.inl h1
    · rintro (h1 | ⟨h2, _⟩)
      · exact h1
      · exact absurd h2 h

theorem mkC_mono (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand)
    (h : c ∈ acc) : c ∈ mkC t N lam j acc p := (mem_mkC t N lam j acc p c).mpr (Or.inl h)

/-- the shape of `mkV`: b * 2^i with N < b * 2^i -/
theorem mkV_spec (N b : ℕ) (hb : 0 < b) :
    ∃ i, 1 ≤ i ∧ mkV N b + 1 = b * 2 ^ i ∧ N < b * 2 ^ i ∧
      (i = 1 ↔ Nat.log2 (N / b) = 0) ∧ i = Nat.log2 (N / b) + 1 := by
  refine ⟨Nat.log2 (N / b) + 1, by omega, ?_, ?_, by omega, rfl⟩
  · unfold mkV
    rw [Nat.shiftLeft_eq]
    have : 0 < b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_pos hb (Nat.pow_pos (by norm_num))
    omega
  · have h1 : N / b < 2 ^ (Nat.log2 (N / b) + 1) := Nat.lt_log2_self
    have h2 : N / b + 1 ≤ 2 ^ (Nat.log2 (N / b) + 1) := h1
    have h3 : N < b * (N / b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.lt_div_mul_add (a := N) hb
      linarith [Nat.mul_comm b (N / b)]
    calc N < b * (N / b + 1) := h3
      _ ≤ b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_le_mul_left _ h2

theorem mkV_lo (N b : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    b * 2 ^ Nat.log2 (N / b) ≤ N := by
  have hq : N / b ≠ 0 := by
    have := Nat.div_pos hbN hb; omega
  have h1 := Nat.log2_self_le hq
  calc b * 2 ^ Nat.log2 (N / b) ≤ b * (N / b) := Nat.mul_le_mul_left _ h1
    _ ≤ N := Nat.mul_div_le N b

/-- uniqueness: a value b * 2^a in (N, 2N) is the mkV value -/
theorem mkV_eq (N b a : ℕ) (hb : 0 < b) (hbN : b ≤ N) (h1 : N < b * 2 ^ a) (h2 : b * 2 ^ a < 2 * N) :
    mkV N b + 1 = b * 2 ^ a := by
  obtain ⟨i, hi1, hiv, hhi, _, hi⟩ := mkV_spec N b hb
  have hlo : b * 2 ^ (i - 1) ≤ N := by rw [hi, Nat.add_sub_cancel]; exact mkV_lo N b hb hbN
  rw [hiv]
  rcases lt_trichotomy a i with h | h | h
  · exfalso
    have : b * 2 ^ a ≤ b * 2 ^ (i - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · rw [h]
  · exfalso
    have : b * 2 ^ (i + 1) ≤ b * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ] at this
    nlinarith

/- Part B: the candidate generator. -/

theorem enumS_nil (t : Tr) (N lam j B d : ℕ) (l : List ℕ) (acc : List Cand) :
    enumS t N lam j [] B d l acc = mkC t N lam j acc (d, l) := rfl

theorem enumS_cons (t : Tr) (N lam j o : ℕ) (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand) :
    enumS t N lam j (o :: os) B d l acc =
      if o ≤ B then enumS t N lam j os (B / o) (o * d) (o :: l) (enumS t N lam j os B d l acc)
      else enumS t N lam j os B d l acc := rfl

theorem enumS_mono (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand)
    (c : Cand), c ∈ acc → c ∈ enumS t N lam j os B d l acc := by
  intro os
  induction os with
  | nil => intro B d l acc c h; exact mkC_mono _ _ _ _ _ _ _ h
  | cons o os ih =>
    intro B d l acc c h
    rw [enumS_cons]
    split_ifs
    · exact ih _ _ _ _ c (ih _ _ _ _ c h)
    · exact ih _ _ _ _ c h

theorem enumS_origin (t : Tr) (N lam j : ℕ) (O : ℕ → Prop) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (c : Cand), (∀ o ∈ os, O o) → d = l.prod → (∀ o ∈ l, O o) →
    c ∈ enumS t N lam j os B d l acc →
    c ∈ acc ∨ ∃ l' : List ℕ, (∀ o ∈ l', O o) ∧ c ∈ mkC t N lam j [] (l'.prod, l') := by
  intro os
  induction os with
  | nil =>
    intro B d l acc c _ hd hl h
    rw [enumS_nil, mem_mkC] at h
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨l, hl, ?_⟩
      rw [mem_mkC]; exact Or.inr (hd ▸ h)
  | cons o os ih =>
    intro B d l acc c hos hd hl h
    have hos' : ∀ x ∈ os, O x := fun x hx => hos x (List.mem_cons_of_mem _ hx)
    rw [enumS_cons] at h
    split_ifs at h
    · rcases ih _ _ _ _ c hos' (by simp [hd]) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hos _ List.mem_cons_self
          · exact hl x hx) h with h | h
      · exact ih _ _ _ _ c hos' hd hl h
      · exact Or.inr h
    · exact ih _ _ _ _ c hos' hd hl h

theorem enumS_complete (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (S : Finset ℕ), (∀ o ∈ os, 0 < o) → (∀ o ∈ S, o ∈ os) →
    ∏ o ∈ S, o ≤ B → condV t N (mkV N (lam * (d * ∏ o ∈ S, o))) = true →
    ∃ c ∈ enumS t N lam j os B d l acc, c.v = mkV N (lam * (d * ∏ o ∈ S, o)) := by
  intro os
  induction os with
  | nil =>
    intro B d l acc S _ hS _ hc
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hS x hx)
    subst hS0
    simp only [Finset.prod_empty, Nat.mul_one] at hc ⊢
    refine ⟨_, (mem_mkC t N lam j acc (d, l) _).mpr (Or.inr ⟨hc, rfl⟩), rfl⟩
  | cons o os ih =>
    intro B d l acc S hpos hS hB hc
    have hpos' : ∀ x ∈ os, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ho : 0 < o := hpos o List.mem_cons_self
    rw [enumS_cons]
    by_cases hoS : o ∈ S
    · have hsplit : ∏ x ∈ S, x = o * ∏ x ∈ S.erase o, x := (Finset.mul_prod_erase S (fun x => x) hoS).symm
      have hS' : ∀ x ∈ S.erase o, x ∈ os := by
        intro x hx
        have hxo := Finset.ne_of_mem_erase hx
        rcases List.mem_cons.mp (hS x (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h hxo
        · exact h
      have hP1 : 1 ≤ ∏ x ∈ S.erase o, x := by
        apply Nat.one_le_iff_ne_zero.mpr
        rw [Finset.prod_ne_zero_iff]
        intro x hx; have := hpos' x (hS' x hx); omega
      have hoB : o ≤ B := by rw [hsplit] at hB; nlinarith
      rw [if_pos hoB]
      have hB' : ∏ x ∈ S.erase o, x ≤ B / o := by
        rw [Nat.le_div_iff_mul_le ho]; rw [hsplit] at hB; linarith [Nat.mul_comm o (∏ x ∈ S.erase o, x)]
      have he : lam * (d * ∏ x ∈ S, x) = lam * (o * d * ∏ x ∈ S.erase o, x) := by
        rw [hsplit]; ring
      rw [he] at hc ⊢
      exact ih _ _ _ _ _ hpos' hS' hB' hc
    · have hS' : ∀ x ∈ S, x ∈ os := by
        intro x hx
        rcases List.mem_cons.mp (hS x hx) with h | h
        · exact absurd (h ▸ hx) hoS
        · exact h
      obtain ⟨c, hc1, hc2⟩ := ih B d l acc S hpos' hS' hB hc
      split_ifs
      · exact ⟨c, enumS_mono t N lam j os _ _ _ _ c hc1, hc2⟩
      · exact ⟨c, hc1, hc2⟩

theorem genJ_zero (t : Tr) (N : ℕ) (os : List ℕ) (j lam : ℕ) (acc : List Cand) :
    genJ t N os 0 j lam acc = acc := rfl

theorem genJ_succ (t : Tr) (N : ℕ) (os : List ℕ) (f j lam : ℕ) (acc : List Cand) :
    genJ t N os (f + 1) j lam acc =
      if lam < N then genJ t N os f (j + 1) (3 * lam) (enumS t N lam j os ((N - 1) / lam) 1 [] acc)
      else acc := rfl

theorem genJ_mono (t : Tr) (N : ℕ) (os : List ℕ) : ∀ (f j lam : ℕ) (acc : List Cand) (c : Cand),
    c ∈ acc → c ∈ genJ t N os f j lam acc := by
  intro f
  induction f with
  | zero => intro j lam acc c h; exact h
  | succ f ih =>
    intro j lam acc c h
    rw [genJ_succ]
    split_ifs
    · exact ih _ _ _ c (enumS_mono _ _ _ _ _ _ _ _ _ c h)
    · exact h

theorem genJ_origin (t : Tr) (N : ℕ) (os : List ℕ) (O : ℕ → Prop) (hos : ∀ o ∈ os, O o) :
    ∀ (f j : ℕ) (acc : List Cand) (c : Cand), c ∈ genJ t N os f j (3 ^ j) acc →
    c ∈ acc ∨ ∃ j' l', (∀ o ∈ l', O o) ∧ c ∈ mkC t N (3 ^ j') j' [] (l'.prod, l') := by
  intro f
  induction f with
  | zero => intro j acc c h; exact Or.inl h
  | succ f ih =>
    intro j acc c h
    rw [genJ_succ] at h
    split_ifs at h
    · rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring] at h
      rcases ih _ _ c h with h | h
      · rcases enumS_origin t N (3 ^ j) j O os _ 1 [] acc c hos rfl (by simp) h with h | ⟨l', hl', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, l', hl', h⟩
      · exact Or.inr h
    · exact Or.inl h

theorem genJ_complete (t : Tr) (N : ℕ) (os : List ℕ) (V j' : ℕ)
    (hE : ∀ acc0 : List Cand, ∃ c ∈ enumS t N (3 ^ j') j' os ((N - 1) / 3 ^ j') 1 [] acc0, c.v = V)
    (hj' : 3 ^ j' < N) :
    ∀ (f j : ℕ) (acc : List Cand), j ≤ j' → j' < j + f → ∃ c ∈ genJ t N os f j (3 ^ j) acc, c.v = V := by
  intro f
  induction f with
  | zero => intro j acc h1 h2; omega
  | succ f ih =>
    intro j acc h1 h2
    rw [genJ_succ]
    have hlt : 3 ^ j < N := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h1) hj'
    rw [if_pos hlt, show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    by_cases hj : j = j'
    · subst hj
      obtain ⟨c, hc, hv⟩ := hE acc
      exact ⟨c, genJ_mono _ _ _ _ _ _ _ c hc, hv⟩
    · exact ih (j + 1) _ (by omega) (by omega)

/-- what the window list guarantees about each of its entries -/
def Honest (X : Finset ℕ) (N : ℕ) (c : Cand) : Prop :=
  N ≤ c.v ∧ c.v + 1 < 2 * N ∧ c.v ≠ 31 ∧ c.v ≠ 61 ∧ (∀ o ∈ c.l, o ∈ X) ∧
  ∃ i, 1 ≤ i ∧ c.v + 1 = 2 ^ i * (3 ^ c.j * c.l.prod) ∧ (i = 1 → c.v % RMOD = 1 → c.rl = true)

theorem honest_mono {X Y : Finset ℕ} (h : X ⊆ Y) {N : ℕ} {c : Cand} (hc : Honest X N c) : Honest Y N c :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun o ho => h (hc.2.2.2.2.1 o ho), hc.2.2.2.2.2⟩

theorem honest_of_mkC (t : Tr) (X : Finset ℕ) (N j : ℕ) (l : List ℕ) (c : Cand)
    (hX : ∀ o ∈ l, o ∈ X) (hpos : ∀ o ∈ l, 0 < o) (h : c ∈ mkC t N (3 ^ j) j [] (l.prod, l)) :
    Honest X N c := by
  rw [mem_mkC] at h
  rcases h with h | ⟨hc, rfl⟩
  · simp at h
  have hb : 0 < 3 ^ j * l.prod := Nat.mul_pos (Nat.pow_pos (by norm_num)) (List.prod_pos hpos)
  obtain ⟨i, hi1, hiv, hN, hi1', _⟩ := mkV_spec N (3 ^ j * l.prod) hb
  simp only [condV, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hc
  refine ⟨by simp only; omega, h1, h2, h3, hX, i, hi1, ?_, ?_⟩
  · simp only; rw [hiv]; ring
  · intro hi hm
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hi1'.mp hi, hm⟩

theorem gen_honest (t : Tr) (X : Finset ℕ) (N : ℕ) (s : St) (hX : ∀ o ∈ s.opens, o ∈ X)
    (hpos : ∀ o ∈ s.opens, 0 < o) : ∀ c ∈ gen t N s, Honest X N c := by
  intro c hc
  unfold gen at hc
  rw [mem_srt] at hc
  rcases genJ_origin t N s.opens (fun o => o ∈ X ∧ 0 < o) (fun o ho => ⟨hX o ho, hpos o ho⟩)
      _ 0 [] c (by simpa using hc) with h | ⟨j', l', hl', h⟩
  · simp at h
  · exact honest_of_mkC t X N j' l' c (fun o ho => (hl' o ho).1) (fun o ho => (hl' o ho).2) h

theorem gen_sorted (t : Tr) (N : ℕ) (s : St) : (gen t N s).Pairwise (fun a b => a.v ≤ b.v) :=
  sorted_srt _

/- Part C: the semantic invariant, the window rule and the kill rules. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le B_step B_anti one_add_le_B path_bound
  tail_bound two_pow_of_no_odd_prime prod_le_pow_of_card B_nonneg)

/-- The facts about the set `P` of simple odd primes of `n` (other than 3) that the search uses.
`q` is a prime of `2^a+1` with `q = 2 (mod 3)`. -/
structure Ctx (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  ne2 : ∀ p ∈ P, p ≠ 2
  ne3 : ∀ p ∈ P, p ≠ 3
  child : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P
  uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  sqf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  m31 : 31 ∈ P
  m61 : 61 ∈ P
  no61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  ledger : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  qP : q ∈ P
  q3 : q % 3 = 2
  qm : q % RMOD = 1
  wlow : WMN * ∏ p ∈ P, p ≤ WMD * ∏ p ∈ P, (p + 1)
  whigh : 122 * ∏ p ∈ P, (p + 1) < 243 * ∏ p ∈ P, p

/-- The invariant of a search state `s` at position `pos` of the window `[N, 2N-1)`,
`X` being the set of primes of `P` decided to be in. -/
structure InvX (P : Finset ℕ) (q N pos : ℕ) (s : St) (X : Finset ℕ) : Prop where
  sub : X ⊆ P
  h31 : 31 ∈ X
  h61 : 61 ∈ X
  below : ∀ p ∈ P, p < pos → p ∈ X
  small : ∀ x ∈ X, x < pos ∨ x = 31 ∨ x = 61
  wn : s.wn = ∏ x ∈ X, (x + 1)
  wd : s.wd = ∏ x ∈ X, x
  opn : ∀ c ∈ X, ∀ p ∈ P, p ∉ X → c ∣ p + 1 → c ∈ s.opens
  opX : ∀ o ∈ s.opens, o ∈ X
  used : s.used ≤ 5
  led : ¬ 3 ^ (5 - s.used + 1) ∣ ∏ p ∈ P \ X, (p + 1)
  res : s.resv = true → q ∉ X
  hN : 5 ≤ N
  hpos : N ≤ pos
  hposN : pos + 1 ≤ 2 * N

/-- every prime of `P` not in `X` in `[pos, 2N-1)` is listed -/
def Cover (P X : Finset ℕ) (N pos : ℕ) (L : List Cand) : Prop :=
  ∀ p ∈ P, p ∉ X → pos ≤ p → p + 1 < 2 * N → ∃ c ∈ L, c.v = p

/-- a cut is good when no state of the invariant exists there -/
def Good (c : Cut) : Prop :=
  ∀ P q, Ctx P q → ∀ X, InvX P q c.N c.N (stOf c.xs) X → False

section facts
variable {P : Finset ℕ} {q : ℕ}

theorem Ctx.ge5 (hc : Ctx P q) {p : ℕ} (hp : p ∈ P) : 5 ≤ p := by
  have h1 := (hc.prime p hp).two_le
  have h2 := hc.ne2 p hp
  have h3 := hc.ne3 p hp
  by_contra h
  have h4 : p = 4 := by omega
  subst h4
  exact absurd (hc.prime 4 hp) (by norm_num)

theorem Ctx.odd (hc : Ctx P q) {p : ℕ} (hp : p ∈ P) : p % 2 = 1 :=
  Nat.odd_iff.mp ((hc.prime p hp).odd_of_ne_two (hc.ne2 p hp))

theorem InvX.prime (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {x : ℕ} (hx : x ∈ X) : x.Prime ∧ x ≠ 2 ∧ x ≠ 3 :=
  ⟨hc.prime x (hi.sub hx), hc.ne2 x (hi.sub hx), hc.ne3 x (hi.sub hx)⟩

theorem InvX.notMem (hi : InvX P q N pos s X) {v : ℕ} (hv : pos ≤ v) (h31 : v ≠ 31) (h61 : v ≠ 61) :
    v ∉ X := by
  intro hx
  rcases hi.small v hx with h | h | h <;> omega

theorem dvd_prod_sdiff {X : Finset ℕ} {p : ℕ} (hp : p ∈ P) (hpX : p ∉ X) :
    p + 1 ∣ ∏ x ∈ P \ X, (x + 1) :=
  Finset.dvd_prod_of_mem (fun x => x + 1) (Finset.mem_sdiff.mpr ⟨hp, hpX⟩)

/-- a power of 3 dividing some `p + 1` with `p ∉ X` is within the ledger -/
theorem InvX.pow3_le (hi : InvX P q N pos s X) {p j : ℕ} (hp : p ∈ P) (hpX : p ∉ X)
    (hj : 3 ^ j ∣ p + 1) : j ≤ 5 - s.used := by
  by_contra h
  apply hi.led
  exact (Nat.pow_dvd_pow 3 (by omega)).trans (hj.trans (dvd_prod_sdiff hp hpX))

theorem three_dvd_q1 (hc : Ctx P q) : 3 ∣ q + 1 := by
  have := hc.q3; omega

/-- the root `q`, if it is a listed candidate, has the root-like shape -/
theorem q_shape (hc : Ctx P q) {X : Finset ℕ} {N : ℕ} {c : Cand} (hX : ∀ x ∈ X, x ∈ P)
    (hh : Honest X N c) (hq : c.v = q) : c.rl = true ∧ 1 ≤ c.j := by
  obtain ⟨_, _, _, _, hl, i, hi1, heq, hrl⟩ := hh
  have h3l : ¬ 3 ∣ c.l.prod := by
    intro h
    obtain ⟨o, ho, h3o⟩ := (Prime.dvd_prod_iff Nat.prime_three.prime).mp h
    have hoP := hX o (hl o ho)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hc.prime o hoP)).mp h3o
    exact hc.ne3 o hoP this.symm
  have hj : 1 ≤ c.j := by
    by_contra hj
    have hj0 : c.j = 0 := by omega
    rw [hj0, pow_zero, one_mul] at heq
    have h3 := three_dvd_q1 hc
    rw [← hq, heq] at h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · exact h3l h
  refine ⟨?_, hj⟩
  have hqm : q % RMOD = 1 := hc.qm
  have hi : i = 1 := by
    by_contra hne
    have h4 : 2 ^ 2 ∣ c.v + 1 := by
      rw [heq]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    have h4' : (c.v + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h4)
    unfold RMOD at hqm
    omega
  exact hrl hi (hq ▸ hqm)

end facts

/- Part D: the window rule.  At the start of a window, every prime of P \ X in [N, 2N-1) is
in the generated list. -/

section window
variable {P : Finset ℕ} {q : ℕ}

theorem gen_cover (t : Tr) (ht : Tr.ok t = true) (hc : Ctx P q) {N : ℕ} {s : St} {X : Finset ℕ}
    (hi : InvX P q N N s X) : Cover P X N N (gen t N s) := by
  intro p hp hpX hNp hp2N
  have hpp := hc.prime p hp
  have hp2 := hc.ne2 p hp
  have hm0 : p + 1 ≠ 0 := by omega
  obtain ⟨a2, m1, hm1odd, hm⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hm10 : m1 ≠ 0 := by rintro rfl; simp at hm1odd
  obtain ⟨a3, m2, h3m2, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 3 (by norm_num)
  have hm20 : m2 ≠ 0 := by rintro rfl; exact hm10 (by simpa using hm1)
  have hm2odd : ¬ 2 ∣ m2 := by
    intro h
    have : 2 ∣ m1 := hm1 ▸ Dvd.dvd.mul_left h _
    exact (Nat.not_even_iff_odd.mpr hm1odd) (even_iff_two_dvd.mpr this)
  have hm2dvd : m2 ∣ p + 1 := by
    rw [hm, hm1]; exact ⟨2 ^ a2 * 3 ^ a3, by ring⟩
  -- every prime of m2 is open
  have hprim : ∀ c ∈ m2.primeFactors, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∈ s.opens := by
    intro c hcm
    have hcp := Nat.prime_of_mem_primeFactors hcm
    have hcd := Nat.dvd_of_mem_primeFactors hcm
    have hc2 : c ≠ 2 := by rintro rfl; exact hm2odd hcd
    have hc3 : c ≠ 3 := by rintro rfl; exact h3m2 hcd
    have hcd' : c ∣ p + 1 := hcd.trans hm2dvd
    have hcP := hc.child p hp c hcp hc2 hc3 hcd'
    have h2c := two_mul_le hcp hc2 hpp hp2 hcd'
    have hcX : c ∈ X := hi.below c hcP (by omega)
    exact ⟨hcp, hc2, hc3, hi.opn c hcX p hp hpX hcd'⟩
  have hsq : Squarefree m2 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxd : x ∣ m2 := (Dvd.intro _ rfl).trans hxx
    by_cases hx2 : x = 2
    · subst hx2; exact hm2odd hxd
    by_cases hx3 : x = 3
    · subst hx3; exact h3m2 hxd
    exact hc.sqf x hx hx2 hx3 p hp (hxx.trans hm2dvd)
  have hprod : ∏ c ∈ m2.primeFactors, c = m2 := Nat.prod_primeFactors_of_squarefree hsq
  -- the 2-part is at least 2
  have ha2 : 1 ≤ a2 := by
    rcases Nat.eq_zero_or_pos a2 with h | h
    · subst h
      have hodd := hc.odd hp
      rw [pow_zero, one_mul] at hm
      have : (p + 1) % 2 = 1 := by rw [hm]; exact Nat.odd_iff.mp hm1odd
      omega
    · exact h
  set b := 3 ^ a3 * m2 with hb
  have hbpos : 0 < b := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pos_of_ne_zero hm20)
  have hmb : p + 1 = b * 2 ^ a2 := by rw [hm, hm1, hb]; ring
  have hbN : 2 * b ≤ p + 1 := by
    rw [hmb]
    calc 2 * b = b * 2 ^ 1 := by ring
      _ ≤ b * 2 ^ a2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha2)
  have hbN' : b ≤ N - 1 := by omega
  -- the ledger bound for j = a3
  have hj : a3 ≤ 5 - s.used := hi.pow3_le hp hpX (by rw [hm, hm1]; exact ⟨2 ^ a2 * m2, by ring⟩)
  have h3N : 3 ^ a3 < N := by
    have : 3 ^ a3 ≤ b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm20)
    omega
  -- the value built from b is p
  have hv : mkV N (3 ^ a3 * (1 * ∏ c ∈ m2.primeFactors, c)) = p := by
    rw [hprod, Nat.one_mul, ← hb]
    have := mkV_eq N b a2 hbpos (by omega) (by omega) (by omega)
    omega
  have hcond : condV t N p = true := by
    have h31 : p ≠ 31 := fun h => hpX (h ▸ hi.h31)
    have h61 : p ≠ 61 := fun h => hpX (h ▸ hi.h61)
    have hcomp : isComp t p = false := by
      by_contra h
      exact isComp_sound t ht p (by simpa using h) hpp
    simp [condV, hp2N, h31, h61, hcomp]
  have hE : ∀ acc0 : List Cand, ∃ c ∈ enumS t N (3 ^ a3) a3 s.opens ((N - 1) / 3 ^ a3) 1 [] acc0,
      c.v = p := by
    intro acc0
    have hopos : ∀ o ∈ s.opens, 0 < o := fun o ho => (hi.prime hc (hi.opX o ho)).1.pos
    have hS : ∀ o ∈ m2.primeFactors, o ∈ s.opens := fun o ho => (hprim o ho).2.2.2
    have hB : ∏ o ∈ m2.primeFactors, o ≤ (N - 1) / 3 ^ a3 := by
      rw [hprod, Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
      rw [Nat.mul_comm]; exact hbN'
    obtain ⟨c, hc1, hc2⟩ := enumS_complete t N (3 ^ a3) a3 s.opens _ 1 [] acc0 m2.primeFactors
      hopos hS hB (by rw [hv]; exact hcond)
    exact ⟨c, hc1, hc2.trans hv⟩
  obtain ⟨c, hc1, hc2⟩ := genJ_complete t N s.opens p a3 hE h3N (5 - s.used + 1) 0 [] (by omega)
    (by omega)
  refine ⟨c, ?_, hc2⟩
  unfold gen
  rw [mem_srt]
  simpa using hc1

end window

/- Part E: the tail bound and the kill rules. -/

section kills
variable {P : Finset ℕ} {q : ℕ}

theorem beta_ge_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]; linarith

/-- the tail bound of the PR rule: W(P \ X) ≤ β(pos)^(number of opens + k) · (pos+1)/(pos-3) -/
theorem tail_le (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X) :
    ∏ t ∈ P \ X, (1 + 1 / (t : ℚ)) ≤
      (((pos : ℚ) + 1) / ((pos : ℚ) - 1)) ^ (s.opens.length + (5 - s.used)) *
        (((pos : ℚ) + 1) / ((pos : ℚ) - 3)) := by
  classical
  have hpos5 : 5 ≤ pos := le_trans hi.hN hi.hpos
  set T := P \ X with hTdef
  have hT : ∀ t ∈ T, t ∈ P ∧ t ∉ X ∧ pos ≤ t := by
    intro t ht
    obtain ⟨htP, htX⟩ := Finset.mem_sdiff.mp ht
    refine ⟨htP, htX, ?_⟩
    by_contra h
    exact htX (hi.below t htP (by omega))
  have h0T : (0 : ℕ) ∉ T := fun h => Nat.not_prime_zero (hc.prime 0 (hT 0 h).1)
  let β : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  let g : ℕ → ℕ := fun p => if h : ∃ c ∈ T, c ∣ p + 1 then h.choose else 0
  have hg : ∀ p, (∃ c ∈ T, c ∣ p + 1) → g p ∈ T ∧ g p ∣ p + 1 := by
    intro p h; simp only [g, dif_pos h]; exact h.choose_spec
  have hgT : ∀ p, g p ∈ T → g p ∣ p + 1 := by
    intro p h
    by_cases hex : ∃ c ∈ T, c ∣ p + 1
    · exact (hg p hex).2
    · simp only [g, dif_neg hex] at h; exact absurd h h0T
  have hM : ∀ m ∈ T.filter (fun m => g m ∉ T), m ∈ T ∧ ¬ ∃ c ∈ T, c ∣ m + 1 := by
    intro m hm
    obtain ⟨hmT, hgm⟩ := Finset.mem_filter.mp hm
    exact ⟨hmT, fun hex => hgm (hg m hex).1⟩
  have key := path_bound g β T.card T rfl
    (fun p hp => (hc.prime p (hT p hp).1).pos)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      have := two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
        (hgT p hgp)
      have := (hc.prime _ hcP).two_le
      omega)
    (by
      intro p hp p' hp' hgp he
      have hcP := (hT _ hgp).1
      have h1 := hgT p hgp
      have h2 : g p ∣ p' + 1 := he ▸ hgT p' (he ▸ hgp)
      exact hc.uniq _ (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.ne3 _ hcP) p (hT p hp).1 p' (hT p' hp').1 h1 h2)
    (fun p hp => one_add_le_B (hc.prime p (hT p hp).1).two_le)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      exact B_step (hc.prime _ hcP).two_le
        (two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
          (hgT p hgp)))
  refine key.trans ?_
  set M := T.filter (fun m => g m ∉ T) with hMdef
  have hβ0 : ∀ m ∈ M, 0 ≤ β m := fun m hm =>
    B_nonneg (le_trans (by norm_num) (hc.prime m (hT m (hM m hm).1).1).two_le)
  have hβpos : ∀ m ∈ M, β m ≤ β pos := fun m hm => B_anti (by omega) (hT m (hM m hm).1).2.2
  have hβ1 : (1 : ℚ) ≤ β pos := beta_ge_one (by omega)
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun m => ∃ c ∈ X, c ∣ m + 1)]
  set M1 := M.filter (fun m => ∃ c ∈ X, c ∣ m + 1)
  set Mr := M.filter (fun m => ¬ ∃ c ∈ X, c ∣ m + 1)
  rw [← Finset.prod_filter_mul_prod_filter_not Mr (fun m => 3 ∣ m + 1)]
  set M2 := Mr.filter (fun m => 3 ∣ m + 1)
  set M3 := Mr.filter (fun m => ¬ 3 ∣ m + 1)
  have hM1M : ∀ m ∈ M1, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hMrM : ∀ m ∈ Mr, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hM2M : ∀ m ∈ M2, m ∈ M := fun m hm => hMrM m (Finset.mem_filter.mp hm).1
  have hM3M : ∀ m ∈ M3, m ∈ M := fun m hm => hMrM m (Finset.mem_filter.mp hm).1
  -- (1) non-leaves: injection into the open primes
  have b1 : ∏ m ∈ M1, β m ≤ β pos ^ s.opens.length := by
    apply prod_le_pow_of_card hβ1 (fun m hm => ⟨hβ0 m (hM1M m hm), hβpos m (hM1M m hm)⟩)
    have hex : ∀ m ∈ M1, ∃ c ∈ X, c ∣ m + 1 := fun m hm => (Finset.mem_filter.mp hm).2
    let φ : ℕ → ℕ := fun m => if h : ∃ c ∈ X, c ∣ m + 1 then h.choose else 0
    have hφ : ∀ m ∈ M1, φ m ∈ X ∧ φ m ∣ m + 1 := by
      intro m hm; simp only [φ, dif_pos (hex m hm)]; exact (hex m hm).choose_spec
    calc M1.card ≤ s.opens.toFinset.card := by
          apply Finset.card_le_card_of_injOn φ
          · intro m hm
            have hmT := hT m (hM m (hM1M m hm)).1
            exact List.mem_toFinset.mpr (hi.opn _ (hφ m hm).1 m hmT.1 hmT.2.1 (hφ m hm).2)
          · intro m hm m' hm' he
            have hcX := (hφ m hm).1
            obtain ⟨hcp, hc2, hc3⟩ := hi.prime hc hcX
            exact hc.uniq _ hcp hc2 hc3 m (hT m (hM m (hM1M m hm)).1).1 m'
              (hT m' (hM m' (hM1M m' hm')).1).1 (hφ m hm).2 (he ▸ (hφ m' hm').2)
      _ ≤ s.opens.length := List.toFinset_card_le _
  -- (2) ledger leaves: each uses one unit of 3
  have b2 : ∏ m ∈ M2, β m ≤ β pos ^ (5 - s.used) := by
    apply prod_le_pow_of_card hβ1 (fun m hm => ⟨hβ0 m (hM2M m hm), hβpos m (hM2M m hm)⟩)
    by_contra hcard
    apply hi.led
    have h1 : 3 ^ M2.card ∣ ∏ m ∈ M2, (m + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun m hm => (Finset.mem_filter.mp hm).2)
    have h2 : ∏ m ∈ M2, (m + 1) ∣ ∏ p ∈ P \ X, (p + 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (fun m hm => (hM (m) (hM2M m hm)).1)
    exact (Nat.pow_dvd_pow 3 (by omega)).trans (h1.trans h2)
  -- (3) Mersenne leaves
  have b3 : ∏ m ∈ M3, β m ≤ ((pos : ℚ) + 1) / ((pos : ℚ) - 3) := by
    have hform : ∀ m ∈ M3, ∃ k, m + 1 = 2 ^ k := by
      intro m hm
      obtain ⟨hmr, h3⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmM, hnX⟩ := Finset.mem_filter.mp hmr
      apply two_pow_of_no_odd_prime
      intro c hcp hc2 hcd
      by_cases hc3 : c = 3
      · exact h3 (hc3 ▸ hcd)
      have hmT := hT m (hM m hmM).1
      have hcP := hc.child m hmT.1 c hcp hc2 hc3 hcd
      by_cases hcX : c ∈ X
      · exact hnX ⟨c, hcX, hcd⟩
      · exact (hM m hmM).2 ⟨c, Finset.mem_sdiff.mpr ⟨hcP, hcX⟩, hcd⟩
    apply tail_bound M3.card M3 pos rfl (by omega) (fun m hm => (hT m (hM m (hM3M m hm)).1).2.2)
    intro a ha b hb hab
    obtain ⟨k1, hk1⟩ := hform a ha
    obtain ⟨k2, hk2⟩ := hform b hb
    have hk : k1 < k2 := by
      by_contra h
      have : 2 ^ k2 ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_succ] at this
    omega
  have n1 : 0 ≤ ∏ m ∈ M1, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM1M m hm))
  have n2 : 0 ≤ ∏ m ∈ M2, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM2M m hm))
  have n3 : 0 ≤ ∏ m ∈ M3, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM3M m hm))
  have nb : 0 ≤ β pos := le_trans (by norm_num) hβ1
  calc (∏ m ∈ M1, β m) * ((∏ m ∈ M2, β m) * ∏ m ∈ M3, β m)
      ≤ β pos ^ s.opens.length * (β pos ^ (5 - s.used) * (((pos : ℚ) + 1) / ((pos : ℚ) - 3))) :=
        mul_le_mul b1 (mul_le_mul b2 b3 n3 (pow_nonneg nb _)) (mul_nonneg n2 n3) (pow_nonneg nb _)
    _ = _ := by rw [pow_add]; ring

theorem prod_split {X : Finset ℕ} (hX : X ⊆ P) (f : ℕ → ℕ) :
    ∏ p ∈ P, f p = (∏ x ∈ X, f x) * ∏ p ∈ P \ X, f p := by
  rw [← Finset.prod_sdiff hX, Nat.mul_comm]

theorem lowKill_false (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : lowKill s pos = true) : False := by
  have hpos5 : 5 ≤ pos := le_trans hi.hN hi.hpos
  set e := s.opens.length + (5 - s.used) with he
  have hlk : s.wn * (pos + 1) ^ (e + 1) * WMD < WMN * s.wd * ((pos - 1) ^ e * (pos - 3)) := by
    simpa [lowKill, he] using h
  have htail := tail_le hc hi
  rw [← he] at htail
  set A := ∏ x ∈ X, (x + 1)
  set B := ∏ x ∈ X, x
  set A' := ∏ p ∈ P \ X, (p + 1)
  set B' := ∏ p ∈ P \ X, p
  have hB'pos : 0 < B' := Finset.prod_pos (fun p hp => (hc.prime p (Finset.mem_sdiff.mp hp).1).pos)
  have hBpos : 0 < B := Finset.prod_pos (fun p hp => (hc.prime p (hi.sub hp)).pos)
  have hwl := hc.wlow
  rw [prod_split hi.sub, prod_split hi.sub (fun p => p + 1)] at hwl
  rw [hi.wn, hi.wd] at hlk
  have hWT : ∏ t ∈ P \ X, (1 + 1 / (t : ℚ)) = (A' : ℚ) / B' := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have : (t : ℚ) ≠ 0 := by
      have := (hc.prime t (Finset.mem_sdiff.mp ht).1).pos; positivity
    push_cast; field_simp
  rw [hWT] at htail
  have hp1 : ((pos - 1 : ℕ) : ℚ) = (pos : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp3 : ((pos - 3 : ℕ) : ℚ) = (pos : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hposq : (5 : ℚ) ≤ pos := by exact_mod_cast hpos5
  set U : ℚ := ((pos : ℚ) + 1) ^ (e + 1)
  set V : ℚ := ((pos : ℚ) - 1) ^ e * ((pos : ℚ) - 3)
  have hV : 0 < V := by
    have h1 : (0 : ℚ) < (pos : ℚ) - 1 := by linarith
    have h3 : (0 : ℚ) < (pos : ℚ) - 3 := by linarith
    exact mul_pos (pow_pos h1 _) h3
  have hUV : (((pos : ℚ) + 1) / ((pos : ℚ) - 1)) ^ e * (((pos : ℚ) + 1) / ((pos : ℚ) - 3)) = U / V := by
    simp only [U, V]; rw [div_pow, div_mul_div_comm, pow_succ]
  rw [hUV, div_le_div_iff₀ (by exact_mod_cast hB'pos) hV] at htail
  have h1 : (WMN : ℚ) * B * B' ≤ WMD * A * A' := by
    have h1n : WMN * B * B' ≤ WMD * A * A' := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact hwl
    exact_mod_cast h1n
  have h3 : (A : ℚ) * U * WMD < WMN * B * V := by
    have := hlk
    simp only [U, V]; rw [← hp1, ← hp3]; exact_mod_cast hlk
  have e1 := mul_le_mul_of_nonneg_right h1 hV.le
  have e2 := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℚ) ≤ WMD * A)
  have e3 := mul_lt_mul_of_pos_right h3 (by exact_mod_cast hB'pos : (0 : ℚ) < B')
  nlinarith [e1, e2, e3]

theorem upKill_false (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : upKill s = true) : False := by
  have hup : 243 * s.wd ≤ 122 * s.wn := by simpa [upKill] using h
  rw [hi.wn, hi.wd] at hup
  have hwh := hc.whigh
  rw [prod_split hi.sub (fun p => p + 1), prod_split hi.sub (fun p => p)] at hwh
  have hle : ∏ p ∈ P \ X, p ≤ ∏ p ∈ P \ X, (p + 1) := Finset.prod_le_prod' (fun p _ => by omega)
  nlinarith [Nat.mul_le_mul_right (∏ p ∈ P \ X, p) hup,
    Nat.mul_le_mul_left (122 * ∏ x ∈ X, (x + 1)) hle]

theorem resKill_false (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : resKill s = true) : False := by
  have hr : s.resv = true ∧ 5 ≤ s.used := by simpa [resKill] using h
  have hu := hi.used
  apply hi.led
  have : 5 - s.used + 1 = 1 := by omega
  rw [this, pow_one]
  exact (three_dvd_q1 hc).trans (dvd_prod_sdiff hc.qP (hi.res hr.1))

end kills

/- Part F: one step of the search preserves the invariant; soundness of the search. -/

section search
variable {P : Finset ℕ} {q : ℕ}

theorem honest_dvd {X : Finset ℕ} {N : ℕ} {c : Cand} (hh : Honest X N c) :
    3 ^ c.j ∣ c.v + 1 ∧ ∀ o ∈ c.l, o ∣ c.v + 1 := by
  obtain ⟨_, _, _, _, _, i, _, heq, _⟩ := hh
  refine ⟨?_, fun o ho => ?_⟩
  · rw [heq]; exact ⟨2 ^ i * c.l.prod, by ring⟩
  · rw [heq]
    exact (List.dvd_prod ho).trans ⟨2 ^ i * 3 ^ c.j, by ring⟩

theorem valid_of_mem (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} (hh : Honest X N c) (hvP : c.v ∈ P) (hvX : c.v ∉ X) : valid s c = true := by
  obtain ⟨h3, hl⟩ := honest_dvd hh
  have hj := hi.pow3_le hvP hvX h3
  unfold valid allowed
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨fun o ho => hi.opn o (hh.2.2.2.2.1 o ho) c.v hvP hvX (hl o ho), hj, ?_⟩
  by_cases hr : s.resv = true
  · by_cases hk : c.j = 5 - s.used
    · right
      by_cases hq : c.v = q
      · exact q_shape hc (fun x hx => hi.sub hx) hh hq
      · exfalso
        apply hi.led
        have hqX := hi.res hr
        have hsub : ({c.v, q} : Finset ℕ) ⊆ P \ X := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_sdiff.mpr ⟨hvP, hvX⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_sdiff.mpr ⟨hc.qP, hqX⟩
        have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
        rw [Finset.prod_pair hq] at hpair
        rw [← hk, pow_succ]
        exact (mul_dvd_mul h3 (three_dvd_q1 hc)).trans hpair
    · left; simp [hr, hk]
  · left; simp [hr]

theorem ins_inv (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} {L' : List Cand} (hh : Honest X N c) (hvP : c.v ∈ P) (hposv : pos ≤ c.v)
    (hval : valid s c = true) (hcov : Cover P X N pos (c :: L'))
    (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX P q N (c.v + 1) (insC s c) (insert c.v X) ∧ Cover P (insert c.v X) N (c.v + 1) L' := by
  obtain ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩ := hh
  have hvX : c.v ∉ X := hi.notMem hposv hv31 hv61
  obtain ⟨h3, hl⟩ := honest_dvd ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩
  have hval' := hval
  unfold valid allowed at hval'
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hval'
  have hjk : c.j ≤ 5 - s.used := hval'.2.1
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.hN, by omega, by omega⟩, ?_⟩
  · exact Finset.insert_subset hvP hi.sub
  · exact Finset.mem_insert_of_mem hi.h31
  · exact Finset.mem_insert_of_mem hi.h61
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact Finset.mem_insert_of_mem hpX
    by_cases hpp : p < pos
    · exact Finset.mem_insert_of_mem (hi.below p hp hpp)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [← hc'v]; exact Finset.mem_insert_self _ _
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      rw [this]; exact Finset.mem_insert_self _ _
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · left; omega
    · rcases hi.small x hx with h | h | h
      · left; omega
      · right; left; exact h
      · right; right; exact h
  · simp only [insC]; rw [Finset.prod_insert hvX, hi.wn]; ring
  · simp only [insC]; rw [Finset.prod_insert hvX, hi.wd]; ring
  · intro o ho p hp hpX ho1
    simp only [insC]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton]
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    have hpv : p ≠ c.v := fun h => hpX (h ▸ Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp ho with rfl | hoX
    · right; rfl
    · left
      refine ⟨hi.opn o hoX p hp hpX' ho1, ?_⟩
      have hol : o ∉ c.l := by
        intro hol
        obtain ⟨hop, ho2, ho3⟩ := hi.prime hc hoX
        exact hpv (hc.uniq o hop ho2 ho3 p hp c.v hvP ho1 (hl o hol))
      simpa using hol
  · intro o ho
    simp only [insC, List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | ho
    · exact Finset.mem_insert_of_mem (hi.opX o ho)
    · rw [ho]; exact Finset.mem_insert_self _ _
  · simp only [insC]; have := hi.used; omega
  · simp only [insC]
    intro hdiv
    apply hi.led
    have hsd : P \ insert c.v X = (P \ X).erase c.v := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hsd] at hdiv
    have hmem : c.v ∈ P \ X := Finset.mem_sdiff.mpr ⟨hvP, hvX⟩
    rw [← Finset.mul_prod_erase _ (fun x => x + 1) hmem]
    have : 5 - s.used + 1 = c.j + (5 - (s.used + c.j) + 1) := by omega
    rw [this, pow_add]
    exact mul_dvd_mul h3 hdiv
  · simp only [insC, Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨hr, hn⟩ hqX
    rcases Finset.mem_insert.mp hqX with hq | hq
    · have := q_shape hc (fun x hx => hi.sub hx) ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩ hq.symm
      simp [this.1, this.2] at hn
    · exact hi.res hr hq
  · intro p hp hpX hvp hp2N
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX' (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem skip_inv {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} {L' : List Cand} (hh : Honest X N c) (hposv : pos ≤ c.v) (hvP : c.v ∉ P)
    (hcov : Cover P X N pos (c :: L')) (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX P q N (c.v + 1) s X ∧ Cover P X N (c.v + 1) L' := by
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨hi.sub, hi.h31, hi.h61, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led, hi.res,
    hi.hN, by have := hi.hpos; omega, by have := hh.2.1; omega⟩, ?_⟩
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hp hpp
    exfalso
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by have := hh.2.1; omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hvP (hc'v ▸ hp)
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      exact hvP (this ▸ hp)
  · intro x hx
    rcases hi.small x hx with h | h | h
    · left; omega
    · right; left; exact h
    · right; right; exact h
  · intro p hp hpX hvp hp2N
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem trans_inv {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (hcov : Cover P X N pos []) : InvX P q (2 * N - 1) (2 * N - 1) s X := by
  have h5 := hi.hN
  have hp := hi.hpos
  have hpN := hi.hposN
  refine ⟨hi.sub, hi.h31, hi.h61, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led, hi.res,
    by omega, le_refl _, by omega⟩
  · intro p hpP hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hpP hpp
    obtain ⟨c', hc', _⟩ := hcov p hpP hpX (by omega) (by omega)
    simp at hc'
  · intro x hx
    rcases hi.small x hx with h | h | h
    · left; omega
    · right; left; exact h
    · right; right; exact h

theorem dfs_succ (t : Tr) (f N pos : ℕ) (s : St) (L : List Cand) (cs : List Cut) :
    dfs t (f + 1) N pos s L cs = step t (dfs t f) N pos s L cs := rfl

section stepEq
variable (t : Tr) (ih : ℕ → ℕ → St → List Cand → List Cut → Option (List Cut)) (N pos : ℕ) (s : St)

theorem step_low (L : List Cand) (cs : List Cut) (h : lowKill s pos = true) :
    step t ih N pos s L cs = some cs := by simp [step, h]

theorem step_nil_nil (h : ¬ lowKill s pos = true) :
    step t ih N pos s [] [] = ih (2 * N - 1) (2 * N - 1) s (gen t (2 * N - 1) s) [] := by
  simp [step, h]

theorem step_nil_cons (c : Cut) (cs' : List Cut) (h : ¬ lowKill s pos = true) (r : List Cut)
    (hr : step t ih N pos s [] (c :: cs') = some r) :
    (2 * N - 1 = c.N ∧ s = stOf c.xs ∧ r = cs') ∨
      ih (2 * N - 1) (2 * N - 1) s (gen t (2 * N - 1) s) (c :: cs') = some r := by
  unfold step at hr
  rw [if_neg h] at hr
  dsimp only at hr
  by_cases h1 : (2 * N - 1 == c.N && s.xs == c.xs) = true
  · rw [if_pos h1] at hr
    by_cases h2 : (s == stOf c.xs) = true
    · rw [if_pos h2] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      simp only [Option.some.injEq] at hr
      exact Or.inl ⟨h1.1, h2, hr.symm⟩
    · rw [if_neg h2] at hr; simp at hr
  · rw [if_neg h1] at hr; exact Or.inr hr

theorem step_cons_lt (c : Cand) (L' : List Cand) (cs : List Cut) (h : ¬ lowKill s pos = true)
    (hlt : c.v < pos) : step t ih N pos s (c :: L') cs = ih N pos s L' cs := by
  simp [step, h, hlt]

theorem step_cons (c : Cand) (L' : List Cand) (cs : List Cut) (h : ¬ lowKill s pos = true)
    (hlt : ¬ c.v < pos) (r : List Cut) (hr : step t ih N pos s (c :: L') cs = some r) :
    ∃ cs1, inc ih N s c L' cs = some cs1 ∧ ih N (c.v + 1) s L' cs1 = some r := by
  simp only [step, h, hlt, if_false] at hr
  cases h1 : inc ih N s c L' cs with
  | none => rw [h1] at hr; simp at hr
  | some cs1 => rw [h1] at hr; exact ⟨cs1, rfl, hr⟩

theorem inc_cases (c : Cand) (L' : List Cand) (cs cs1 : List Cut) (h : inc ih N s c L' cs = some cs1) :
    (valid s c = true ∧ (upKill (insC s c) = true ∨ resKill (insC s c) = true) ∧ cs1 = cs) ∨
    (valid s c = true ∧ ih N (c.v + 1) (insC s c) L' cs = some cs1) ∨
    (valid s c = false ∧ cs1 = cs) := by
  unfold inc at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    rw [Bool.or_eq_true] at h2
    exact Or.inl ⟨h1, h2, h.symm⟩
  · exact Or.inr (Or.inl ⟨h1, h⟩)
  · simp only [Option.some.injEq] at h
    exact Or.inr (Or.inr ⟨by simpa using h1, h.symm⟩)

end stepEq

theorem dfs_sub (t : Tr) : ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (cs r : List Cut),
    dfs t fuel N pos s L cs = some r → ∀ c ∈ r, c ∈ cs := by
  intro fuel
  induction fuel with
  | zero => intro N pos s L cs r h; exact absurd h (by simp [dfs])
  | succ f ih =>
    intro N pos s L cs r h
    rw [dfs_succ] at h
    by_cases hlow : lowKill s pos = true
    · rw [step_low t _ N pos s L cs hlow] at h
      simp only [Option.some.injEq] at h
      intro c hc; exact h ▸ hc
    cases L with
    | nil =>
      cases cs with
      | nil => rw [step_nil_nil t _ N pos s hlow] at h; exact ih _ _ _ _ _ _ h
      | cons c0 cs' =>
        rcases step_nil_cons t _ N pos s c0 cs' hlow r h with ⟨_, _, hr⟩ | h
        · intro c hc; exact List.mem_cons_of_mem _ (hr ▸ hc)
        · exact ih _ _ _ _ _ _ h
    | cons c0 L' =>
      by_cases hlt : c0.v < pos
      · rw [step_cons_lt t _ N pos s c0 L' cs hlow hlt] at h; exact ih _ _ _ _ _ _ h
      obtain ⟨cs1, h1, h2⟩ := step_cons t _ N pos s c0 L' cs hlow hlt r h
      intro c hc
      have hc1 := ih _ _ _ _ _ _ h2 c hc
      rcases inc_cases (dfs t f) N s c0 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
      · exact hc1
      · exact ih _ _ _ _ _ _ h3 c hc1
      · exact hc1

theorem dfs_sound (t : Tr) (ht : Tr.ok t = true) (hc : Ctx P q) :
    ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (cs r : List Cut) (X : Finset ℕ),
    dfs t fuel N pos s L cs = some r → (∀ c ∈ cs, Good c) → InvX P q N pos s X →
    Cover P X N pos L → L.Pairwise (fun a b => a.v ≤ b.v) → (∀ c ∈ L, Honest X N c) → False := by
  intro fuel
  induction fuel with
  | zero => intro N pos s L cs r X h; exact absurd h (by simp [dfs])
  | succ f ih =>
    intro N pos s L cs r X h hcs hi hcov hsort hhon
    rw [dfs_succ] at h
    by_cases hlow : lowKill s pos = true
    · exact lowKill_false hc hi hlow
    cases L with
    | nil =>
      have hi' := trans_inv hi hcov
      have hgc := gen_cover t ht hc hi'
      have hgs := gen_sorted t (2 * N - 1) s
      have hgh := gen_honest t X (2 * N - 1) s hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos)
      cases cs with
      | nil =>
        rw [step_nil_nil t _ N pos s hlow] at h
        exact ih _ _ _ _ _ _ X h hcs hi' hgc hgs hgh
      | cons c0 cs' =>
        rcases step_nil_cons t _ N pos s c0 cs' hlow r h with ⟨hN, hs, _⟩ | h
        · apply hcs c0 List.mem_cons_self P q hc X
          rw [← hN, ← hs]
          exact hi'
        · exact ih _ _ _ _ _ _ X h hcs hi' hgc hgs hgh
    | cons c0 L' =>
      have hsort' := List.pairwise_cons.mp hsort
      have hhon' : ∀ c ∈ L', Honest X N c := fun c hc => hhon c (List.mem_cons_of_mem _ hc)
      have hh := hhon c0 List.mem_cons_self
      by_cases hlt : c0.v < pos
      · rw [step_cons_lt t _ N pos s c0 L' cs hlow hlt] at h
        refine ih _ _ _ _ _ _ X h hcs hi ?_ hsort'.2 hhon'
        intro p hp hpX hpp hp2N
        obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX hpp hp2N
        rcases List.mem_cons.mp hc' with rfl | hc'
        · omega
        · exact ⟨c', hc', hc'v⟩
      have hposv : pos ≤ c0.v := by omega
      have hvX : c0.v ∉ X := hi.notMem hposv hh.2.2.1 hh.2.2.2.1
      obtain ⟨cs1, h1, h2⟩ := step_cons t _ N pos s c0 L' cs hlow hlt r h
      by_cases hvP : c0.v ∈ P
      · have hval := valid_of_mem hc hi hh hvP hvX
        obtain ⟨hi2, hcov2⟩ := ins_inv hc hi hh hvP hposv hval hcov hsort
        rcases inc_cases (dfs t f) N s c0 L' cs cs1 h1 with ⟨_, hk, _⟩ | ⟨_, h3⟩ | ⟨hv, _⟩
        · rcases hk with hu | hr
          · exact upKill_false hc hi2 hu
          · exact resKill_false hc hi2 hr
        · exact ih _ _ _ _ _ _ _ h3 hcs hi2 hcov2 hsort'.2
            (fun c hc => honest_mono (Finset.subset_insert _ _) (hhon' c hc))
        · rw [hval] at hv; exact absurd hv (by simp)
      · have hcs1 : ∀ c ∈ cs1, Good c := by
          intro c hc'
          rcases inc_cases (dfs t f) N s c0 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
          · exact hcs c hc'
          · exact hcs c (dfs_sub t _ _ _ _ _ _ _ h3 c hc')
          · exact hcs c hc'
        obtain ⟨hi2, hcov2⟩ := skip_inv hi hh hposv hvP hcov hsort
        exact ih _ _ _ _ _ _ X h2 hcs1 hi2 hcov2 hsort'.2 hhon'

theorem checkCut_dfs (t : Tr) (fuel : ℕ) (c : Cut) (cs : List Cut) (h : checkCut t fuel c cs = true) :
    dfs t fuel c.N c.N (stOf c.xs) (gen t c.N (stOf c.xs)) cs = some [] := by
  unfold checkCut at h
  dsimp only at h
  split at h
  · assumption
  · simp at h

theorem checkCut_sound (t : Tr) (ht : Tr.ok t = true) (fuel : ℕ) (c : Cut) (cs : List Cut)
    (h : checkCut t fuel c cs = true) (hcs : ∀ c' ∈ cs, Good c') : Good c := by
  intro P q hc X hi
  exact dfs_sound t ht hc fuel _ _ _ _ cs _ X (checkCut_dfs t fuel c cs h) hcs hi (gen_cover t ht hc hi)
    (gen_sorted _ _ _) (gen_honest t X _ _ hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos))

end search

/- Part G: from the hypotheses of H3 to the balance equation and the facts of `Ctx`. -/

theorem root_mod {m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hm : 2 ^ 33 ∣ m) (hd : q ∣ 2 ^ m + 1) :
    q % RMOD = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hz : (((2 ^ (2 ^ 33 * k) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 33) k, pow_mul] at hz
  have := Fact.mk hq
  let x := (2 : ZMod q) ^ k
  have hx : x ^ (2 ^ 33 : ℕ) = -1 := by
    change ((2 : ZMod q) ^ k) ^ (2 ^ 33 : ℕ) = -1
    linear_combination hz
  have hn : x ^ (2 ^ 33 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x ^ (2 ^ (33 + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hdvd
  have h1 := hq.one_lt
  unfold RMOD
  have : (2 : ℕ) ^ (33 + 1) = 17179869184 := by norm_num
  rw [this] at hdvd
  omega

/-- The reduction: the hypotheses of H3 with `padicValNat 2 n ≠ 0` give the context of the search. -/
theorem ctx_of_H3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hd : 2 ^ 33 ∣ padicValNat 2 n) (ha : padicValNat 2 n ≠ 0) : ∃ P q, Ctx P q := by
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  set m := padicValNat 2 n with hmdef
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hPdef
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hdv
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hdv)
    simp [this]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, S7, S8⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK balance
  have hne3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp h3
    have := (Finset.mem_filter.mp hp).2
    exact this (by simp [h3])
  have m61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have m31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 61 m61 (by norm_num)
  -- the root q
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 2 ^ 33) hd
    obtain ⟨k, hk⟩ := h2
    rw [hk, pow_mul]
    have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj => rw [pow_succ, Nat.mul_mod, hj]; norm_num
    have := h4 k
    omega
  obtain ⟨q, hq, hqd, hq3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 ha
    have := (Nat.dvd_add_right h2m).mp hqd
    omega
  have hqP : q ∈ P := S2 q hq hq2 (hnz (by omega)) hqd
  have hm64 : 64 ≤ m := by
    obtain ⟨k, hk⟩ := hd
    have : k ≠ 0 := by rintro rfl; simp at hk; exact ha hk
    rw [hk]; nlinarith [Nat.one_le_iff_ne_zero.mpr this]
  refine ⟨P, q, ⟨fun p hp => (hP p hp).1, fun p hp => (hP p hp).2, hne3,
    fun p hp c hc hc2 hc3 hdv => S1 c hc hc2 (hnz hc3) p hp hdv,
    fun c hc hc2 hc3 p hp p' hp' h1 h2 => S3 c hc hc2 (hnz hc3) p hp p' hp' h1 h2,
    fun c hc hc2 hc3 p hp => S6 c hc hc2 (hnz hc3) p hp,
    m31, m61,
    fun p hp => S8 61 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) p hp,
    ?_, hqP, hq3, root_mod hq hq2 hd hqd, ?_, ?_⟩⟩
  · -- the 3-ledger
    intro hdiv
    have h1 : 3 ^ 6 ∣ 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by
      rw [← balance]; exact Dvd.dvd.mul_left hdiv _
    have h2 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
      have e : 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p = 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
      rw [e, show (3 : ℕ) ^ 6 = 3 ^ 5 * 3 by norm_num] at h1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3
      exact hne3 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p).symm
  · -- lower weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 244 * A1 = 2 * Q * 243 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have h64 : 2 ^ 64 ≤ Q := hQ ▸ Nat.pow_le_pow_right (by norm_num) hm64
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e64] at h64
    have core : WMN * (Q + 1) * 244 ≤ WMD * (2 * Q) * 243 := by
      show 4482558809911421042688 * (Q + 1) * 244 ≤ 2250502776992565297274 * (2 * Q) * 243
      linarith
    have key : (WMN * A) * ((Q + 1) * 244) ≤ (WMD * A1) * ((Q + 1) * 244) := by
      have e1 : (WMD * A1) * ((Q + 1) * 244) = WMD * (2 * Q * 243 * A) := by rw [← hbal]; ring
      rw [e1]
      calc (WMN * A) * ((Q + 1) * 244) = (WMN * (Q + 1) * 244) * A := by ring
        _ ≤ (WMD * (2 * Q) * 243) * A := Nat.mul_le_mul_right _ core
        _ = WMD * (2 * Q * 243 * A) := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  · -- upper weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 244 * A1 = 2 * Q * 243 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have key : (122 * A1) * ((Q + 1) * 244) < (243 * A) * ((Q + 1) * 244) := by
      have e1 : (122 * A1) * ((Q + 1) * 244) = 122 * (2 * Q * 243 * A) := by rw [← hbal]; ring
      rw [e1]
      have : 122 * (2 * Q) < (Q + 1) * 244 := by omega
      calc 122 * (2 * Q * 243 * A) = (122 * (2 * Q)) * (243 * A) := by ring
        _ < ((Q + 1) * 244) * (243 * A) := Nat.mul_lt_mul_of_pos_right this (by positivity)
        _ = (243 * A) * ((Q + 1) * 244) := by ring
    exact Nat.lt_of_mul_lt_mul_right key

/-- The initial state is in the invariant. -/
theorem inv_root {P : Finset ℕ} {q : ℕ} (hc : Ctx P q) : InvX P q 5 5 (stOf []) {31, 61} := by
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _, le_refl _, by norm_num⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc.m31
    · rw [Finset.mem_singleton.mp hx]; exact hc.m61
  · intro p hp hp5
    exact absurd (hc.ge5 hp) (by omega)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · right; left; rfl
    · right; right; exact Finset.mem_singleton.mp hx
  · decide
  · decide
  · intro c hcX p hp hpX hdv
    exfalso
    rcases Finset.mem_insert.mp hcX with rfl | hcX
    · have := hc.uniq 31 (by norm_num) (by norm_num) (by norm_num) p hp 61 hc.m61 hdv (by norm_num)
      exact hpX (by rw [this]; simp)
    · rw [Finset.mem_singleton.mp hcX] at hdv
      exact hc.no61 p hp hdv
  · intro o ho; simp [stOf, st0] at ho
  · decide
  · intro hdiv
    apply hc.ledger
    have : ∏ p ∈ P \ {31, 61}, (p + 1) ∣ ∏ p ∈ P, (p + 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
    exact hdiv.trans this
  · intro _ hq
    have hqm := hc.qm
    unfold RMOD at hqm
    rcases Finset.mem_insert.mp hq with rfl | hq
    · omega
    · rw [Finset.mem_singleton.mp hq] at hqm; omega

theorem ag_nil : ∀ c' ∈ ([] : List Cut), Good c' := by simp

theorem ag_cons {c : Cut} {cs : List Cut} (h : Good c) (hs : ∀ c' ∈ cs, Good c') :
    ∀ c' ∈ c :: cs, Good c' := by
  intro c' hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact h
  · exact hs c' hc'

set_option maxRecDepth 100000 in
open Tr in
def T : Tr := (n (n (n (n (n (n (n (n (n (n (n e 9 3 e) 15 3 (n e 21 3 e)) 25 5 (n (n e 27 3 e) 33 3 e)) 35 5 (n (n (n e 39 3 e) 45 3 (n e 51 3 e)) 55 5 (n (n e 57 3 e) 63 3 e))) 65 5 (n (n (n (n e 69 3 e) 75 3 (n e 77 7 e)) 81 3 (n (n e 85 5 e) 87 3 e)) 91 7 (n (n (n e 93 3 e) 95 5 (n e 105 3 e)) 111 3 (n (n e 115 5 e) 117 3 e)))) 119 7 (n (n (n (n (n e 125 5 e) 129 3 (n e 133 7 e)) 135 3 (n (n e 141 3 e) 143 11 e)) 145 5 (n (n (n e 147 3 e) 153 3 (n e 155 5 e)) 159 3 (n (n e 165 3 e) 169 13 e))) 171 3 (n (n (n (n e 175 5 e) 183 3 (n e 187 11 e)) 201 3 (n (n e 203 7 e) 205 5 e)) 207 3 (n (n (n e 215 5 e) 217 7 e) 219 3 (n (n e 221 13 e) 225 3 e))))) 231 3 (n (n (n (n (n (n e 235 5 e) 237 3 (n e 245 5 e)) 253 11 (n (n e 255 3 e) 259 7 e)) 261 3 (n (n (n e 267 3 e) 273 3 (n e 275 5 e)) 285 3 (n (n e 287 7 e) 291 3 e))) 295 5 (n (n (n (n e 301 7 e) 303 3 (n e 315 3 e)) 319 11 (n (n e 321 3 e) 325 5 e)) 327 3 (n (n (n e 335 5 e) 339 3 (n e 341 11 e)) 343 7 (n (n e 351 3 e) 375 3 e)))) 381 3 (n (n (n (n (n e 393 3 e) 395 5 (n e 407 11 e)) 411 3 (n (n e 413 7 e) 415 5 e)) 417 3 (n (n (n e 425 5 e) 429 3 (n e 435 3 e)) 437 19 (n (n e 441 3 e) 445 5 e))) 447 3 (n (n (n (n e 451 11 e) 453 3 (n e 455 5 e)) 459 3 (n (n e 465 3 e) 469 7 e)) 471 3 (n (n (n e 473 11 e) 475 5 e) 493 17 (n (n e 497 7 e) 505 5 e)))))) 507 3 (n (n (n (n (n (n (n e 511 7 e) 513 3 (n e 515 5 e)) 525 3 (n (n e 527 17 e) 535 5 e)) 543 3 (n (n (n e 551 19 e) 561 3 (n e 565 5 e)) 567 3 (n (n e 575 5 e) 583 11 e))) 591 3 (n (n (n (n e 597 3 e) 603 3 (n e 621 3 e)) 623 7 (n (n e 625 5 e) 627 3 e)) 645 3 (n (n (n e 651 3 e) 665 5 (n e 687 3 e)) 703 19 (n (n e 735 3 e) 745 5 e)))) 747 3 (n (n (n (n (n e 763 7 e) 765 3 (n e 767 13 e)) 785 5 (n (n e 791 7 e) 803 11 e)) 813 3 (n (n (n e 815 5 e) 831 3 (n e 835 5 e)) 845 5 (n (n e 851 23 e) 873 3 e))) 875 5 (n (n (n (n e 885 3 e) 891 3 (n e 903 3 e)) 905 5 (n (n e 935 5 e) 961 31 e)) 987 3 (n (n (n e 1011 3 e) 1015 5 e) 1023 3 (n (n e 1027 13 e) 1045 5 e))))) 1047 3 (n (n (n (n (n (n e 1055 5 e) 1071 3 (n e 1081 23 e)) 1083 3 (n (n e 1095 3 e) 1121 19 e)) 1125 3 (n (n (n e 1127 7 e) 1131 3 (n e 1135 5 e)) 1141 7 (n (n e 1143 3 e) 1145 5 e))) 1167 3 (n (n (n (n e 1183 7 e) 1195 5 (n e 1207 17 e)) 1215 3 (n (n e 1221 3 e) 1233 3 e)) 1235 5 (n (n (n e 1243 11 e) 1247 29 e) 1257 3 (n (n e 1313 13 e) 1325 5 e)))) 1331 11 (n (n (n (n (n e 1355 5 e) 1375 5 (n e 1407 3 e)) 1461 3 (n (n e 1465 5 e) 1467 3 e)) 1473 3 (n (n (n e 1491 3 e) 1495 5 (n e 1501 19 e)) 1503 3 (n (n e 1517 37 e) 1521 3 e))) 1527 3 (n (n (n (n e 1535 5 e) 1541 23 (n e 1547 7 e)) 1577 19 (n (n e 1605 3 e) 1625 5 e)) 1631 7 (n (n (n e 1633 23 e) 1643 31 e) 1645 5 (n (n e 1647 3 e) 1655 5 e))))))) 1685 5 (n (n (n (n (n (n (n (n e 1691 19 e) 1701 3 (n e 1703 13 e)) 1715 5 (n (n e 1751 17 e) 1765 5 e)) 1767 3 (n (n (n e 1771 7 e) 1773 3 (n e 1775 5 e)) 1785 3 (n (n e 1793 11 e) 1807 13 e))) 1853 17 (n (n (n (n e 1865 5 e) 1897 7 (n e 1923 3 e)) 1937 13 (n (n e 1975 5 e) 1977 3 e)) 2023 7 (n (n (n e 2031 3 e) 2047 23 (n e 2055 3 e)) 2061 3 (n (n e 2065 5 e) 2067 3 e)))) 2091 3 (n (n (n (n (n e 2095 5 e) 2101 11 (n e 2103 3 e)) 2163 3 (n (n e 2167 11 e) 2173 41 e)) 2175 3 (n (n (n e 2185 5 e) 2187 3 (n e 2191 7 e)) 2201 31 (n (n e 2205 3 e) 2233 7 e))) 2235 3 (n (n (n (n e 2245 5 e) 2247 3 (n e 2255 5 e)) 2265 3 (n (n e 2283 3 e) 2285 5 e)) 2291 29 (n (n (n e 2303 7 e) 2335 5 e) 2367 3 (n (n e 2391 3 e) 2415 3 e))))) 2425 5 (n (n (n (n (n (n e 2427 3 e) 2431 11 (n e 2443 7 e)) 2471 7 (n (n e 2481 3 e) 2487 3 e)) 2495 5 (n (n (n e 2515 5 e) 2545 5 (n e 2627 37 e)) 2651 11 (n (n e 2751 3 e) 2793 3 e))) 2815 5 (n (n (n (n e 2885 5 e) 2923 37 (n e 2931 3 e)) 2935 5 (n (n e 2941 17 e) 2943 3 e)) 2947 7 (n (n (n e 2983 19 e) 2991 3 (n e 3003 3 e)) 3007 31 (n (n e 3013 23 e) 3035 5 e)))) 3043 17 (n (n (n (n (n e 3045 3 e) 3047 11 (n e 3055 5 e)) 3063 3 (n (n e 3071 37 e) 3095 5 e)) 3101 7 (n (n (n e 3143 7 e) 3155 5 (n e 3211 13 e)) 3215 5 (n (n e 3245 5 e) 3255 3 e))) 3263 13 (n (n (n (n e 3267 3 e) 3281 17 (n e 3287 19 e)) 3291 3 (n (n e 3295 5 e) 3311 7 e)) 3325 5 (n (n (n e 3327 3 e) 3353 7 e) 3357 3 (n (n e 3377 11 e) 3383 17 e)))))) 3403 41 (n (n (n (n (n (n (n e 3425 5 e) 3431 47 (n e 3477 3 e)) 3481 59 (n (n e 3483 3 e) 3493 7 e)) 3495 3 (n (n (n e 3501 3 e) 3503 31 (n e 3531 3 e)) 3535 5 (n (n e 3543 3 e) 3551 53 e))) 3561 3 (n (n (n (n e 3587 17 e) 3641 11 (n e 3647 7 e)) 3665 5 (n (n e 3707 11 e) 3731 7 e)) 3743 19 (n (n (n e 3773 7 e) 3795 3 (n e 3913 7 e)) 3925 5 (n (n e 3955 5 e) 4041 3 e)))) 4047 3 (n (n (n (n (n e 4063 17 e) 4095 3 (n e 18036973 4241 e)) 20888191 4283 (n (n e 25257983 4877 e) 27210751 4259 e)) 29884187 4271 (n (n (n e 31096831 5087 e) 31334873 4973 (n e 33562883 4567 e)) 33812447 5261 (n (n e 36231751 5927 e) 37404671 5897 e))) 37465633 5693 (n (n (n (n e 40814567 6089 e) 40829483 5003 (n e 43542347 4241 e)) 46360333 4297 (n (n e 48234127 6451 e) 48578297 5333 e)) 50323423 4099 (n (n (n e 50331647 6563 e) 53996297 4159 e) 53998367 4507 (n (n e 54121943 5669 e) 54421903 5879 e))))) 55157671 4993 (n (n (n (n (n (n e 58185311 7001 e) 58185727 5233 (n e 58188863 4289 e)) 59301887 7481 (n (n e 59306483 4219 e) 60271151 5851 e)) 61181327 4703 (n (n (n e 67104761 5939 e) 67125767 5399 (n e 67624637 7703 e)) 67624891 6199 (n (n e 70243763 8263 e) 71591231 5527 e))) 74257153 4217 (n (n (n (n e 74375263 8263 e) 75205631 4421 (n e 75482111 4289 e)) 76545463 4987 (n (n e 77135711 6599 e) 77416447 5381 e)) 77575543 6131 (n (n (n e 77621503 4253 e) 77689393 6451 e) 78176243 8263 (n (n e 79069183 4999 e) 81778847 7723 e)))) 83315711 8599 (n (n (n (n (n e 87130271 9161 e) 87282851 8447 (n e 87293951 5107 e)) 89456701 7951 (n (n e 93658351 9043 e) 97499071 8629 e)) 100650463 4451 (n (n (n e 100650911 5821 e) 100651007 6761 (n e 101185151 5783 e)) 101436827 9011 (n (n e 104555543 9293 e) 106249063 8237 e))) 108838843 4673 (n (n (n (n e 108846587 7829 e) 108847103 8689 (n e 109735201 6829 e)) 112396901 6269 (n (n e 117090041 7717 e) 117686927 4357 e)) 120233657 5653 (n (n (n e 121257887 9173 e) 122222263 6653 e) 123903223 6827 (n (n e 124861951 4723 e) 125352911 5431 e)))))))) 125837983 6829 (n (n (n (n (n (n (n (n (n e 134176513 4973 e) 134743423 6521 (n e 135238783 6133 e)) 135265271 6101 (n (n e 138394343 9059 e) 140488463 5107 e)) 141602267 8237 (n (n (n e 144295807 11171 e) 144326647 9403 (n e 144703211 11897 e)) 145092097 6229 (n (n e 145417043 11399 e) 145423247 10711 e))) 147410687 11887 (n (n (n (n e 147628031 4993 e) 149814527 10799 (n e 150208511 4817 e)) 150417023 7681 (n (n e 150583343 11311 e) 150966911 8641 e)) 155155001 4231 (n (n (n e 155163263 4423 e) 156760441 10061 (n e 159382297 9967 e)) 161985191 9199 (n (n e 163240991 5281 e) 163547897 7253 e)))) 163547903 8737 (n (n (n (n (n e 163850303 11987 e) 166858687 5087 (n e 167313407 4463 e)) 173205467 7219 (n (n e 184786061 11071 e) 185825183 13553 e)) 185836051 12433 (n (n (n e 192795143 4657 e) 194409983 10499 (n e 200572927 11813 e)) 200667127 12823 (n (n e 205626857 9181 e) 212388863 5653 e))) 212726783 8297 (n (n (n (n e 214318087 13963 e) 215366167 7817 (n e 216440831 5273 e)) 216489983 4649 (n (n e 217694207 6763 e) 218077183 14639 e)) 219610751 13537 (n (n (n e 222755783 14629 e) 229638137 4643 e) 230729503 4253 (n (n e 232767487 10223 e) 234595391 11909 e))))) 240534001 14411 (n (n (n (n (n (n e 252522481 6247 e) 254081171 9043 (n e 256505063 5441 e)) 267479591 7951 (n (n e 268370303 10159 e) 268418687 4993 e)) 268534633 10133 (n (n (n e 268535831 14173 e) 270498551 14929 (n e 274169143 7349 e)) 280352207 9371 (n (n e 286333183 14683 e) 288591871 4783 e))) 295220021 5351 (n (n (n (n e 299383283 7817 e) 299714647 8923 (n e 301203443 17047 e)) 301940543 11987 (n (n e 306146377 14447 e) 307246273 10009 e)) 307953661 10771 (n (n (n e 310310003 8233 e) 312692711 13171 (n e 320553511 6133 e)) 321446143 13267 (n (n e 321454271 15497 e) 321466367 10391 e)))) 323521837 15919 (n (n (n (n (n e 324005887 16787 e) 326479511 4271 (n e 328385423 6709 e)) 345490511 4909 (n (n e 346409471 7949 e) 346433831 6449 e)) 348237797 18127 (n (n (n e 349175807 6343 e) 366686591 5483 (n e 374587391 5623 e)) 374636543 15173 (n (n e 384731807 6947 e) 384803141 7949 e))) 387800143 8123 (n (n (n (n e 389996287 6277 e) 390662143 7841 (n e 391184383 8819 e)) 399434303 17597 (n (n e 405724607 11399 e) 405747311 18121 e)) 413796223 6151 (n (n (n e 416841727 9437 e) 417067921 7331 e) 424818011 9241 (n (n e 425459711 6211 e) 429547367 11863 e)))))) 431970431 20719 (n (n (n (n (n (n (n e 432828821 6863 e) 432868991 8929 (n e 432887801 6599 e)) 432975551 8783 (n (n e 435387647 5501 e) 438466183 16097 e)) 438940807 4951 (n (n (n e 451710463 4691 e) 455118847 7247 (n e 461918111 20107 e)) 465477631 4871 (n (n e 469005311 16001 e) 469116191 20431 e))) 469118543 4111 (n (n (n (n e 469134767 6143 e) 469143551 4889 (n e 474451871 5623 e)) 481036441 12007 (n (n e 484933583 6673 e) 485279471 8521 e)) 485978111 8009 (n (n (n e 502619267 4337 e) 503326391 19219 (n e 517111807 6961 e)) 534176681 11987 (n (n e 536740223 6011 e) 536803327 5197 e)))) 536837347 5279 (n (n (n (n (n e 536837351 12263 e) 539655847 7057 (n e 540867857 6317 e)) 541064527 8233 (n (n e 544120831 5903 e) 553647071 5783 e)) 566484991 15541 (n (n (n e 572729063 16561 e) 576450257 15581 (n e 577306591 7121 e)) 578742743 4691 (n (n e 585036167 23311 e) 598867967 11617 e))) 599256611 7129 (n (n (n (n e 599258111 8681 e) 599687167 14713 (n e 603902591 5563 e)) 603903737 6247 (n (n e 603975023 17839 e) 603979007 23087 e)) 614610943 4591 (n (n (n e 615809023 16699 e) 616929737 19697 e) 617040383 5659 (n (n e 624480223 23041 e) 624492541 14633 e))))) 625492991 14731 (n (n (n (n (n (n e 625524733 9679 e) 631504883 8093 (n e 641334271 16477 e)) 648011647 14891 (n (n e 648978377 4787 e) 653082431 7879 e)) 658345151 24623 (n (n (n e 674489471 7151 e) 674562047 12583 (n e 684834431 7537 e)) 685321751 17923 (n (n e 696532547 4813 e) 715653247 10333 e))) 716102143 5237 (n (n (n (n e 747605503 6691 e) 747605941 4679 (n e 749262847 10909 e)) 753490271 11161 (n (n e 769560823 11003 e) 769607791 4603 e)) 771227551 21841 (n (n (n e 777725183 12347 e) 802128247 6599 e) 805109891 22147 (n (n e 805175263 5059 e) 805206911 7681 e)))) 805306367 15683 (n (n (n (n (n e 822507431 28493 e) 822607871 17729 (n e 827592361 9851 e)) 841916407 27953 (n (n e 844253327 11351 e) 856530943 17957 e)) 857119441 12161 (n (n (n e 859094783 23879 e) 861464671 6571 (n e 863112143 13903 e)) 863783897 11057 (n (n e 864026623 6091 e) 868864141 8741 e))) 870670523 9467 (n (n (n (n e 870688681 26021 e) 891023207 21893 (n e 892551551 5849 e)) 896702843 7949 (n (n e 896763961 4651 e) 911327231 5431 e)) 918439133 5779 (n (n (n e 923686051 4423 e) 923856253 5309 e) 924197783 6101 (n (n e 928992971 29851 e) 929509751 6679 e))))))) 931135483 11471 (n (n (n (n (n (n (n (n e 956124671 28547 e) 958220701 24337 (n e 961662287 5717 e)) 969130697 31039 (n (n e 969130703 26759 e) 972017663 6359 e)) 991091743 4679 (n (n (n e 991120177 12539 e) 994992127 25013 (n e 1002715871 18211 e)) 1004594893 12671 (n (n e 1016326607 29921 e) 1069834223 8461 e))) 1073733631 8941 (n (n (n (n e 1074716407 7027 e) 1081932287 16433 (n e 1081996787 18371 e)) 1107161087 20611 (n (n e 1132843741 8641 e) 1134416407 4507 e)) 1154294263 7237 (n (n (n e 1154480707 12037 e) 1158611351 8243 (n e 1163499263 15497 e)) 1172092927 14173 (n (n e 1181024231 5849 e) 1199220247 6361 e)))) 1203326951 22343 (n (n (n (n (n e 1228914913 9277 e) 1241211317 15881 (n e 1255162297 8237 e)) 1285816991 20023 (n (n e 1295881511 8219 e) 1296039907 8273 e)) 1297956767 15733 (n (n (n e 1306062047 33863 e) 1316578181 16067 (n e 1324437791 12809 e)) 1334547443 20899 (n (n e 1385637881 30011 e) 1392807047 27917 e))) 1392951191 25969 (n (n (n (n e 1395277823 6073 e) 1396531403 4127 (n e 1476214783 31883 e)) 1476383347 4451 (n (n e 1478024861 16073 e) 1486725563 22343 e)) 1498340351 7681 (n (n (n e 1506892487 5477 e) 1509778883 6763 e) 1527283711 4987 (n (n e 1539121663 20149 e) 1551082927 17231 e))))) 1551332863 6421 (n (n (n (n (n (n e 1555279871 7411 e) 1559995711 6089 (n e 1574506783 4603 e)) 1597826623 20521 (n (n e 1616825423 14303 e) 1618952063 14851 e)) 1622863343 9283 (n (n (n e 1645005497 13339 e) 1655074471 38651 (n e 1667661823 26893 e)) 1699110911 4457 (n (n e 1718185367 5197 e) 1726224287 21277 e))) 1727839831 9007 (n (n (n (n e 1731901487 11717 e) 1741236863 7129 (n e 1741237151 22277 e)) 1741545401 10193 (n (n e 1761569023 26879 e) 1770662911 12373 e)) 1798287923 26171 (n (n (n e 1822654451 19157 e) 1847364097 37699 (n e 1847647103 12301 e)) 1847717881 23767 (n (n e 1848395903 8209 e) 1857695627 31237 e)))) 1862036447 6361 (n (n (n (n (n e 1862041847 25411 e) 1862256323 5749 (n e 1876464767 8081 e)) 1924579967 12959 (n (n e 1939734311 10253 e) 1940913977 6703 e)) 1944059867 22741 (n (n (n e 1944059903 34747 e) 1982122111 21323 (n e 1986643727 5309 e)) 1997555551 12713 (n (n e 2002197503 25951 e) 2035466591 12379 e))) 2036086783 20357 (n (n (n (n e 2074067503 4243 e) 2139780281 4513 (n e 2147090431 7247 e)) 2158602751 10513 (n (n e 2193350077 43499 e) 2214313727 9629 e)) 2214320063 9649 (n (n (n e 2214586103 4673 e) 2265525061 8069 e) 2308541551 24421 (n (n e 2308669283 9293 e) 2314969871 6571 e)))))) 2317222703 18587 (n (n (n (n (n (n (n e 2326738943 39461 e) 2343972863 24907 (n e 2365584383 8243 e)) 2397039401 36017 (n (n e 2403336191 17359 e) 2415231023 15401 e)) 2415525863 46703 (n (n (n e 2415900023 32143 e) 2449454263 6199 (n e 2468020223 48563 e)) 2483008357 15601 (n (n e 2496676043 18973 e) 2496680447 28099 e))) 2567667457 45893 (n (n (n (n e 2587885567 12473 e) 2588618111 6971 (n e 2592065533 27917 e)) 2592076567 5923 (n (n e 2610429823 46771 e) 2617225097 6689 e)) 2617225103 9431 (n (n (n e 2642515943 10253 e) 2648442287 22079 (n e 2648740333 36761 e)) 2669723647 36919 (n (n e 2786976713 5939 e) 2862616573 11393 e)))) 2952766783 40993 (n (n (n (n (n e 2952781471 5059 e) 2973092351 7681 (n e 2973451253 30977 e)) 2996865023 38303 (n (n e 3013784681 6791 e) 3020201663 7127 e)) 3054307327 15451 (n (n (n e 3084887053 4327 e) 3084910207 7247 (n e 3097880831 33581 e)) 3102664703 14533 (n (n e 3110558207 11621 e) 3110559743 26251 e))) 3212432407 5167 (n (n (n (n e 3220443167 47563 e) 3310413823 17291 (n e 3336148807 26683 e)) 3345777263 38971 (n (n e 3367602127 37831 e) 3398933171 54833 e)) 3436378943 36269 (n (n (n e 3455696891 44839 e) 3463442123 29683 e) 3489021847 4261 (n (n e 3531749503 32141 e) 3541324351 58189 e))))) 3559350271 13613 (n (n (n (n (n (n e 3564092927 21149 e) 3566927863 10079 (n e 3645115391 5573 e)) 3693051407 10589 (n (n e 3693124991 19333 e) 3695435767 13721 e)) 3724081967 25703 (n (n (n e 3726075263 8923 e) 3752746643 5273 (n e 3752957183 44887 e)) 3876522791 5279 (n (n e 3964480711 54979 e) 3995451983 10501 e))) 4005050303 8273 (n (n (n (n e 4026601247 7321 e) 4026814291 5987 (n e 4065306431 12119 e)) 4136142847 18427 (n (n e 4278773423 6719 e) 4279673471 29209 e)) 4293920207 40093 (n (n (n e 4293924343 6803 e) 4293924863 16451 e) 4294436863 21407 (n (n e 4294443007 33601 e) 4294967293 9241 e)))) 4296609311 10607 (n (n (n (n (n e 4316421127 59671 e) 4317246697 60737 (n e 4327976831 14621 e)) 4328513471 4373 (n (n e 4459691657 34429 e) 4530961867 23081 e)) 4530962431 64279 (n (n (n e 4581832511 6197 e) 4611628451 15667 (n e 4617364943 11447 e)) 4627365311 4591 (n (n e 4630475903 31091 e) 4634445407 5099 e))) 4644121021 11593 (n (n (n (n e 4694206511 10799 e) 4730570303 9419 (n e 4731137687 7219 e)) 4752123391 4603 (n (n e 4752998113 9283 e) 4794064511 32089 e)) 4797759487 12583 (n (n (n e 4813160447 32479 e) 4819206143 4253 e) 4819218527 22469 (n (n e 4831241087 5897 e) 4860408823 36979 e))))))))) 4897824823 67559 (n (n (n (n (n (n (n (n (n (n e 4915244023 36187 e) 4917562423 28031 (n e 4927058911 18517 e)) 4953855007 35747 (n (n e 4964927207 5669 e) 4965552623 16763 e)) 4968100351 21061 (n (n (n e 4993358423 15401 e) 5040891077 6211 (n e 5061104947 5827 e)) 5099035727 24631 (n (n e 5175770623 6217 e) 5183766527 46337 e))) 5213033327 11093 (n (n (n (n e 5223711407 8461 e) 5234451377 11903 (n e 5285031923 36319 e)) 5296919801 27733 (n (n e 5311985423 14071 e) 5339025401 9173 e)) 5347817983 4889 (n (n (n e 5461423103 41539 e) 5542551527 49499 (n e 5726273023 11351 e)) 5866648211 9067 (n (n e 5993361383 47363 e) 5993730047 28603 e)))) 6156338207 20939 (n (n (n (n (n e 6157226527 12619 e) 6173967871 61129 (n e 6173968291 66089 e)) 6204331711 10979 (n (n e 6205341503 27647 e) 6250594303 53197 e)) 6425673343 5179 (n (n (n e 6441664511 30431 e) 6442400057 13789 (n e 6475808243 15647 e)) 6492731507 4481 (n (n e 6581492647 16223 e) 6582255103 7481 e))) 6582255583 48341 (n (n (n (n e 6691527383 40351 e) 6721880653 10867 (n e 6797088383 7669 e)) 6872757887 4493 (n (n e 6911688703 25097 e) 6926105831 6599 e)) 6926884247 26881 (n (n (n e 6966161507 18427 e) 6967855393 12659 e) 6982095583 7741 (n (n e 7046709247 64499 e) 7062506161 30931 e))))) 7117831561 63793 (n (n (n (n (n (n e 7119306751 36709 e) 7140415487 54193 (n e 7185634943 62603 e)) 7290617783 16069 (n (n e 7348399571 5407 e) 7389652223 15937 e)) 7430594623 63421 (n (n (n e 7452150527 16729 e) 7486350863 6791 (n e 7493812223 14489 e)) 7505493287 5711 (n (n e 7506296393 24551 e) 7650350303 41897 e))) 7650388607 6197 (n (n (n (n e 7755400703 37951 e) 7757961377 11173 (n e 7775093783 52957 e)) 7928481031 7873 (n (n e 7973957713 29153 e) 7989734461 15299 e)) 8009146367 12143 (n (n (n e 8052856687 26177 e) 8053628711 6427 (n e 8589397631 16633 e)) 8589409151 54319 (n (n e 8589410131 13921 e) 8654380997 10867 e)))) 8655634087 23209 (n (n (n (n (n e 8920078847 71479 e) 9061924111 83063 (n e 9222135413 19853 e)) 9234729983 30013 (n (n e 9235000517 58211 e) 9236905471 21193 e)) 9253601663 31051 (n (n (n e 9260950367 11059 e) 9307377707 18731 (n e 9345996263 40699 e)) 9520553983 48299 (n (n e 9581887487 6673 e) 9586959743 33487 e))) 9594994621 9293 (n (n (n (n e 9626320883 32887 e) 9636745631 24851 (n e 9661698047 80849 e)) 9662444537 67829 (n (n e 9720823711 14071 e) 9854119927 83857 e)) 9854517247 26489 (n (n (n e 10006560743 26959 e) 10007887871 17489 e) 10104078071 43067 (n (n e 10368188407 8297 e) 10368289823 5857 e)))))) 10368299093 11069 (n (n (n (n (n (n (n e 10447421183 80141 e) 10468900391 38183 (n e 10595248511 34261 e)) 10595501743 19717 (n (n e 10616901311 45403 e) 10708088207 83933 e)) 10737627253 13331 (n (n (n e 11148388373 64601 e) 11173625831 6967 (n e 11538514303 66697 e)) 11540594437 59393 (n (n e 11540611063 58099 e) 11541299071 5647 e))) 11542636543 5527 (n (n (n (n e 11826352127 10691 e) 11892369407 101999 (n e 11894230703 4969 e)) 11940593663 66337 (n (n e 11988269053 6529 e) 12408334591 42509 e)) 12409793287 45427 (n (n (n e 12442106903 17789 e) 12836667391 21227 (n e 12851216383 97973 e)) 12881677043 24821 (n (n e 12881760377 4373 e) 12882280447 8039 e)))) 12883263487 55163 (n (n (n (n (n e 12884803367 6203 e) 12884865023 84067 (n e 12887433941 28687 e)) 12981866753 6271 (n (n e 12983205497 53629 e) 12983451647 11579 e)) 12985165631 17401 (n (n (n e 13058899871 28603 e) 13162674103 5119 (n e 13162723207 11621 e)) 13343817727 8219 (n (n e 13593150371 92693 e) 13716357631 24821 e))) 13745553407 63029 (n (n (n (n e 13822736383 7879 e) 13824386431 88747 (n e 13824425983 19571 e)) 13932429311 6397 (n (n e 14044431601 10487 e) 14065958243 76333 e)) 14165297407 37139 (n (n (n e 14236820341 21157 e) 14256371711 80929 e) 14563794943 5279 (n (n e 14581235561 66403 e) 14747793791 25219 e))))) 14781176831 13729 (n (n (n (n (n (n e 14781179891 17939 e) 14781186047 8707 (n e 14862143567 24373 e)) 14894535443 40883 (n (n e 14896327871 49697 e) 14898050591 13537 e)) 14898167807 7237 (n (n (n e 15529279487 10979 e) 15739724977 28687 (n e 15981346687 68389 e)) 15982297087 55243 (n (n e 15983273983 5693 e) 16017308357 55763 e))) 16045006847 13241 (n (n (n (n e 16106440991 4177 e) 16547451607 104347 (n e 17051728073 10597 e)) 17118242087 104149 (n (n e 17175680831 11887 e) 17175687167 5923 e)) 17265684511 5591 (n (n (n e 17310941177 8423 e) 17311907111 6763 e) 17311956863 54601 (n (n e 17313430531 49363 e) 17313554143 38543 e)))) 17716740071 8737 (n (n (n (n (n e 18152943607 65437 e) 18468332543 41969 (n e 18469354271 20071 e)) 18509461247 7877 (n (n e 18518654423 77783 e) 18521993471 130051 e)) 18542060357 5477 (n (n (n e 18576572071 37831 e) 18613876271 5323 (n e 18754610983 10909 e)) 19176333311 5449 (n (n e 19187523967 15349 e) 19249706243 43441 e))) 19254854183 31751 (n (n (n (n e 19324206911 18593 e) 19324882943 5407 (n e 19592069143 50459 e)) 19593635077 5399 (n (n e 19746766847 17939 e) 19818516727 89273 e)) 19872401407 4973 (n (n (n e 20015624191 38327 e) 20018806783 21937 e) 20165641967 86371 (n (n e 20514748403 4481 e) 20574536447 22619 e))))))) 20736524287 43013 (n (n (n (n (n (n (n (n e 20736638591 32143 e) 21065251001 5903 (n e 21138828287 4127 e)) 21187520687 26987 (n (n e 21188802251 52121 e) 21247939487 25229 e)) 21415885817 9473 (n (n (n e 21415885823 13807 e) 21520705307 4987 (n e 22291783823 31723 e)) 22422956711 5581 (n (n e 22900903933 27793 e) 23466673751 12821 e))) 23785623527 61909 (n (n (n (n e 23786983343 16937 e) 23788461407 5867 (n e 23881580543 142421 e)) 23972020031 9283 (n (n e 23974910951 8741 e) 24160886201 29347 e)) 24624442657 44917 (n (n (n e 24679237663 53173 e) 24695611393 7949 (n e 24722747143 26849 e)) 24887205887 6199 (n (n e 25565209727 73877 e) 25568444287 89899 e)))) 25671135103 73613 (n (n (n (n (n e 25702694911 29959 e) 25763546063 13879 (n e 25763546111 16993 e)) 25765085183 39983 (n (n e 25767450623 90481 e) 25769601023 4241 e)) 25769754613 10667 (n (n (n e 25866829487 7229 e) 25966886591 18803 (n e 25966903037 29383 e)) 26322235063 96289 (n (n e 26322310381 135617 e) 26325446431 117353 e))) 26330267647 67477 (n (n (n (n e 26479138303 9377 e) 26766218111 160019 (n e 26978847737 6101 e)) 27229016057 28349 (n (n e 27229415231 51521 e) 27615243217 146647 e)) 27705212921 10139 (n (n (n e 27707572223 10733 e) 27859795967 25933 e) 27861456533 36821 (n (n e 27862740991 126337 e) 28470345727 5693 e))))) 28474731407 13411 (n (n (n (n (n (n e 28477145533 80683 e) 28561661951 7883 (n e 28772606201 137587 e)) 29723129951 63667 (n (n e 29727891371 5279 e) 29764439591 21169 e)) 29789070881 6353 (n (n (n e 29789070887 7699 e) 29975642111 14827 (n e 30021973151 5953 e)) 31058551967 7993 (n (n e 31097897483 5861 e) 31104786431 43499 e))) 31968833023 35797 (n (n (n (n e 32040402431 95917 e) 32212888891 79399 (n e 34091033671 74887 e)) 34351355903 29753 (n (n e 34351362047 9473 e) 34353184807 89519 e)) 34357592063 82493 (n (n (n e 34357638143 8467 e) 34359670783 33773 (n e 34621620223 47857 e)) 34622515327 100769 (n (n e 34628105711 14347 e) 35433377663 30491 e)))) 35683832111 156941 (n (n (n (n (n e 36247652383 32233 e) 36938116297 4591 (n e 36938884691 22039 e)) 36938919551 42331 (n (n e 37043986943 14957 e) 37044020063 185797 e)) 37225990013 12941 (n (n (n e 37842468863 9371 e) 37849110527 113647 (n e 38352667007 79697 e)) 38379423793 114613 (n (n e 38509891997 163483 e) 38546982527 49277 e))) 38648119343 136519 (n (n (n (n e 38649765887 22409 e) 39191276983 24109 (n e 39416479741 4937 e)) 39488169647 112103 (n (n e 39721787327 33461 e) 39723444223 8627 e)) 39723446143 10837 (n (n (n e 39927204607 9397 e) 40416197711 20753 e) 40801868287 104347 (n (n e 41362110721 71249 e) 41469815831 86263 e)))))) 41472960917 12241 (n (n (n (n (n (n (n e 41790484607 149183 e) 42495905471 6569 (n e 42618345157 22937 e)) 43363130623 17729 (n (n e 44583567647 45707 e) 46170545401 7253 e)) 47305233407 5393 (n (n (n e 47305408511 55609 e) 47944040447 43717 (n e 47953076221 80953 e)) 47953250291 67231 (n (n e 49257765247 4889 e) 49383078463 109819 e))) 49633338367 182239 (n (n (n (n e 49642732031 8839 e) 50465865727 190759 (n e 51335487793 51839 e)) 51532922927 84533 (n (n e 51533266937 5051 e) 51533266943 93893 e)) 51539202047 73061 (n (n (n e 51539213567 119653 e) 51738413567 19717 (n e 51933806591 18587 e)) 51941852057 15661 (n (n e 52235596823 9049 e) 53881634047 210601 e)))) 54862544887 43133 (n (n (n (n (n e 55136749567 4507 e) 55194970367 37049 (n e 55281079877 14621 e)) 55293404167 27617 (n (n e 55715365631 84719 e) 55719327791 31219 e)) 55827679231 213589 (n (n (n e 56260521983 5009 e) 57883705471 6971 (n e 58324497863 4421 e)) 58324942463 13553 (n (n e 58779964391 68737 e) 58780905233 6689 e))) 58786900583 14461 (n (n (n (n e 59010749087 8539 e) 59117666303 102259 (n e 59124744191 57179 e)) 59148668927 40739 (n (n e 59504997911 170111 e) 59592215687 243479 e)) 59617204223 21757 (n (n (n e 59951284061 29333 e) 62047279103 17681 e) 62650316327 79433 (n (n e 63431955583 75781 e) 63917875711 146743 e))))) 64180027157 86453 (n (n (n (n (n (n e 65661185503 20549 e) 66181978321 125107 (n e 68719345663 20897 e)) 68726424191 19013 (n (n e 69235312127 6389 e) 69243566627 42223 e)) 69243632663 32359 (n (n (n e 69256347647 92849 e) 69647462431 102539 (n e 70866400637 21163 e)) 71925432703 32203 (n (n e 73309616143 9173 e) 73876373503 245527 e))) 73880567807 13693 (n (n (n (n e 74037854207 51787 e) 77308803071 69019 (n e 77308820207 15287 e)) 77309313023 7079 (n (n e 77766589951 5333 e) 78824342353 11987 e)) 78832992253 8641 (n (n (n e 79274369023 13841 e) 79274377183 122131 e) 79489605631 7193 (n (n e 80048442983 47119 e) 80062906271 62303 e)))) 80832395291 47441 (n (n (n (n (n e 82293814271 19963 e) 82812397783 161411 (n e 82940264447 8311 e)) 83751697487 25409 (n (n e 83751861503 4691 e) 85234237447 18223 e)) 86726261071 93179 (n (n (n e 88491953903 160367 e) 89382617087 124643 (n e 94489010131 80513 e)) 94489280467 71719 (n (n e 95147507711 6449 e) 95514296837 114593 e))) 95524749311 24659 (n (n (n (n e 95906168431 4723 e) 95906500607 127807 (n e 96643544807 203051 e)) 98491637423 4637 (n (n e 98507141911 9857 e) 99150200573 27851 e)) 99273252641 37139 (n (n (n e 99285417977 116423 e) 100913250301 54181 e) 100930961311 11927 (n (n e 102255181823 133103 e) 102809970751 29959 e)))))))) 102810779647 77617 (n (n (n (n (n (n (n (n (n e 103054184447 5393 e) 103066042367 207497 (n e 103066435607 5209 e)) 103467317951 7607 (n (n e 103865415977 13463 e) 103865515031 4373 e)) 103867545983 37561 (n (n (n e 106730995213 52727 e) 107064437951 28181 (n e 107763268051 230081 e)) 109723025407 40177 (n (n e 109731381247 273073 e) 110562225791 7877 e))) 110595195901 40763 (n (n (n (n e 110812245707 112573 e) 111430731263 36433 (n e 111713518087 71261 e)) 112521043967 114593 (n (n e 113081094011 38321 e) 113322355711 6689 e)) 113898925631 5501 (n (n (n e 117553200383 8609 e) 117561810467 31123 (n e 117989271871 70373 e)) 118234430543 5483 (n (n e 118249402367 25577 e) 118251036671 53309 e)))) 118253600767 80909 (n (n (n (n (n e 118254206207 72383 e) 118911562751 124991 (n e 119163518951 4957 e)) 119185077247 208213 (n (n e 120065359871 120623 e) 124418254847 330233 e)) 124419145727 4451 (n (n (n e 127859724361 94613 e) 128845707007 41357 (n e 130089388367 19031 e)) 132380244103 46811 (n (n e 136340238367 210437 e) 137405494271 41947 e))) 137421651967 28627 (n (n (n (n e 137421914143 7817 e) 138470492183 190783 (n e 138495654911 40693 e)) 138511636463 44159 (n (n e 138512299007 31271 e) 141733515263 8839 e)) 141733920767 333563 (n (n (n e 146606751743 6379 e) 147554166623 6323 e) 147572101667 92461 (n (n e 147773436287 39847 e) 148075284767 31583 e))))) 148157435891 36979 (n (n (n (n (n (n e 148174798847 71329 e) 148585544671 89527 (n e 151396441961 8969 e)) 151865234167 84463 (n (n e 153409656083 40487 e) 153410064383 64613 e)) 154187930111 6143 (n (n (n e 154214596607 124529 e) 154590506471 393103 (n e 154599727103 40847 e)) 154617606047 392113 (n (n e 156730170391 16139 e) 156737596831 331691 e))) 157665918847 9377 (n (n (n (n e 157981605311 11213 e) 157981605503 322249 (n e 158548754173 110023 e)) 158868781457 163637 (n (n e 158912574871 6607 e) 158913789877 198571 e)) 159708818431 9007 (n (n (n e 160681189327 126173 e) 164158916413 9173 (n e 164584574591 14563 e)) 164587609337 43271 (n (n e 164587634663 6967 e) 165691686911 133187 e)))) 165891843671 151849 (n (n (n (n (n e 167502434207 47431 e) 167503395071 5659 (n e 168522008063 23561 e)) 171329518487 204361 (n (n e 172186069871 66883 e) 175882199231 22679 e)) 177380400767 196687 (n (n (n e 178778012927 19423 e) 183321276871 11119 (n e 184649676097 99089 e)) 189220933487 114467 (n (n e 191788744703 222461 e) 191812304863 272287 e))) 193287089663 20921 (n (n (n (n e 197014471711 28961 e) 198534476561 64717 (n e 201264714271 28547 e)) 204522653183 213407 (n (n e 204547817471 7559 e) 206108245997 134341 e)) 206124867583 223211 (n (n (n e 206133264383 13103 e) 206139604991 45667 e) 207225863807 13009 (n (n e 207564569087 14759 e) 207762157073 69539 e)))))) 207762649727 70051 (n (n (n (n (n (n (n e 207762751487 51899 e) 211373459893 16693 (n e 213461990431 21821 e)) 215551968763 398759 (n (n e 217835372543 105143 e) 219928264691 138799 e)) 221189128183 304961 (n (n (n e 221660577773 7727 e) 222891444623 26227 (n e 222918868883 9311 e)) 224494685791 44843 (n (n e 225174372223 20333 e) 227817163537 7333 e))) 229581419797 76949 (n (n (n (n e 230292455423 16349 e) 233299769081 35491 (n e 235095255587 15149 e)) 235119857663 37441 (n (n e 236498804543 12889 e) 236498829311 81817 e)) 236498878271 6661 (n (n (n e 236498878463 47417 e) 236498952191 438833 (n e 237705734143 42293 e)) 237823131263 48781 (n (n e 238341359603 8419 e) 238370684413 52069 e)))) 239805136121 89603 (n (n (n (n (n e 239805136127 70163 e) 248468471807 219757 (n e 260178783611 14767 e)) 262644882943 72221 (n (n e 264761114623 15731 e) 274810994663 7681 e)) 274860736511 176903 (n (n (n e 274982967551 13613 e) 276941248511 36583 (n e 276975058847 221807 e)) 276980301823 58271 (n (n e 295495285817 354643 e) 295546855727 44809 e))) 295580145823 35023 (n (n (n (n e 297171091453 128291 e) 302792883923 33403 (n e 302792884223 142897 e)) 302794801151 181763 (n (n e 308431456511 281767 e) 309199503407 30469 e)) 313475193631 32423 (n (n (n e 313531715437 7949 e) 317788479487 15131 e) 317958422527 11071 (n (n e 320192985641 50549 e) 320192985647 18401 e))))) 322617028991 8219 (n (n (n (n (n (n e 323330506313 364337 e) 329175220223 10867 (n e 331290347911 197341 e)) 331786217471 35677 (n (n e 335006789951 10853 e) 338914423487 5647 e)) 339053862863 15991 (n (n (n e 339736287767 150967 e) 344372139743 55541 (n e 354760802303 4549 e)) 378441867263 11257 (n (n e 382104195491 16097 e) 386537121023 14369 e))) 390981554077 406037 (n (n (n (n e 393523370263 113089 e) 394014770047 38047 (n e 397069707263 468463 e)) 397093380503 225217 (n (n e 397141671911 300851 e) 403653001207 8807 e)) 403723845631 494341 (n (n (n e 410723022847 236507 e) 412313603711 5011 e) 412316073853 4903 (n (n e 414380390447 449921 e) 415474583063 8539 e)))) 435670745063 13709 (n (n (n (n (n e 438925524991 16693 e) 442378268677 13291 (n e 442381631281 303469 e)) 443239968767 14341 (n (n e 443270773247 9967 e) 443282608127 8707 e)) 446854072351 162709 (n (n (n e 471903538367 9623 e) 472997756927 41453 (n e 472997904377 30773 e)) 476682719231 222029 (n (n e 476707684351 148303 e) 476740308991 224131 e))) 480223684607 232549 (n (n (n (n e 480261437951 12041 e) 485892605567 177929 (n e 492613392223 194101 e)) 497676582527 4871 (n (n e 501202530623 4729 e) 509410801663 12437 e)) 511417853951 85223 (n (n (n e 512553867647 41453 e) 529453774021 9349 e) 545360953471 109537 (n (n e 549655150591 18719 e) 549751611391 18583 e))))))) 553505521663 6121 (n (n (n (n (n (n (n (n e 553959547051 370571 e) 554049195773 81041 (n e 554050781183 169913 e)) 566935682303 319483 (n (n e 570868213217 412987 e) 580889739103 40357 e)) 590289567743 475081 (n (n (n e 591044542457 477721 e) 591090205847 13171 (n e 592302833663 239753 e)) 592596941567 6571 (n (n e 594342313777 173431 e) 594449266687 8233 e))) 595644040703 472751 (n (n (n (n e 616864272383 185723 e) 618475290623 786431 (n e 627063431167 18041 e)) 634195530271 72953 (n (n e 635576655871 56671 e) 635653340887 25469 e)) 640503250943 447817 (n (n (n e 645182919587 670577 e) 645234057983 4441 (n e 658307808083 5953 e)) 662766747647 209717 (n (n e 663522115583 417283 e) 663567384551 414269 e)))) 670013579903 9103 (n (n (n (n (n e 678095927141 6869 e) 713117202431 17737 (n e 756883734527 10859 e)) 761111642111 23831 (n (n e 767153469857 22381 e) 767249347453 220673 e)) 788120274463 49739 (n (n (n e 789637695487 70901 e) 790267741183 357611 (n e 794283737087 32771 e)) 824433451007 352949 (n (n e 824499494911 292661 e) 830940905471 775811 e))) 884601257983 12959 (n (n (n (n e 884694466687 95189 e) 886565240831 194263 (n e 891673900031 139907 e)) 900168351743 872257 (n (n e 911268654151 5737 e) 921113198591 18947 e)) 921168064703 4987 (n (n (n e 933198987263 919253 e) 933199076351 36541 e) 945995317247 35153 (n (n e 945995513087 8543 e) 945995513807 57493 e))))) 951292428287 24133 (n (n (n (n (n (n e 951293313023 39541 e) 953364983807 5011 (n e 953365438463 470417 e)) 953480008703 9433 (n (n e 960522875903 23857 e) 971785211087 287747 e)) 995196655967 685939 (n (n (n e 1058954805247 186859 e) 1099301914111 19427 (n e 1108101561851 22027 e)) 1133871364607 646669 (n (n e 1182189748127 11437 e) 1188684357373 97613 e))) 1192685473157 56611 (n (n (n (n e 1261606991641 13381 e) 1261838040823 727241 (n e 1270997009707 6247 e)) 1281009647171 42187 (n (n e 1326982668287 24083 e) 1327033790231 724099 e)) 1576059080191 106397 (n (n (n e 1642942398463 704303 e) 1644967768063 5171 e) 1648962306623 587677 (n (n e 1649053532921 6133 e) 1649064542207 8713 e)))) 1649264197631 32839 (n (n (n (n (n e 1661869131017 107441 e) 1767374622721 95723 (n e 1769300444167 13177 e)) 1769526493183 805061 (n (n e 1773130432511 1055981 e) 1783026536063 1075231 e)) 1842226397183 584053 (n (n (n e 1842238967423 59921 e) 1866157054571 342239 (n e 1881195675647 52457 e)) 1891708641343 211663 (n (n e 1892057612287 378823 e) 1902585047807 546863 e))) 1906829164543 553193 (n (n (n (n e 1921045757951 6857 e) 2018356625407 90703 (n e 2045596297951 38377 e)) 2045998260223 70667 (n (n e 2198740140823 24169 e) 2199006478303 26627 e)) 2199023255551 13367 (n (n (n e 2215800470783 99103 e) 2216136015871 93103 e) 2415176571263 46703 (n (n e 2454554496773 50723 e) 2467006832831 134089 e)))))) 2562005673797 11083 (n (n (n (n (n (n (n e 2562013000697 7901 e) 2562019294343 7417 (n e 2654269612067 618287 e)) 2654284568063 100183 (n (n e 2681124434111 19949 e) 2831742690383 93901 e)) 2859720020543 13001 (n (n (n e 2909418624127 31387 e) 3068613879431 61057 (n e 3092296968191 9463 e)) 3152481097951 544171 (n (n e 3158948446207 33721 e) 3161056157761 747463 e))) 3298129084391 57557 (n (n (n (n e 3298132230143 4507 e) 3298534883327 144899 (n e 3323757282311 28573 e)) 3324177869591 26821 (n (n e 3370274250751 76283 e) 3416017334263 40801 e)) 3440975571133 1306667 (n (n (n e 3532513920863 626117 e) 3538777866751 1431413 (n e 3644765620031 28477 e)) 3785514122471 1065319 (n (n e 4059262091263 102533 e) 4091216981503 16453 e)))) 4091493220351 11047 (n (n (n (n (n e 4106578569503 8297 e) 4246905823231 597781 (n e 4364127936191 10369 e)) 4398012891133 4421 (n (n e 4431600941567 1029521 e) 4728356339711 579239 e)) 4729282333183 67189 (n (n (n e 4729295863807 317771 e) 4754737429501 6257 (n e 4947171603431 585737 e)) 5045367941377 5813 (n (n e 5307498580217 13711 e) 5308176924671 35977 e))) 5392753063211 33721 (n (n (n (n e 5675125924031 1940699 e) 6088881523253 297641 (n e 6089846115503 19417 e)) 6136837177343 5443 (n (n e 6137994779647 177091 e) 6595996024831 1457891 e)) 6596258168777 5843 (n (n (n e 6597019435007 4217 e) 6597050892287 8971 e) 6830783693311 6577 (n (n e 8118508697671 1074299 e) 8182385191807 192601 e))))) 8213157139007 733687 (n (n (n (n (n (n e 8471325450751 7069 e) 8796023816191 20333 (n e 8864812498847 927403 e)) 9660706285037 152147 (n (n e 9893975165951 40519 e) 10221364379647 72313 e)) 10246175539871 191627 (n (n (n e 10248052002791 4817 e) 12634203127807 7547 (n e 13157369775103 723263 e)) 13194038673407 1539691 (n (n e 14044809396223 118163 e) 14114237088961 12853 e))) 14183967450623 471187 (n (n (n (n e 14185289288783 99223 e) 14264215530671 5113 (n e 15136103824133 36677 e)) 15142060130303 20231 (n (n e 17589832533073 958289 e) 18765628430567 147583 e)) 18767211921407 98123 (n (n (n e 18911698292351 10069 e) 18953636450303 61583 e) 18953690677247 5717 (n (n e 19634093362271 697729 e) 19715431759871 405577 e)))) 21699069668543 18793 (n (n (n (n (n e 23636613791743 13997 e) 24545107185023 9157 (n e 25414145736703 34231 e)) 26385819111923 4549 (n (n e 26388021117323 807707 e) 28367934901247 15661 e)) 30272265388031 27763 (n (n (n e 30441360801407 56113 e) 35177929637887 559201 (n e 35179873706503 99793 e)) 35184095264767 31013 (n (n e 38757734547017 59113 e) 38757734547023 1158887 e))) 50536812511231 857431 (n (n (n (n e 51676979396023 1591237 e) 52767966101503 225263 (n e 52767968174083 195479 e)) 52776407138303 5832719 (n (n e 52776558108671 2715617 e) 53187264380927 14321 e)) 56179076854807 22921 (n (n (n e 58951646957471 1639159 e) 70359885807487 7129 e) 70368188432383 73523 (n (n e 70909841375231 5501 e) 161452115099647 32299 e))))))))))

theorem T_ok : Tr.ok T = true := by decide +kernel

def k0 : Cut := ⟨5, []⟩
def k2 : Cut := ⟨17, [13, 11, 7, 5]⟩
def k3 : Cut := ⟨33, [19, 17, 13, 11, 7, 5]⟩
def k287 : Cut := ⟨4097, [541, 271, 43, 37, 19, 17, 13, 11, 7, 5]⟩
def k1104 : Cut := ⟨65, [37, 19, 17, 13, 11, 7, 5]⟩
def k1105 : Cut := ⟨129, [73, 67, 37, 19, 17, 13, 11, 7, 5]⟩
def k1599 : Cut := ⟨129, [103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k1609 : Cut := ⟨131073, [69247, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k2128 : Cut := ⟨131073, [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k2248 : Cut := ⟨262145, [149503, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k2481 : Cut := ⟨262145, [262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k2532 : Cut := ⟨33554433, [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k2823 : Cut := ⟨1073741825, [1073733343, 33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k3161 : Cut := ⟨8388609, [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k4081 : Cut := ⟨262145, [262111, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k5125 : Cut := ⟨16385, [16381, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k5732 : Cut := ⟨131073, [131071, 69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5]⟩
def k6824 : Cut := ⟨129, [127, 103, 67, 43, 19, 17, 13, 11, 7, 5]⟩
def k6830 : Cut := ⟨8193, [5503, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5]⟩
def k7648 : Cut := ⟨131073, [34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5]⟩
def k8340 : Cut := ⟨1025, [823, 151, 103, 67, 43, 19, 17, 13, 11, 7, 5]⟩
def k9398 : Cut := ⟨33, [23, 19, 13, 11, 7, 5]⟩
def k9399 : Cut := ⟨65, [43, 37, 23, 19, 13, 11, 7, 5]⟩
def k9400 : Cut := ⟨129, [73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k9410 : Cut := ⟨131073, [131071, 8191, 1471, 1117, 191, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k10365 : Cut := ⟨513, [367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k10907 : Cut := ⟨8193, [8191, 367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k11738 : Cut := ⟨513, [383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k12225 : Cut := ⟨8193, [8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k12396 : Cut := ⟨131073, [76231, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k12779 : Cut := ⟨131073, [131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k12981 : Cut := ⟨1048577, [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k12985 : Cut := ⟨16777217, [16777183, 4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k14192 : Cut := ⟨131073, [131071, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k14649 : Cut := ⟨16385, [16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k14805 : Cut := ⟨16777217, [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k16211 : Cut := ⟨4097, [1663, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k16867 : Cut := ⟨2049, [1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k16869 : Cut := ⟨8193, [8191, 7591, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k17512 : Cut := ⟨8193, [8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k17961 : Cut := ⟨16385, [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k17964 : Cut := ⟨131073, [131071, 97927, 16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k18788 : Cut := ⟨16385, [12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k18789 : Cut := ⟨32769, [30367, 24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k19849 : Cut := ⟨16385, [12241, 11743, 9343, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k20746 : Cut := ⟨8193, [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k20747 : Cut := ⟨16385, [12241, 11743, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k21187 : Cut := ⟨16385, [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k21252 : Cut := ⟨131073, [131071, 97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k22639 : Cut := ⟨8193, [8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k22852 : Cut := ⟨32769, [12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k23544 : Cut := ⟨8193, [8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k23545 : Cut := ⟨16385, [16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k23625 : Cut := ⟨4194305, [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k23891 : Cut := ⟨16777217, [16777183, 16158367, 6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k25925 : Cut := ⟨513, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k26507 : Cut := ⟨4097, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k26999 : Cut := ⟨8193, [7621, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k27651 : Cut := ⟨8193, [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k27655 : Cut := ⟨131073, [79103, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k28100 : Cut := ⟨131073, [91463, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k28540 : Cut := ⟨131073, [131071, 108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k29114 : Cut := ⟨131073, [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k29523 : Cut := ⟨262145, [210943, 108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k30008 : Cut := ⟨262145, [262111, 108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k30526 : Cut := ⟨131073, [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k30987 : Cut := ⟨524289, [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k31833 : Cut := ⟨262145, [262111, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k32503 : Cut := ⟨131073, [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k32504 : Cut := ⟨262145, [132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k32611 : Cut := ⟨1048577, [1048573, 524287, 132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k33416 : Cut := ⟨262145, [162947, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k33855 : Cut := ⟨262145, [182927, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k34202 : Cut := ⟨262145, [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k34682 : Cut := ⟨524289, [524287, 195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k35223 : Cut := ⟨262145, [196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k35697 : Cut := ⟨1048577, [1048573, 524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k36374 : Cut := ⟨262145, [262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k36584 : Cut := ⟨524289, [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k36819 : Cut := ⟨16777217, [16777183, 524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k36870 : Cut := ⟨33554433, [19396213, 16777183, 524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k37892 : Cut := ⟨262145, [210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k37917 : Cut := ⟨524289, [524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k38080 : Cut := ⟨1048577, [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k38244 : Cut := ⟨4194305, [4194271, 1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k38980 : Cut := ⟨524289, [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k39263 : Cut := ⟨524289, [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k39395 : Cut := ⟨2097153, [2096893, 1048447, 524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k40256 : Cut := ⟨524289, [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k40416 : Cut := ⟨1048577, [1048573, 1048447, 786431, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k40553 : Cut := ⟨1048577, [1048447, 786431, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k40889 : Cut := ⟨1048577, [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k41161 : Cut := ⟨2097153, [2096893, 1397761, 1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k41533 : Cut := ⟨1048577, [1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k41975 : Cut := ⟨262145, [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k41976 : Cut := ⟨524289, [407221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k42165 : Cut := ⟨524289, [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k42502 : Cut := ⟨4194305, [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k43127 : Cut := ⟨524289, [524287, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k43660 : Cut := ⟨524289, [524287, 524221, 407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k43987 : Cut := ⟨524289, [524287, 407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k44699 : Cut := ⟨524289, [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k44937 : Cut := ⟨1048577, [1048573, 786431, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k45205 : Cut := ⟨1048577, [786431, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k45536 : Cut := ⟨1048577, [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k45537 : Cut := ⟨2097153, [1397761, 1209631, 1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k46659 : Cut := ⟨524289, [524287, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k47139 : Cut := ⟨262145, [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k47140 : Cut := ⟨524289, [524287, 407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k47209 : Cut := ⟨1048577, [1048573, 786431, 745741, 524287, 407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k47998 : Cut := ⟨524289, [524287, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k48603 : Cut := ⟨524289, [524287, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k48847 : Cut := ⟨131073, [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k48885 : Cut := ⟨262145, [210943, 132071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k49002 : Cut := ⟨262145, [262111, 132071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k49095 : Cut := ⟨262145, [132071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k49665 : Cut := ⟨262145, [262111, 195071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k49787 : Cut := ⟨262145, [210943, 196583, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k49958 : Cut := ⟨262145, [262111, 210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k50490 : Cut := ⟨262145, [210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k50883 : Cut := ⟨262145, [262111, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k51267 : Cut := ⟨262145, [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k51469 : Cut := ⟨8193, [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k51721 : Cut := ⟨16385, [11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k51918 : Cut := ⟨32769, [11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k52248 : Cut := ⟨131073, [131071, 75181, 37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k53543 : Cut := ⟨8193, [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k53547 : Cut := ⟨131073, [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k53674 : Cut := ⟨1048577, [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k53964 : Cut := ⟨16777217, [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k54320 : Cut := ⟨1048577, [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k54370 : Cut := ⟨33554433, [25161727, 1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k55063 : Cut := ⟨2097153, [1209631, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k55472 : Cut := ⟨2097153, [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k55779 : Cut := ⟨4194305, [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k56539 : Cut := ⟨524289, [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k57104 : Cut := ⟨262145, [262111, 210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k57696 : Cut := ⟨262145, [262111, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k58194 : Cut := ⟨65537, [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k58657 : Cut := ⟨8193, [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k58765 : Cut := ⟨524289, [524287, 131071, 24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k59659 : Cut := ⟨16385, [13183, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k60051 : Cut := ⟨8193, [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k60053 : Cut := ⟨32769, [26161, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k60716 : Cut := ⟨65537, [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k61088 : Cut := ⟨262145, [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k61635 : Cut := ⟨131073, [131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k61636 : Cut := ⟨262145, [262111, 210943, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k62257 : Cut := ⟨262145, [262111, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k63121 : Cut := ⟨8193, [7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k63481 : Cut := ⟨8193, [8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k63558 : Cut := ⟨524289, [524287, 15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k64332 : Cut := ⟨8388609, [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k65009 : Cut := ⟨33554433, [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k65350 : Cut := ⟨131073, [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k65483 : Cut := ⟨262145, [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k66887 : Cut := ⟨8193, [7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k67182 : Cut := ⟨8193, [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k67183 : Cut := ⟨16385, [13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k67214 : Cut := ⟨524289, [524287, 131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k67402 : Cut := ⟨1048577, [524287, 131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k68316 : Cut := ⟨16385, [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k68489 : Cut := ⟨131073, [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k69021 : Cut := ⟨262145, [262111, 131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k69816 : Cut := ⟨16385, [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k69819 : Cut := ⟨131073, [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k70596 : Cut := ⟨262145, [210943, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k71147 : Cut := ⟨262145, [262111, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k72029 : Cut := ⟨16385, [13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k72473 : Cut := ⟨262145, [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k72701 : Cut := ⟨524289, [524287, 524221, 504991, 262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k73058 : Cut := ⟨524289, [524287, 524221, 262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k73774 : Cut := ⟨262145, [131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k74340 : Cut := ⟨16385, [16381, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k74740 : Cut := ⟨16385, [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k74770 : Cut := ⟨524289, [524287, 131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k75475 : Cut := ⟨262145, [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k76299 : Cut := ⟨65537, [39551, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k76811 : Cut := ⟨65537, [53147, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k77510 : Cut := ⟨65537, [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k77511 : Cut := ⟨131073, [131071, 66047, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k78300 : Cut := ⟨131073, [131071, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k78698 : Cut := ⟨16385, [11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k78702 : Cut := ⟨262145, [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k78830 : Cut := ⟨4194305, [4194271, 524287, 262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k79825 : Cut := ⟨16385, [16381, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k80198 : Cut := ⟨16385, [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k80200 : Cut := ⟨65537, [33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k80201 : Cut := ⟨131073, [131071, 33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k80830 : Cut := ⟨65537, [37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k81023 : Cut := ⟨524289, [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k81241 : Cut := ⟨1048577, [1048447, 786431, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k81540 : Cut := ⟨1048577, [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k81541 : Cut := ⟨2097153, [2096893, 1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k82281 : Cut := ⟨1048577, [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k83140 : Cut := ⟨65537, [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k83489 : Cut := ⟨16385, [14207, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k83882 : Cut := ⟨16385, [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k84147 : Cut := ⟨32769, [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k84284 : Cut := ⟨65537, [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k84349 : Cut := ⟨131073, [131071, 70457, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k84698 : Cut := ⟨131073, [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k85115 : Cut := ⟨262145, [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k85455 : Cut := ⟨524289, [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k85611 : Cut := ⟨1048577, [566911, 563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k87090 : Cut := ⟨16385, [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k87514 : Cut := ⟨16385, [16381, 13183, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k87972 : Cut := ⟨16385, [16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k88081 : Cut := ⟨524289, [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k88421 : Cut := ⟨1048577, [1048573, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k89580 : Cut := ⟨8193, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k90325 : Cut := ⟨513, [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k90902 : Cut := ⟨4097, [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k91016 : Cut := ⟨16385, [9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k91190 : Cut := ⟨131073, [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k91191 : Cut := ⟨262145, [210943, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k91601 : Cut := ⟨524289, [524287, 262111, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k92455 : Cut := ⟨131073, [131071, 98047, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k93087 : Cut := ⟨131073, [131071, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k93380 : Cut := ⟨65537, [37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k93381 : Cut := ⟨131073, [94207, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k93774 : Cut := ⟨131073, [131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k93775 : Cut := ⟨262145, [262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k94056 : Cut := ⟨2097153, [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k94357 : Cut := ⟨4194305, [2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k94359 : Cut := ⟨16777217, [9623161, 4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k95279 : Cut := ⟨524289, [524287, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k96467 : Cut := ⟨16385, [16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k96470 : Cut := ⟨131073, [94207, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k97266 : Cut := ⟨131073, [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k97268 : Cut := ⟨524289, [524287, 281887, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k97690 : Cut := ⟨524289, [524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k97693 : Cut := ⟨4194305, [4194271, 1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k98657 : Cut := ⟨1048577, [524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k99617 : Cut := ⟨65537, [37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k99623 : Cut := ⟨4194305, [2405791, 524287, 131071, 98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k100697 : Cut := ⟨8193, [5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k100869 : Cut := ⟨131073, [131071, 18793, 13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k101621 : Cut := ⟨8193, [8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k101644 : Cut := ⟨16385, [15823, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k102313 : Cut := ⟨16385, [16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k102379 : Cut := ⟨2097153, [1568767, 524287, 150343, 131071, 18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k103085 : Cut := ⟨16385, [16381, 15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k103498 : Cut := ⟨131073, [131071, 126583, 18793, 16381, 15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104374 : Cut := ⟨513, [127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104375 : Cut := ⟨1025, [617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104400 : Cut := ⟨4097, [2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104401 : Cut := ⟨8193, [8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104406 : Cut := ⟨262145, [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k104467 : Cut := ⟨524289, [524221, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k105010 : Cut := ⟨2097153, [1696951, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k105313 : Cut := ⟨4194305, [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k105749 : Cut := ⟨8388609, [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k105750 : Cut := ⟨16777217, [16777183, 12050431, 11184127, 10102783, 4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k106910 : Cut := ⟨524289, [524287, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k107813 : Cut := ⟨4194305, [4194271, 1048573, 524287, 131071, 16381, 12721, 8191, 6361, 3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k108832 : Cut := ⟨1025, [823, 761, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k109733 : Cut := ⟨1025, [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k109734 : Cut := ⟨2049, [1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k110079 : Cut := ⟨131073, [131071, 65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k110487 : Cut := ⟨131073, [131071, 75181, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k111229 : Cut := ⟨2049, [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k111720 : Cut := ⟨8193, [8191, 6091, 5503, 1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k112986 : Cut := ⟨129, [103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def k113799 : Cut := ⟨129, [127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k113803 : Cut := ⟨2049, [1033, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k114188 : Cut := ⟨2049, [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k114693 : Cut := ⟨8193, [8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k114694 : Cut := ⟨16385, [9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k114700 : Cut := ⟨1048577, [1048573, 770047, 524287, 524221, 262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k115462 : Cut := ⟨32769, [18301, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k115867 : Cut := ⟨524289, [524287, 131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k116692 : Cut := ⟨16385, [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k116695 : Cut := ⟨131073, [131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k117032 : Cut := ⟨262145, [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k117509 : Cut := ⟨524289, [524287, 262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k119038 : Cut := ⟨4097, [2287, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k119629 : Cut := ⟨4097, [3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k119631 : Cut := ⟨16385, [9343, 8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k120798 : Cut := ⟨129, [127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k121043 : Cut := ⟨1025, [751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k121283 : Cut := ⟨4097, [1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k121288 : Cut := ⟨131073, [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k121703 : Cut := ⟨262145, [262111, 131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩
def k123456 : Cut := ⟨129, [127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k123466 : Cut := ⟨131073, [131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k123474 : Cut := ⟨33554433, [17137663, 4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k124405 : Cut := ⟨16385, [8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k124406 : Cut := ⟨32769, [18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k124772 : Cut := ⟨262145, [262111, 131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k125789 : Cut := ⟨262145, [131071, 52321, 26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k126439 : Cut := ⟨65537, [26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k126902 : Cut := ⟨8193, [523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩
def k127904 : Cut := ⟨65, [47, 43, 23, 19, 13, 11, 7, 5]⟩
def k127908 : Cut := ⟨1025, [751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k128080 : Cut := ⟨8193, [8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k128098 : Cut := ⟨1048577, [1048447, 524287, 131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k128866 : Cut := ⟨131073, [26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k129495 : Cut := ⟨8193, [6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k129964 : Cut := ⟨8193, [8191, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k130407 : Cut := ⟨8193, [8191, 6007, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k130505 : Cut := ⟨16385, [15823, 9661, 8191, 6007, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k131431 : Cut := ⟨2049, [1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k131758 : Cut := ⟨262145, [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k132176 : Cut := ⟨4097, [2161, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k132980 : Cut := ⟨257, [127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k132982 : Cut := ⟨1025, [823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k133131 : Cut := ⟨16385, [8191, 5503, 823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩
def k133135 : Cut := ⟨262145, [262111, 190753, 155383, 131071, 19423, 8191, 5503, 823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5]⟩

def c133135 : checkCut T 1000000 k133135 [] = true := by decide +kernel
theorem g133135 : Good k133135 :=
  checkCut_sound T T_ok 1000000 k133135 [] c133135 ag_nil
def c133131 : checkCut T 1000000 k133131 [k133135] = true := by decide +kernel
theorem g133131 : Good k133131 :=
  checkCut_sound T T_ok 1000000 k133131 [k133135] c133131 (ag_cons g133135 ag_nil)
def c132982 : checkCut T 1000000 k132982 [k133131] = true := by decide +kernel
theorem g132982 : Good k132982 :=
  checkCut_sound T T_ok 1000000 k132982 [k133131] c132982 (ag_cons g133131 ag_nil)
def c132980 : checkCut T 1000000 k132980 [k132982] = true := by decide +kernel
theorem g132980 : Good k132980 :=
  checkCut_sound T T_ok 1000000 k132980 [k132982] c132980 (ag_cons g132982 ag_nil)
def c132176 : checkCut T 1000000 k132176 [] = true := by decide +kernel
theorem g132176 : Good k132176 :=
  checkCut_sound T T_ok 1000000 k132176 [] c132176 ag_nil
def c131758 : checkCut T 1000000 k131758 [] = true := by decide +kernel
theorem g131758 : Good k131758 :=
  checkCut_sound T T_ok 1000000 k131758 [] c131758 ag_nil
def c131431 : checkCut T 1000000 k131431 [k131758] = true := by decide +kernel
theorem g131431 : Good k131431 :=
  checkCut_sound T T_ok 1000000 k131431 [k131758] c131431 (ag_cons g131758 ag_nil)
def c130505 : checkCut T 1000000 k130505 [] = true := by decide +kernel
theorem g130505 : Good k130505 :=
  checkCut_sound T T_ok 1000000 k130505 [] c130505 ag_nil
def c130407 : checkCut T 1000000 k130407 [k130505] = true := by decide +kernel
theorem g130407 : Good k130407 :=
  checkCut_sound T T_ok 1000000 k130407 [k130505] c130407 (ag_cons g130505 ag_nil)
def c129964 : checkCut T 1000000 k129964 [] = true := by decide +kernel
theorem g129964 : Good k129964 :=
  checkCut_sound T T_ok 1000000 k129964 [] c129964 ag_nil
def c129495 : checkCut T 1000000 k129495 [] = true := by decide +kernel
theorem g129495 : Good k129495 :=
  checkCut_sound T T_ok 1000000 k129495 [] c129495 ag_nil
def c128866 : checkCut T 1000000 k128866 [] = true := by decide +kernel
theorem g128866 : Good k128866 :=
  checkCut_sound T T_ok 1000000 k128866 [] c128866 ag_nil
def c128098 : checkCut T 1000000 k128098 [] = true := by decide +kernel
theorem g128098 : Good k128098 :=
  checkCut_sound T T_ok 1000000 k128098 [] c128098 ag_nil
def c128080 : checkCut T 1000000 k128080 [k128098, k128866] = true := by decide +kernel
theorem g128080 : Good k128080 :=
  checkCut_sound T T_ok 1000000 k128080 [k128098, k128866] c128080 (ag_cons g128098 (ag_cons g128866 ag_nil))
def c127908 : checkCut T 1000000 k127908 [k128080, k129495, k129964, k130407] = true := by decide +kernel
theorem g127908 : Good k127908 :=
  checkCut_sound T T_ok 1000000 k127908 [k128080, k129495, k129964, k130407] c127908 (ag_cons g128080 (ag_cons g129495 (ag_cons g129964 (ag_cons g130407 ag_nil))))
def c127904 : checkCut T 1000000 k127904 [k127908, k131431, k132176, k132980] = true := by decide +kernel
theorem g127904 : Good k127904 :=
  checkCut_sound T T_ok 1000000 k127904 [k127908, k131431, k132176, k132980] c127904 (ag_cons g127908 (ag_cons g131431 (ag_cons g132176 (ag_cons g132980 ag_nil))))
def c126902 : checkCut T 1000000 k126902 [] = true := by decide +kernel
theorem g126902 : Good k126902 :=
  checkCut_sound T T_ok 1000000 k126902 [] c126902 ag_nil
def c126439 : checkCut T 1000000 k126439 [] = true := by decide +kernel
theorem g126439 : Good k126439 :=
  checkCut_sound T T_ok 1000000 k126439 [] c126439 ag_nil
def c125789 : checkCut T 1000000 k125789 [] = true := by decide +kernel
theorem g125789 : Good k125789 :=
  checkCut_sound T T_ok 1000000 k125789 [] c125789 ag_nil
def c124772 : checkCut T 1000000 k124772 [] = true := by decide +kernel
theorem g124772 : Good k124772 :=
  checkCut_sound T T_ok 1000000 k124772 [] c124772 ag_nil
def c124406 : checkCut T 1000000 k124406 [k124772] = true := by decide +kernel
theorem g124406 : Good k124406 :=
  checkCut_sound T T_ok 1000000 k124406 [k124772] c124406 (ag_cons g124772 ag_nil)
def c124405 : checkCut T 1000000 k124405 [k124406, k125789, k126439] = true := by decide +kernel
theorem g124405 : Good k124405 :=
  checkCut_sound T T_ok 1000000 k124405 [k124406, k125789, k126439] c124405 (ag_cons g124406 (ag_cons g125789 (ag_cons g126439 ag_nil)))
def c123474 : checkCut T 1000000 k123474 [] = true := by decide +kernel
theorem g123474 : Good k123474 :=
  checkCut_sound T T_ok 1000000 k123474 [] c123474 ag_nil
def c123466 : checkCut T 1000000 k123466 [k123474] = true := by decide +kernel
theorem g123466 : Good k123466 :=
  checkCut_sound T T_ok 1000000 k123466 [k123474] c123466 (ag_cons g123474 ag_nil)
def c123456 : checkCut T 1000000 k123456 [k123466, k124405, k126902] = true := by decide +kernel
theorem g123456 : Good k123456 :=
  checkCut_sound T T_ok 1000000 k123456 [k123466, k124405, k126902] c123456 (ag_cons g123466 (ag_cons g124405 (ag_cons g126902 ag_nil)))
def c121703 : checkCut T 1000000 k121703 [] = true := by decide +kernel
theorem g121703 : Good k121703 :=
  checkCut_sound T T_ok 1000000 k121703 [] c121703 ag_nil
def c121288 : checkCut T 1000000 k121288 [k121703] = true := by decide +kernel
theorem g121288 : Good k121288 :=
  checkCut_sound T T_ok 1000000 k121288 [k121703] c121288 (ag_cons g121703 ag_nil)
def c121283 : checkCut T 1000000 k121283 [k121288] = true := by decide +kernel
theorem g121283 : Good k121283 :=
  checkCut_sound T T_ok 1000000 k121283 [k121288] c121283 (ag_cons g121288 ag_nil)
def c121043 : checkCut T 1000000 k121043 [k121283] = true := by decide +kernel
theorem g121043 : Good k121043 :=
  checkCut_sound T T_ok 1000000 k121043 [k121283] c121043 (ag_cons g121283 ag_nil)
def c120798 : checkCut T 1000000 k120798 [k121043] = true := by decide +kernel
theorem g120798 : Good k120798 :=
  checkCut_sound T T_ok 1000000 k120798 [k121043] c120798 (ag_cons g121043 ag_nil)
def c119631 : checkCut T 1000000 k119631 [] = true := by decide +kernel
theorem g119631 : Good k119631 :=
  checkCut_sound T T_ok 1000000 k119631 [] c119631 ag_nil
def c119629 : checkCut T 1000000 k119629 [k119631] = true := by decide +kernel
theorem g119629 : Good k119629 :=
  checkCut_sound T T_ok 1000000 k119629 [k119631] c119629 (ag_cons g119631 ag_nil)
def c119038 : checkCut T 1000000 k119038 [] = true := by decide +kernel
theorem g119038 : Good k119038 :=
  checkCut_sound T T_ok 1000000 k119038 [] c119038 ag_nil
def c117509 : checkCut T 1000000 k117509 [] = true := by decide +kernel
theorem g117509 : Good k117509 :=
  checkCut_sound T T_ok 1000000 k117509 [] c117509 ag_nil
def c117032 : checkCut T 1000000 k117032 [k117509] = true := by decide +kernel
theorem g117032 : Good k117032 :=
  checkCut_sound T T_ok 1000000 k117032 [k117509] c117032 (ag_cons g117509 ag_nil)
def c116695 : checkCut T 1000000 k116695 [k117032] = true := by decide +kernel
theorem g116695 : Good k116695 :=
  checkCut_sound T T_ok 1000000 k116695 [k117032] c116695 (ag_cons g117032 ag_nil)
def c116692 : checkCut T 1000000 k116692 [k116695] = true := by decide +kernel
theorem g116692 : Good k116692 :=
  checkCut_sound T T_ok 1000000 k116692 [k116695] c116692 (ag_cons g116695 ag_nil)
def c115867 : checkCut T 1000000 k115867 [] = true := by decide +kernel
theorem g115867 : Good k115867 :=
  checkCut_sound T T_ok 1000000 k115867 [] c115867 ag_nil
def c115462 : checkCut T 1000000 k115462 [] = true := by decide +kernel
theorem g115462 : Good k115462 :=
  checkCut_sound T T_ok 1000000 k115462 [] c115462 ag_nil
def c114700 : checkCut T 1000000 k114700 [] = true := by decide +kernel
theorem g114700 : Good k114700 :=
  checkCut_sound T T_ok 1000000 k114700 [] c114700 ag_nil
def c114694 : checkCut T 1000000 k114694 [k114700] = true := by decide +kernel
theorem g114694 : Good k114694 :=
  checkCut_sound T T_ok 1000000 k114694 [k114700] c114694 (ag_cons g114700 ag_nil)
def c114693 : checkCut T 1000000 k114693 [k114694, k115462, k115867, k116692] = true := by decide +kernel
theorem g114693 : Good k114693 :=
  checkCut_sound T T_ok 1000000 k114693 [k114694, k115462, k115867, k116692] c114693 (ag_cons g114694 (ag_cons g115462 (ag_cons g115867 (ag_cons g116692 ag_nil))))
def c114188 : checkCut T 1000000 k114188 [k114693] = true := by decide +kernel
theorem g114188 : Good k114188 :=
  checkCut_sound T T_ok 1000000 k114188 [k114693] c114188 (ag_cons g114693 ag_nil)
def c113803 : checkCut T 1000000 k113803 [] = true := by decide +kernel
theorem g113803 : Good k113803 :=
  checkCut_sound T T_ok 1000000 k113803 [] c113803 ag_nil
def c113799 : checkCut T 1000000 k113799 [k113803, k114188, k119038, k119629] = true := by decide +kernel
theorem g113799 : Good k113799 :=
  checkCut_sound T T_ok 1000000 k113799 [k113803, k114188, k119038, k119629] c113799 (ag_cons g113803 (ag_cons g114188 (ag_cons g119038 (ag_cons g119629 ag_nil))))
def c112986 : checkCut T 1000000 k112986 [] = true := by decide +kernel
theorem g112986 : Good k112986 :=
  checkCut_sound T T_ok 1000000 k112986 [] c112986 ag_nil
def c111720 : checkCut T 1000000 k111720 [] = true := by decide +kernel
theorem g111720 : Good k111720 :=
  checkCut_sound T T_ok 1000000 k111720 [] c111720 ag_nil
def c111229 : checkCut T 1000000 k111229 [k111720] = true := by decide +kernel
theorem g111229 : Good k111229 :=
  checkCut_sound T T_ok 1000000 k111229 [k111720] c111229 (ag_cons g111720 ag_nil)
def c110487 : checkCut T 1000000 k110487 [] = true := by decide +kernel
theorem g110487 : Good k110487 :=
  checkCut_sound T T_ok 1000000 k110487 [] c110487 ag_nil
def c110079 : checkCut T 1000000 k110079 [] = true := by decide +kernel
theorem g110079 : Good k110079 :=
  checkCut_sound T T_ok 1000000 k110079 [] c110079 ag_nil
def c109734 : checkCut T 1000000 k109734 [k110079, k110487] = true := by decide +kernel
theorem g109734 : Good k109734 :=
  checkCut_sound T T_ok 1000000 k109734 [k110079, k110487] c109734 (ag_cons g110079 (ag_cons g110487 ag_nil))
def c109733 : checkCut T 1000000 k109733 [k109734, k111229] = true := by decide +kernel
theorem g109733 : Good k109733 :=
  checkCut_sound T T_ok 1000000 k109733 [k109734, k111229] c109733 (ag_cons g109734 (ag_cons g111229 ag_nil))
def c108832 : checkCut T 1000000 k108832 [] = true := by decide +kernel
theorem g108832 : Good k108832 :=
  checkCut_sound T T_ok 1000000 k108832 [] c108832 ag_nil
def c107813 : checkCut T 1000000 k107813 [] = true := by decide +kernel
theorem g107813 : Good k107813 :=
  checkCut_sound T T_ok 1000000 k107813 [] c107813 ag_nil
def c106910 : checkCut T 1000000 k106910 [] = true := by decide +kernel
theorem g106910 : Good k106910 :=
  checkCut_sound T T_ok 1000000 k106910 [] c106910 ag_nil
def c105750 : checkCut T 1000000 k105750 [] = true := by decide +kernel
theorem g105750 : Good k105750 :=
  checkCut_sound T T_ok 1000000 k105750 [] c105750 ag_nil
def c105749 : checkCut T 1000000 k105749 [k105750] = true := by decide +kernel
theorem g105749 : Good k105749 :=
  checkCut_sound T T_ok 1000000 k105749 [k105750] c105749 (ag_cons g105750 ag_nil)
def c105313 : checkCut T 1000000 k105313 [k105749] = true := by decide +kernel
theorem g105313 : Good k105313 :=
  checkCut_sound T T_ok 1000000 k105313 [k105749] c105313 (ag_cons g105749 ag_nil)
def c105010 : checkCut T 1000000 k105010 [] = true := by decide +kernel
theorem g105010 : Good k105010 :=
  checkCut_sound T T_ok 1000000 k105010 [] c105010 ag_nil
def c104467 : checkCut T 1000000 k104467 [] = true := by decide +kernel
theorem g104467 : Good k104467 :=
  checkCut_sound T T_ok 1000000 k104467 [] c104467 ag_nil
def c104406 : checkCut T 1000000 k104406 [k104467, k105010, k105313] = true := by decide +kernel
theorem g104406 : Good k104406 :=
  checkCut_sound T T_ok 1000000 k104406 [k104467, k105010, k105313] c104406 (ag_cons g104467 (ag_cons g105010 (ag_cons g105313 ag_nil)))
def c104401 : checkCut T 1000000 k104401 [k104406, k106910] = true := by decide +kernel
theorem g104401 : Good k104401 :=
  checkCut_sound T T_ok 1000000 k104401 [k104406, k106910] c104401 (ag_cons g104406 (ag_cons g106910 ag_nil))
def c104400 : checkCut T 1000000 k104400 [k104401] = true := by decide +kernel
theorem g104400 : Good k104400 :=
  checkCut_sound T T_ok 1000000 k104400 [k104401] c104400 (ag_cons g104401 ag_nil)
def c104375 : checkCut T 1000000 k104375 [k104400, k107813] = true := by decide +kernel
theorem g104375 : Good k104375 :=
  checkCut_sound T T_ok 1000000 k104375 [k104400, k107813] c104375 (ag_cons g104400 (ag_cons g107813 ag_nil))
def c104374 : checkCut T 1000000 k104374 [k104375, k108832, k109733] = true := by decide +kernel
theorem g104374 : Good k104374 :=
  checkCut_sound T T_ok 1000000 k104374 [k104375, k108832, k109733] c104374 (ag_cons g104375 (ag_cons g108832 (ag_cons g109733 ag_nil)))
def c103498 : checkCut T 1000000 k103498 [] = true := by decide +kernel
theorem g103498 : Good k103498 :=
  checkCut_sound T T_ok 1000000 k103498 [] c103498 ag_nil
def c103085 : checkCut T 1000000 k103085 [k103498] = true := by decide +kernel
theorem g103085 : Good k103085 :=
  checkCut_sound T T_ok 1000000 k103085 [k103498] c103085 (ag_cons g103498 ag_nil)
def c102379 : checkCut T 1000000 k102379 [] = true := by decide +kernel
theorem g102379 : Good k102379 :=
  checkCut_sound T T_ok 1000000 k102379 [] c102379 ag_nil
def c102313 : checkCut T 1000000 k102313 [k102379] = true := by decide +kernel
theorem g102313 : Good k102313 :=
  checkCut_sound T T_ok 1000000 k102313 [k102379] c102313 (ag_cons g102379 ag_nil)
def c101644 : checkCut T 1000000 k101644 [] = true := by decide +kernel
theorem g101644 : Good k101644 :=
  checkCut_sound T T_ok 1000000 k101644 [] c101644 ag_nil
def c101621 : checkCut T 1000000 k101621 [k101644, k102313, k103085] = true := by decide +kernel
theorem g101621 : Good k101621 :=
  checkCut_sound T T_ok 1000000 k101621 [k101644, k102313, k103085] c101621 (ag_cons g101644 (ag_cons g102313 (ag_cons g103085 ag_nil)))
def c100869 : checkCut T 1000000 k100869 [] = true := by decide +kernel
theorem g100869 : Good k100869 :=
  checkCut_sound T T_ok 1000000 k100869 [] c100869 ag_nil
def c100697 : checkCut T 1000000 k100697 [k100869] = true := by decide +kernel
theorem g100697 : Good k100697 :=
  checkCut_sound T T_ok 1000000 k100697 [k100869] c100697 (ag_cons g100869 ag_nil)
def c99623 : checkCut T 1000000 k99623 [] = true := by decide +kernel
theorem g99623 : Good k99623 :=
  checkCut_sound T T_ok 1000000 k99623 [] c99623 ag_nil
def c99617 : checkCut T 1000000 k99617 [k99623] = true := by decide +kernel
theorem g99617 : Good k99617 :=
  checkCut_sound T T_ok 1000000 k99617 [k99623] c99617 (ag_cons g99623 ag_nil)
def c98657 : checkCut T 1000000 k98657 [] = true := by decide +kernel
theorem g98657 : Good k98657 :=
  checkCut_sound T T_ok 1000000 k98657 [] c98657 ag_nil
def c97693 : checkCut T 1000000 k97693 [] = true := by decide +kernel
theorem g97693 : Good k97693 :=
  checkCut_sound T T_ok 1000000 k97693 [] c97693 ag_nil
def c97690 : checkCut T 1000000 k97690 [k97693, k98657] = true := by decide +kernel
theorem g97690 : Good k97690 :=
  checkCut_sound T T_ok 1000000 k97690 [k97693, k98657] c97690 (ag_cons g97693 (ag_cons g98657 ag_nil))
def c97268 : checkCut T 1000000 k97268 [] = true := by decide +kernel
theorem g97268 : Good k97268 :=
  checkCut_sound T T_ok 1000000 k97268 [] c97268 ag_nil
def c97266 : checkCut T 1000000 k97266 [k97268, k97690] = true := by decide +kernel
theorem g97266 : Good k97266 :=
  checkCut_sound T T_ok 1000000 k97266 [k97268, k97690] c97266 (ag_cons g97268 (ag_cons g97690 ag_nil))
def c96470 : checkCut T 1000000 k96470 [] = true := by decide +kernel
theorem g96470 : Good k96470 :=
  checkCut_sound T T_ok 1000000 k96470 [] c96470 ag_nil
def c96467 : checkCut T 1000000 k96467 [k96470, k97266, k99617] = true := by decide +kernel
theorem g96467 : Good k96467 :=
  checkCut_sound T T_ok 1000000 k96467 [k96470, k97266, k99617] c96467 (ag_cons g96470 (ag_cons g97266 (ag_cons g99617 ag_nil)))
def c95279 : checkCut T 1000000 k95279 [] = true := by decide +kernel
theorem g95279 : Good k95279 :=
  checkCut_sound T T_ok 1000000 k95279 [] c95279 ag_nil
def c94359 : checkCut T 1000000 k94359 [] = true := by decide +kernel
theorem g94359 : Good k94359 :=
  checkCut_sound T T_ok 1000000 k94359 [] c94359 ag_nil
def c94357 : checkCut T 1000000 k94357 [k94359] = true := by decide +kernel
theorem g94357 : Good k94357 :=
  checkCut_sound T T_ok 1000000 k94357 [k94359] c94357 (ag_cons g94359 ag_nil)
def c94056 : checkCut T 1000000 k94056 [k94357] = true := by decide +kernel
theorem g94056 : Good k94056 :=
  checkCut_sound T T_ok 1000000 k94056 [k94357] c94056 (ag_cons g94357 ag_nil)
def c93775 : checkCut T 1000000 k93775 [k94056, k95279] = true := by decide +kernel
theorem g93775 : Good k93775 :=
  checkCut_sound T T_ok 1000000 k93775 [k94056, k95279] c93775 (ag_cons g94056 (ag_cons g95279 ag_nil))
def c93774 : checkCut T 1000000 k93774 [k93775] = true := by decide +kernel
theorem g93774 : Good k93774 :=
  checkCut_sound T T_ok 1000000 k93774 [k93775] c93774 (ag_cons g93775 ag_nil)
def c93381 : checkCut T 1000000 k93381 [] = true := by decide +kernel
theorem g93381 : Good k93381 :=
  checkCut_sound T T_ok 1000000 k93381 [] c93381 ag_nil
def c93380 : checkCut T 1000000 k93380 [k93381, k93774] = true := by decide +kernel
theorem g93380 : Good k93380 :=
  checkCut_sound T T_ok 1000000 k93380 [k93381, k93774] c93380 (ag_cons g93381 (ag_cons g93774 ag_nil))
def c93087 : checkCut T 1000000 k93087 [] = true := by decide +kernel
theorem g93087 : Good k93087 :=
  checkCut_sound T T_ok 1000000 k93087 [] c93087 ag_nil
def c92455 : checkCut T 1000000 k92455 [] = true := by decide +kernel
theorem g92455 : Good k92455 :=
  checkCut_sound T T_ok 1000000 k92455 [] c92455 ag_nil
def c91601 : checkCut T 1000000 k91601 [] = true := by decide +kernel
theorem g91601 : Good k91601 :=
  checkCut_sound T T_ok 1000000 k91601 [] c91601 ag_nil
def c91191 : checkCut T 1000000 k91191 [] = true := by decide +kernel
theorem g91191 : Good k91191 :=
  checkCut_sound T T_ok 1000000 k91191 [] c91191 ag_nil
def c91190 : checkCut T 1000000 k91190 [k91191, k91601] = true := by decide +kernel
theorem g91190 : Good k91190 :=
  checkCut_sound T T_ok 1000000 k91190 [k91191, k91601] c91190 (ag_cons g91191 (ag_cons g91601 ag_nil))
def c91016 : checkCut T 1000000 k91016 [k91190, k92455, k93087] = true := by decide +kernel
theorem g91016 : Good k91016 :=
  checkCut_sound T T_ok 1000000 k91016 [k91190, k92455, k93087] c91016 (ag_cons g91190 (ag_cons g92455 (ag_cons g93087 ag_nil)))
def c90902 : checkCut T 1000000 k90902 [k91016, k93380, k96467, k100697, k101621] = true := by decide +kernel
theorem g90902 : Good k90902 :=
  checkCut_sound T T_ok 1000000 k90902 [k91016, k93380, k96467, k100697, k101621] c90902 (ag_cons g91016 (ag_cons g93380 (ag_cons g96467 (ag_cons g100697 (ag_cons g101621 ag_nil)))))
def c90325 : checkCut T 1000000 k90325 [k90902] = true := by decide +kernel
theorem g90325 : Good k90325 :=
  checkCut_sound T T_ok 1000000 k90325 [k90902] c90325 (ag_cons g90902 ag_nil)
def c89580 : checkCut T 1000000 k89580 [] = true := by decide +kernel
theorem g89580 : Good k89580 :=
  checkCut_sound T T_ok 1000000 k89580 [] c89580 ag_nil
def c88421 : checkCut T 1000000 k88421 [] = true := by decide +kernel
theorem g88421 : Good k88421 :=
  checkCut_sound T T_ok 1000000 k88421 [] c88421 ag_nil
def c88081 : checkCut T 1000000 k88081 [k88421] = true := by decide +kernel
theorem g88081 : Good k88081 :=
  checkCut_sound T T_ok 1000000 k88081 [k88421] c88081 (ag_cons g88421 ag_nil)
def c87972 : checkCut T 1000000 k87972 [k88081] = true := by decide +kernel
theorem g87972 : Good k87972 :=
  checkCut_sound T T_ok 1000000 k87972 [k88081] c87972 (ag_cons g88081 ag_nil)
def c87514 : checkCut T 1000000 k87514 [] = true := by decide +kernel
theorem g87514 : Good k87514 :=
  checkCut_sound T T_ok 1000000 k87514 [] c87514 ag_nil
def c87090 : checkCut T 1000000 k87090 [] = true := by decide +kernel
theorem g87090 : Good k87090 :=
  checkCut_sound T T_ok 1000000 k87090 [] c87090 ag_nil
def c85611 : checkCut T 1000000 k85611 [] = true := by decide +kernel
theorem g85611 : Good k85611 :=
  checkCut_sound T T_ok 1000000 k85611 [] c85611 ag_nil
def c85455 : checkCut T 1000000 k85455 [k85611] = true := by decide +kernel
theorem g85455 : Good k85455 :=
  checkCut_sound T T_ok 1000000 k85455 [k85611] c85455 (ag_cons g85611 ag_nil)
def c85115 : checkCut T 1000000 k85115 [k85455] = true := by decide +kernel
theorem g85115 : Good k85115 :=
  checkCut_sound T T_ok 1000000 k85115 [k85455] c85115 (ag_cons g85455 ag_nil)
def c84698 : checkCut T 1000000 k84698 [k85115] = true := by decide +kernel
theorem g84698 : Good k84698 :=
  checkCut_sound T T_ok 1000000 k84698 [k85115] c84698 (ag_cons g85115 ag_nil)
def c84349 : checkCut T 1000000 k84349 [] = true := by decide +kernel
theorem g84349 : Good k84349 :=
  checkCut_sound T T_ok 1000000 k84349 [] c84349 ag_nil
def c84284 : checkCut T 1000000 k84284 [k84349, k84698] = true := by decide +kernel
theorem g84284 : Good k84284 :=
  checkCut_sound T T_ok 1000000 k84284 [k84349, k84698] c84284 (ag_cons g84349 (ag_cons g84698 ag_nil))
def c84147 : checkCut T 1000000 k84147 [k84284] = true := by decide +kernel
theorem g84147 : Good k84147 :=
  checkCut_sound T T_ok 1000000 k84147 [k84284] c84147 (ag_cons g84284 ag_nil)
def c83882 : checkCut T 1000000 k83882 [k84147] = true := by decide +kernel
theorem g83882 : Good k83882 :=
  checkCut_sound T T_ok 1000000 k83882 [k84147] c83882 (ag_cons g84147 ag_nil)
def c83489 : checkCut T 1000000 k83489 [] = true := by decide +kernel
theorem g83489 : Good k83489 :=
  checkCut_sound T T_ok 1000000 k83489 [] c83489 ag_nil
def c83140 : checkCut T 1000000 k83140 [] = true := by decide +kernel
theorem g83140 : Good k83140 :=
  checkCut_sound T T_ok 1000000 k83140 [] c83140 ag_nil
def c82281 : checkCut T 1000000 k82281 [] = true := by decide +kernel
theorem g82281 : Good k82281 :=
  checkCut_sound T T_ok 1000000 k82281 [] c82281 ag_nil
def c81541 : checkCut T 1000000 k81541 [] = true := by decide +kernel
theorem g81541 : Good k81541 :=
  checkCut_sound T T_ok 1000000 k81541 [] c81541 ag_nil
def c81540 : checkCut T 1000000 k81540 [k81541] = true := by decide +kernel
theorem g81540 : Good k81540 :=
  checkCut_sound T T_ok 1000000 k81540 [k81541] c81540 (ag_cons g81541 ag_nil)
def c81241 : checkCut T 1000000 k81241 [] = true := by decide +kernel
theorem g81241 : Good k81241 :=
  checkCut_sound T T_ok 1000000 k81241 [] c81241 ag_nil
def c81023 : checkCut T 1000000 k81023 [k81241, k81540, k82281] = true := by decide +kernel
theorem g81023 : Good k81023 :=
  checkCut_sound T T_ok 1000000 k81023 [k81241, k81540, k82281] c81023 (ag_cons g81241 (ag_cons g81540 (ag_cons g82281 ag_nil)))
def c80830 : checkCut T 1000000 k80830 [k81023] = true := by decide +kernel
theorem g80830 : Good k80830 :=
  checkCut_sound T T_ok 1000000 k80830 [k81023] c80830 (ag_cons g81023 ag_nil)
def c80201 : checkCut T 1000000 k80201 [] = true := by decide +kernel
theorem g80201 : Good k80201 :=
  checkCut_sound T T_ok 1000000 k80201 [] c80201 ag_nil
def c80200 : checkCut T 1000000 k80200 [k80201] = true := by decide +kernel
theorem g80200 : Good k80200 :=
  checkCut_sound T T_ok 1000000 k80200 [k80201] c80200 (ag_cons g80201 ag_nil)
def c80198 : checkCut T 1000000 k80198 [k80200, k80830, k83140] = true := by decide +kernel
theorem g80198 : Good k80198 :=
  checkCut_sound T T_ok 1000000 k80198 [k80200, k80830, k83140] c80198 (ag_cons g80200 (ag_cons g80830 (ag_cons g83140 ag_nil)))
def c79825 : checkCut T 1000000 k79825 [] = true := by decide +kernel
theorem g79825 : Good k79825 :=
  checkCut_sound T T_ok 1000000 k79825 [] c79825 ag_nil
def c78830 : checkCut T 1000000 k78830 [] = true := by decide +kernel
theorem g78830 : Good k78830 :=
  checkCut_sound T T_ok 1000000 k78830 [] c78830 ag_nil
def c78702 : checkCut T 1000000 k78702 [k78830] = true := by decide +kernel
theorem g78702 : Good k78702 :=
  checkCut_sound T T_ok 1000000 k78702 [k78830] c78702 (ag_cons g78830 ag_nil)
def c78698 : checkCut T 1000000 k78698 [k78702] = true := by decide +kernel
theorem g78698 : Good k78698 :=
  checkCut_sound T T_ok 1000000 k78698 [k78702] c78698 (ag_cons g78702 ag_nil)
def c78300 : checkCut T 1000000 k78300 [] = true := by decide +kernel
theorem g78300 : Good k78300 :=
  checkCut_sound T T_ok 1000000 k78300 [] c78300 ag_nil
def c77511 : checkCut T 1000000 k77511 [] = true := by decide +kernel
theorem g77511 : Good k77511 :=
  checkCut_sound T T_ok 1000000 k77511 [] c77511 ag_nil
def c77510 : checkCut T 1000000 k77510 [k77511, k78300] = true := by decide +kernel
theorem g77510 : Good k77510 :=
  checkCut_sound T T_ok 1000000 k77510 [k77511, k78300] c77510 (ag_cons g77511 (ag_cons g78300 ag_nil))
def c76811 : checkCut T 1000000 k76811 [] = true := by decide +kernel
theorem g76811 : Good k76811 :=
  checkCut_sound T T_ok 1000000 k76811 [] c76811 ag_nil
def c76299 : checkCut T 1000000 k76299 [] = true := by decide +kernel
theorem g76299 : Good k76299 :=
  checkCut_sound T T_ok 1000000 k76299 [] c76299 ag_nil
def c75475 : checkCut T 1000000 k75475 [] = true := by decide +kernel
theorem g75475 : Good k75475 :=
  checkCut_sound T T_ok 1000000 k75475 [] c75475 ag_nil
def c74770 : checkCut T 1000000 k74770 [] = true := by decide +kernel
theorem g74770 : Good k74770 :=
  checkCut_sound T T_ok 1000000 k74770 [] c74770 ag_nil
def c74740 : checkCut T 1000000 k74740 [k74770, k75475, k76299, k76811, k77510] = true := by decide +kernel
theorem g74740 : Good k74740 :=
  checkCut_sound T T_ok 1000000 k74740 [k74770, k75475, k76299, k76811, k77510] c74740 (ag_cons g74770 (ag_cons g75475 (ag_cons g76299 (ag_cons g76811 (ag_cons g77510 ag_nil)))))
def c74340 : checkCut T 1000000 k74340 [] = true := by decide +kernel
theorem g74340 : Good k74340 :=
  checkCut_sound T T_ok 1000000 k74340 [] c74340 ag_nil
def c73774 : checkCut T 1000000 k73774 [] = true := by decide +kernel
theorem g73774 : Good k73774 :=
  checkCut_sound T T_ok 1000000 k73774 [] c73774 ag_nil
def c73058 : checkCut T 1000000 k73058 [] = true := by decide +kernel
theorem g73058 : Good k73058 :=
  checkCut_sound T T_ok 1000000 k73058 [] c73058 ag_nil
def c72701 : checkCut T 1000000 k72701 [] = true := by decide +kernel
theorem g72701 : Good k72701 :=
  checkCut_sound T T_ok 1000000 k72701 [] c72701 ag_nil
def c72473 : checkCut T 1000000 k72473 [k72701, k73058] = true := by decide +kernel
theorem g72473 : Good k72473 :=
  checkCut_sound T T_ok 1000000 k72473 [k72701, k73058] c72473 (ag_cons g72701 (ag_cons g73058 ag_nil))
def c72029 : checkCut T 1000000 k72029 [k72473, k73774] = true := by decide +kernel
theorem g72029 : Good k72029 :=
  checkCut_sound T T_ok 1000000 k72029 [k72473, k73774] c72029 (ag_cons g72473 (ag_cons g73774 ag_nil))
def c71147 : checkCut T 1000000 k71147 [] = true := by decide +kernel
theorem g71147 : Good k71147 :=
  checkCut_sound T T_ok 1000000 k71147 [] c71147 ag_nil
def c70596 : checkCut T 1000000 k70596 [] = true := by decide +kernel
theorem g70596 : Good k70596 :=
  checkCut_sound T T_ok 1000000 k70596 [] c70596 ag_nil
def c69819 : checkCut T 1000000 k69819 [] = true := by decide +kernel
theorem g69819 : Good k69819 :=
  checkCut_sound T T_ok 1000000 k69819 [] c69819 ag_nil
def c69816 : checkCut T 1000000 k69816 [k69819, k70596, k71147] = true := by decide +kernel
theorem g69816 : Good k69816 :=
  checkCut_sound T T_ok 1000000 k69816 [k69819, k70596, k71147] c69816 (ag_cons g69819 (ag_cons g70596 (ag_cons g71147 ag_nil)))
def c69021 : checkCut T 1000000 k69021 [] = true := by decide +kernel
theorem g69021 : Good k69021 :=
  checkCut_sound T T_ok 1000000 k69021 [] c69021 ag_nil
def c68489 : checkCut T 1000000 k68489 [k69021] = true := by decide +kernel
theorem g68489 : Good k68489 :=
  checkCut_sound T T_ok 1000000 k68489 [k69021] c68489 (ag_cons g69021 ag_nil)
def c68316 : checkCut T 1000000 k68316 [k68489] = true := by decide +kernel
theorem g68316 : Good k68316 :=
  checkCut_sound T T_ok 1000000 k68316 [k68489] c68316 (ag_cons g68489 ag_nil)
def c67402 : checkCut T 1000000 k67402 [] = true := by decide +kernel
theorem g67402 : Good k67402 :=
  checkCut_sound T T_ok 1000000 k67402 [] c67402 ag_nil
def c67214 : checkCut T 1000000 k67214 [k67402] = true := by decide +kernel
theorem g67214 : Good k67214 :=
  checkCut_sound T T_ok 1000000 k67214 [k67402] c67214 (ag_cons g67402 ag_nil)
def c67183 : checkCut T 1000000 k67183 [k67214] = true := by decide +kernel
theorem g67183 : Good k67183 :=
  checkCut_sound T T_ok 1000000 k67183 [k67214] c67183 (ag_cons g67214 ag_nil)
def c67182 : checkCut T 1000000 k67182 [k67183, k68316, k69816, k72029, k74340, k74740, k78698, k79825, k80198, k83489, k83882, k87090, k87514, k87972] = true := by decide +kernel
theorem g67182 : Good k67182 :=
  checkCut_sound T T_ok 1000000 k67182 [k67183, k68316, k69816, k72029, k74340, k74740, k78698, k79825, k80198, k83489, k83882, k87090, k87514, k87972] c67182 (ag_cons g67183 (ag_cons g68316 (ag_cons g69816 (ag_cons g72029 (ag_cons g74340 (ag_cons g74740 (ag_cons g78698 (ag_cons g79825 (ag_cons g80198 (ag_cons g83489 (ag_cons g83882 (ag_cons g87090 (ag_cons g87514 (ag_cons g87972 ag_nil))))))))))))))
def c66887 : checkCut T 1000000 k66887 [] = true := by decide +kernel
theorem g66887 : Good k66887 :=
  checkCut_sound T T_ok 1000000 k66887 [] c66887 ag_nil
def c65483 : checkCut T 1000000 k65483 [] = true := by decide +kernel
theorem g65483 : Good k65483 :=
  checkCut_sound T T_ok 1000000 k65483 [] c65483 ag_nil
def c65350 : checkCut T 1000000 k65350 [k65483] = true := by decide +kernel
theorem g65350 : Good k65350 :=
  checkCut_sound T T_ok 1000000 k65350 [k65483] c65350 (ag_cons g65483 ag_nil)
def c65009 : checkCut T 1000000 k65009 [] = true := by decide +kernel
theorem g65009 : Good k65009 :=
  checkCut_sound T T_ok 1000000 k65009 [] c65009 ag_nil
def c64332 : checkCut T 1000000 k64332 [k65009] = true := by decide +kernel
theorem g64332 : Good k64332 :=
  checkCut_sound T T_ok 1000000 k64332 [k65009] c64332 (ag_cons g65009 ag_nil)
def c63558 : checkCut T 1000000 k63558 [] = true := by decide +kernel
theorem g63558 : Good k63558 :=
  checkCut_sound T T_ok 1000000 k63558 [] c63558 ag_nil
def c63481 : checkCut T 1000000 k63481 [k63558, k64332, k65350] = true := by decide +kernel
theorem g63481 : Good k63481 :=
  checkCut_sound T T_ok 1000000 k63481 [k63558, k64332, k65350] c63481 (ag_cons g63558 (ag_cons g64332 (ag_cons g65350 ag_nil)))
def c63121 : checkCut T 1000000 k63121 [] = true := by decide +kernel
theorem g63121 : Good k63121 :=
  checkCut_sound T T_ok 1000000 k63121 [] c63121 ag_nil
def c62257 : checkCut T 1000000 k62257 [] = true := by decide +kernel
theorem g62257 : Good k62257 :=
  checkCut_sound T T_ok 1000000 k62257 [] c62257 ag_nil
def c61636 : checkCut T 1000000 k61636 [] = true := by decide +kernel
theorem g61636 : Good k61636 :=
  checkCut_sound T T_ok 1000000 k61636 [] c61636 ag_nil
def c61635 : checkCut T 1000000 k61635 [k61636, k62257] = true := by decide +kernel
theorem g61635 : Good k61635 :=
  checkCut_sound T T_ok 1000000 k61635 [k61636, k62257] c61635 (ag_cons g61636 (ag_cons g62257 ag_nil))
def c61088 : checkCut T 1000000 k61088 [] = true := by decide +kernel
theorem g61088 : Good k61088 :=
  checkCut_sound T T_ok 1000000 k61088 [] c61088 ag_nil
def c60716 : checkCut T 1000000 k60716 [k61088] = true := by decide +kernel
theorem g60716 : Good k60716 :=
  checkCut_sound T T_ok 1000000 k60716 [k61088] c60716 (ag_cons g61088 ag_nil)
def c60053 : checkCut T 1000000 k60053 [] = true := by decide +kernel
theorem g60053 : Good k60053 :=
  checkCut_sound T T_ok 1000000 k60053 [] c60053 ag_nil
def c60051 : checkCut T 1000000 k60051 [k60053, k60716, k61635] = true := by decide +kernel
theorem g60051 : Good k60051 :=
  checkCut_sound T T_ok 1000000 k60051 [k60053, k60716, k61635] c60051 (ag_cons g60053 (ag_cons g60716 (ag_cons g61635 ag_nil)))
def c59659 : checkCut T 1000000 k59659 [] = true := by decide +kernel
theorem g59659 : Good k59659 :=
  checkCut_sound T T_ok 1000000 k59659 [] c59659 ag_nil
def c58765 : checkCut T 1000000 k58765 [] = true := by decide +kernel
theorem g58765 : Good k58765 :=
  checkCut_sound T T_ok 1000000 k58765 [] c58765 ag_nil
def c58657 : checkCut T 1000000 k58657 [k58765, k59659] = true := by decide +kernel
theorem g58657 : Good k58657 :=
  checkCut_sound T T_ok 1000000 k58657 [k58765, k59659] c58657 (ag_cons g58765 (ag_cons g59659 ag_nil))
def c58194 : checkCut T 1000000 k58194 [] = true := by decide +kernel
theorem g58194 : Good k58194 :=
  checkCut_sound T T_ok 1000000 k58194 [] c58194 ag_nil
def c57696 : checkCut T 1000000 k57696 [] = true := by decide +kernel
theorem g57696 : Good k57696 :=
  checkCut_sound T T_ok 1000000 k57696 [] c57696 ag_nil
def c57104 : checkCut T 1000000 k57104 [] = true := by decide +kernel
theorem g57104 : Good k57104 :=
  checkCut_sound T T_ok 1000000 k57104 [] c57104 ag_nil
def c56539 : checkCut T 1000000 k56539 [] = true := by decide +kernel
theorem g56539 : Good k56539 :=
  checkCut_sound T T_ok 1000000 k56539 [] c56539 ag_nil
def c55779 : checkCut T 1000000 k55779 [] = true := by decide +kernel
theorem g55779 : Good k55779 :=
  checkCut_sound T T_ok 1000000 k55779 [] c55779 ag_nil
def c55472 : checkCut T 1000000 k55472 [k55779] = true := by decide +kernel
theorem g55472 : Good k55472 :=
  checkCut_sound T T_ok 1000000 k55472 [k55779] c55472 (ag_cons g55779 ag_nil)
def c55063 : checkCut T 1000000 k55063 [] = true := by decide +kernel
theorem g55063 : Good k55063 :=
  checkCut_sound T T_ok 1000000 k55063 [] c55063 ag_nil
def c54370 : checkCut T 1000000 k54370 [] = true := by decide +kernel
theorem g54370 : Good k54370 :=
  checkCut_sound T T_ok 1000000 k54370 [] c54370 ag_nil
def c54320 : checkCut T 1000000 k54320 [k54370] = true := by decide +kernel
theorem g54320 : Good k54320 :=
  checkCut_sound T T_ok 1000000 k54320 [k54370] c54320 (ag_cons g54370 ag_nil)
def c53964 : checkCut T 1000000 k53964 [] = true := by decide +kernel
theorem g53964 : Good k53964 :=
  checkCut_sound T T_ok 1000000 k53964 [] c53964 ag_nil
def c53674 : checkCut T 1000000 k53674 [k53964] = true := by decide +kernel
theorem g53674 : Good k53674 :=
  checkCut_sound T T_ok 1000000 k53674 [k53964] c53674 (ag_cons g53964 ag_nil)
def c53547 : checkCut T 1000000 k53547 [k53674, k54320, k55063, k55472, k56539] = true := by decide +kernel
theorem g53547 : Good k53547 :=
  checkCut_sound T T_ok 1000000 k53547 [k53674, k54320, k55063, k55472, k56539] c53547 (ag_cons g53674 (ag_cons g54320 (ag_cons g55063 (ag_cons g55472 (ag_cons g56539 ag_nil)))))
def c53543 : checkCut T 1000000 k53543 [k53547, k57104, k57696, k58194] = true := by decide +kernel
theorem g53543 : Good k53543 :=
  checkCut_sound T T_ok 1000000 k53543 [k53547, k57104, k57696, k58194] c53543 (ag_cons g53547 (ag_cons g57104 (ag_cons g57696 (ag_cons g58194 ag_nil))))
def c52248 : checkCut T 1000000 k52248 [] = true := by decide +kernel
theorem g52248 : Good k52248 :=
  checkCut_sound T T_ok 1000000 k52248 [] c52248 ag_nil
def c51918 : checkCut T 1000000 k51918 [k52248] = true := by decide +kernel
theorem g51918 : Good k51918 :=
  checkCut_sound T T_ok 1000000 k51918 [k52248] c51918 (ag_cons g52248 ag_nil)
def c51721 : checkCut T 1000000 k51721 [k51918] = true := by decide +kernel
theorem g51721 : Good k51721 :=
  checkCut_sound T T_ok 1000000 k51721 [k51918] c51721 (ag_cons g51918 ag_nil)
def c51469 : checkCut T 1000000 k51469 [k51721] = true := by decide +kernel
theorem g51469 : Good k51469 :=
  checkCut_sound T T_ok 1000000 k51469 [k51721] c51469 (ag_cons g51721 ag_nil)
def c51267 : checkCut T 1000000 k51267 [] = true := by decide +kernel
theorem g51267 : Good k51267 :=
  checkCut_sound T T_ok 1000000 k51267 [] c51267 ag_nil
def c50883 : checkCut T 1000000 k50883 [] = true := by decide +kernel
theorem g50883 : Good k50883 :=
  checkCut_sound T T_ok 1000000 k50883 [] c50883 ag_nil
def c50490 : checkCut T 1000000 k50490 [] = true := by decide +kernel
theorem g50490 : Good k50490 :=
  checkCut_sound T T_ok 1000000 k50490 [] c50490 ag_nil
def c49958 : checkCut T 1000000 k49958 [] = true := by decide +kernel
theorem g49958 : Good k49958 :=
  checkCut_sound T T_ok 1000000 k49958 [] c49958 ag_nil
def c49787 : checkCut T 1000000 k49787 [] = true := by decide +kernel
theorem g49787 : Good k49787 :=
  checkCut_sound T T_ok 1000000 k49787 [] c49787 ag_nil
def c49665 : checkCut T 1000000 k49665 [] = true := by decide +kernel
theorem g49665 : Good k49665 :=
  checkCut_sound T T_ok 1000000 k49665 [] c49665 ag_nil
def c49095 : checkCut T 1000000 k49095 [] = true := by decide +kernel
theorem g49095 : Good k49095 :=
  checkCut_sound T T_ok 1000000 k49095 [] c49095 ag_nil
def c49002 : checkCut T 1000000 k49002 [] = true := by decide +kernel
theorem g49002 : Good k49002 :=
  checkCut_sound T T_ok 1000000 k49002 [] c49002 ag_nil
def c48885 : checkCut T 1000000 k48885 [] = true := by decide +kernel
theorem g48885 : Good k48885 :=
  checkCut_sound T T_ok 1000000 k48885 [] c48885 ag_nil
def c48847 : checkCut T 1000000 k48847 [k48885, k49002, k49095, k49665, k49787, k49958, k50490, k50883, k51267] = true := by decide +kernel
theorem g48847 : Good k48847 :=
  checkCut_sound T T_ok 1000000 k48847 [k48885, k49002, k49095, k49665, k49787, k49958, k50490, k50883, k51267] c48847 (ag_cons g48885 (ag_cons g49002 (ag_cons g49095 (ag_cons g49665 (ag_cons g49787 (ag_cons g49958 (ag_cons g50490 (ag_cons g50883 (ag_cons g51267 ag_nil)))))))))
def c48603 : checkCut T 1000000 k48603 [] = true := by decide +kernel
theorem g48603 : Good k48603 :=
  checkCut_sound T T_ok 1000000 k48603 [] c48603 ag_nil
def c47998 : checkCut T 1000000 k47998 [] = true := by decide +kernel
theorem g47998 : Good k47998 :=
  checkCut_sound T T_ok 1000000 k47998 [] c47998 ag_nil
def c47209 : checkCut T 1000000 k47209 [] = true := by decide +kernel
theorem g47209 : Good k47209 :=
  checkCut_sound T T_ok 1000000 k47209 [] c47209 ag_nil
def c47140 : checkCut T 1000000 k47140 [k47209] = true := by decide +kernel
theorem g47140 : Good k47140 :=
  checkCut_sound T T_ok 1000000 k47140 [k47209] c47140 (ag_cons g47209 ag_nil)
def c47139 : checkCut T 1000000 k47139 [k47140, k47998, k48603] = true := by decide +kernel
theorem g47139 : Good k47139 :=
  checkCut_sound T T_ok 1000000 k47139 [k47140, k47998, k48603] c47139 (ag_cons g47140 (ag_cons g47998 (ag_cons g48603 ag_nil)))
def c46659 : checkCut T 1000000 k46659 [] = true := by decide +kernel
theorem g46659 : Good k46659 :=
  checkCut_sound T T_ok 1000000 k46659 [] c46659 ag_nil
def c45537 : checkCut T 1000000 k45537 [] = true := by decide +kernel
theorem g45537 : Good k45537 :=
  checkCut_sound T T_ok 1000000 k45537 [] c45537 ag_nil
def c45536 : checkCut T 1000000 k45536 [k45537] = true := by decide +kernel
theorem g45536 : Good k45536 :=
  checkCut_sound T T_ok 1000000 k45536 [k45537] c45536 (ag_cons g45537 ag_nil)
def c45205 : checkCut T 1000000 k45205 [] = true := by decide +kernel
theorem g45205 : Good k45205 :=
  checkCut_sound T T_ok 1000000 k45205 [] c45205 ag_nil
def c44937 : checkCut T 1000000 k44937 [] = true := by decide +kernel
theorem g44937 : Good k44937 :=
  checkCut_sound T T_ok 1000000 k44937 [] c44937 ag_nil
def c44699 : checkCut T 1000000 k44699 [k44937, k45205, k45536] = true := by decide +kernel
theorem g44699 : Good k44699 :=
  checkCut_sound T T_ok 1000000 k44699 [k44937, k45205, k45536] c44699 (ag_cons g44937 (ag_cons g45205 (ag_cons g45536 ag_nil)))
def c43987 : checkCut T 1000000 k43987 [] = true := by decide +kernel
theorem g43987 : Good k43987 :=
  checkCut_sound T T_ok 1000000 k43987 [] c43987 ag_nil
def c43660 : checkCut T 1000000 k43660 [] = true := by decide +kernel
theorem g43660 : Good k43660 :=
  checkCut_sound T T_ok 1000000 k43660 [] c43660 ag_nil
def c43127 : checkCut T 1000000 k43127 [] = true := by decide +kernel
theorem g43127 : Good k43127 :=
  checkCut_sound T T_ok 1000000 k43127 [] c43127 ag_nil
def c42502 : checkCut T 1000000 k42502 [] = true := by decide +kernel
theorem g42502 : Good k42502 :=
  checkCut_sound T T_ok 1000000 k42502 [] c42502 ag_nil
def c42165 : checkCut T 1000000 k42165 [k42502] = true := by decide +kernel
theorem g42165 : Good k42165 :=
  checkCut_sound T T_ok 1000000 k42165 [k42502] c42165 (ag_cons g42502 ag_nil)
def c41976 : checkCut T 1000000 k41976 [] = true := by decide +kernel
theorem g41976 : Good k41976 :=
  checkCut_sound T T_ok 1000000 k41976 [] c41976 ag_nil
def c41975 : checkCut T 1000000 k41975 [k41976, k42165, k43127, k43660, k43987, k44699, k46659] = true := by decide +kernel
theorem g41975 : Good k41975 :=
  checkCut_sound T T_ok 1000000 k41975 [k41976, k42165, k43127, k43660, k43987, k44699, k46659] c41975 (ag_cons g41976 (ag_cons g42165 (ag_cons g43127 (ag_cons g43660 (ag_cons g43987 (ag_cons g44699 (ag_cons g46659 ag_nil)))))))
def c41533 : checkCut T 1000000 k41533 [] = true := by decide +kernel
theorem g41533 : Good k41533 :=
  checkCut_sound T T_ok 1000000 k41533 [] c41533 ag_nil
def c41161 : checkCut T 1000000 k41161 [] = true := by decide +kernel
theorem g41161 : Good k41161 :=
  checkCut_sound T T_ok 1000000 k41161 [] c41161 ag_nil
def c40889 : checkCut T 1000000 k40889 [k41161] = true := by decide +kernel
theorem g40889 : Good k40889 :=
  checkCut_sound T T_ok 1000000 k40889 [k41161] c40889 (ag_cons g41161 ag_nil)
def c40553 : checkCut T 1000000 k40553 [] = true := by decide +kernel
theorem g40553 : Good k40553 :=
  checkCut_sound T T_ok 1000000 k40553 [] c40553 ag_nil
def c40416 : checkCut T 1000000 k40416 [] = true := by decide +kernel
theorem g40416 : Good k40416 :=
  checkCut_sound T T_ok 1000000 k40416 [] c40416 ag_nil
def c40256 : checkCut T 1000000 k40256 [k40416, k40553, k40889, k41533] = true := by decide +kernel
theorem g40256 : Good k40256 :=
  checkCut_sound T T_ok 1000000 k40256 [k40416, k40553, k40889, k41533] c40256 (ag_cons g40416 (ag_cons g40553 (ag_cons g40889 (ag_cons g41533 ag_nil))))
def c39395 : checkCut T 1000000 k39395 [] = true := by decide +kernel
theorem g39395 : Good k39395 :=
  checkCut_sound T T_ok 1000000 k39395 [] c39395 ag_nil
def c39263 : checkCut T 1000000 k39263 [k39395] = true := by decide +kernel
theorem g39263 : Good k39263 :=
  checkCut_sound T T_ok 1000000 k39263 [k39395] c39263 (ag_cons g39395 ag_nil)
def c38980 : checkCut T 1000000 k38980 [] = true := by decide +kernel
theorem g38980 : Good k38980 :=
  checkCut_sound T T_ok 1000000 k38980 [] c38980 ag_nil
def c38244 : checkCut T 1000000 k38244 [] = true := by decide +kernel
theorem g38244 : Good k38244 :=
  checkCut_sound T T_ok 1000000 k38244 [] c38244 ag_nil
def c38080 : checkCut T 1000000 k38080 [k38244] = true := by decide +kernel
theorem g38080 : Good k38080 :=
  checkCut_sound T T_ok 1000000 k38080 [k38244] c38080 (ag_cons g38244 ag_nil)
def c37917 : checkCut T 1000000 k37917 [k38080] = true := by decide +kernel
theorem g37917 : Good k37917 :=
  checkCut_sound T T_ok 1000000 k37917 [k38080] c37917 (ag_cons g38080 ag_nil)
def c37892 : checkCut T 1000000 k37892 [k37917, k38980, k39263, k40256] = true := by decide +kernel
theorem g37892 : Good k37892 :=
  checkCut_sound T T_ok 1000000 k37892 [k37917, k38980, k39263, k40256] c37892 (ag_cons g37917 (ag_cons g38980 (ag_cons g39263 (ag_cons g40256 ag_nil))))
def c36870 : checkCut T 1000000 k36870 [] = true := by decide +kernel
theorem g36870 : Good k36870 :=
  checkCut_sound T T_ok 1000000 k36870 [] c36870 ag_nil
def c36819 : checkCut T 1000000 k36819 [k36870] = true := by decide +kernel
theorem g36819 : Good k36819 :=
  checkCut_sound T T_ok 1000000 k36819 [k36870] c36819 (ag_cons g36870 ag_nil)
def c36584 : checkCut T 1000000 k36584 [k36819] = true := by decide +kernel
theorem g36584 : Good k36584 :=
  checkCut_sound T T_ok 1000000 k36584 [k36819] c36584 (ag_cons g36819 ag_nil)
def c36374 : checkCut T 1000000 k36374 [k36584] = true := by decide +kernel
theorem g36374 : Good k36374 :=
  checkCut_sound T T_ok 1000000 k36374 [k36584] c36374 (ag_cons g36584 ag_nil)
def c35697 : checkCut T 1000000 k35697 [] = true := by decide +kernel
theorem g35697 : Good k35697 :=
  checkCut_sound T T_ok 1000000 k35697 [] c35697 ag_nil
def c35223 : checkCut T 1000000 k35223 [k35697] = true := by decide +kernel
theorem g35223 : Good k35223 :=
  checkCut_sound T T_ok 1000000 k35223 [k35697] c35223 (ag_cons g35697 ag_nil)
def c34682 : checkCut T 1000000 k34682 [] = true := by decide +kernel
theorem g34682 : Good k34682 :=
  checkCut_sound T T_ok 1000000 k34682 [] c34682 ag_nil
def c34202 : checkCut T 1000000 k34202 [k34682] = true := by decide +kernel
theorem g34202 : Good k34202 :=
  checkCut_sound T T_ok 1000000 k34202 [k34682] c34202 (ag_cons g34682 ag_nil)
def c33855 : checkCut T 1000000 k33855 [] = true := by decide +kernel
theorem g33855 : Good k33855 :=
  checkCut_sound T T_ok 1000000 k33855 [] c33855 ag_nil
def c33416 : checkCut T 1000000 k33416 [] = true := by decide +kernel
theorem g33416 : Good k33416 :=
  checkCut_sound T T_ok 1000000 k33416 [] c33416 ag_nil
def c32611 : checkCut T 1000000 k32611 [] = true := by decide +kernel
theorem g32611 : Good k32611 :=
  checkCut_sound T T_ok 1000000 k32611 [] c32611 ag_nil
def c32504 : checkCut T 1000000 k32504 [k32611] = true := by decide +kernel
theorem g32504 : Good k32504 :=
  checkCut_sound T T_ok 1000000 k32504 [k32611] c32504 (ag_cons g32611 ag_nil)
def c32503 : checkCut T 1000000 k32503 [k32504, k33416, k33855, k34202, k35223, k36374, k37892, k41975, k47139] = true := by decide +kernel
theorem g32503 : Good k32503 :=
  checkCut_sound T T_ok 1000000 k32503 [k32504, k33416, k33855, k34202, k35223, k36374, k37892, k41975, k47139] c32503 (ag_cons g32504 (ag_cons g33416 (ag_cons g33855 (ag_cons g34202 (ag_cons g35223 (ag_cons g36374 (ag_cons g37892 (ag_cons g41975 (ag_cons g47139 ag_nil)))))))))
def c31833 : checkCut T 1000000 k31833 [] = true := by decide +kernel
theorem g31833 : Good k31833 :=
  checkCut_sound T T_ok 1000000 k31833 [] c31833 ag_nil
def c30987 : checkCut T 1000000 k30987 [] = true := by decide +kernel
theorem g30987 : Good k30987 :=
  checkCut_sound T T_ok 1000000 k30987 [] c30987 ag_nil
def c30526 : checkCut T 1000000 k30526 [k30987] = true := by decide +kernel
theorem g30526 : Good k30526 :=
  checkCut_sound T T_ok 1000000 k30526 [k30987] c30526 (ag_cons g30987 ag_nil)
def c30008 : checkCut T 1000000 k30008 [] = true := by decide +kernel
theorem g30008 : Good k30008 :=
  checkCut_sound T T_ok 1000000 k30008 [] c30008 ag_nil
def c29523 : checkCut T 1000000 k29523 [] = true := by decide +kernel
theorem g29523 : Good k29523 :=
  checkCut_sound T T_ok 1000000 k29523 [] c29523 ag_nil
def c29114 : checkCut T 1000000 k29114 [k29523, k30008] = true := by decide +kernel
theorem g29114 : Good k29114 :=
  checkCut_sound T T_ok 1000000 k29114 [k29523, k30008] c29114 (ag_cons g29523 (ag_cons g30008 ag_nil))
def c28540 : checkCut T 1000000 k28540 [] = true := by decide +kernel
theorem g28540 : Good k28540 :=
  checkCut_sound T T_ok 1000000 k28540 [] c28540 ag_nil
def c28100 : checkCut T 1000000 k28100 [] = true := by decide +kernel
theorem g28100 : Good k28100 :=
  checkCut_sound T T_ok 1000000 k28100 [] c28100 ag_nil
def c27655 : checkCut T 1000000 k27655 [] = true := by decide +kernel
theorem g27655 : Good k27655 :=
  checkCut_sound T T_ok 1000000 k27655 [] c27655 ag_nil
def c27651 : checkCut T 1000000 k27651 [k27655, k28100, k28540, k29114, k30526, k31833, k32503, k48847] = true := by decide +kernel
theorem g27651 : Good k27651 :=
  checkCut_sound T T_ok 1000000 k27651 [k27655, k28100, k28540, k29114, k30526, k31833, k32503, k48847] c27651 (ag_cons g27655 (ag_cons g28100 (ag_cons g28540 (ag_cons g29114 (ag_cons g30526 (ag_cons g31833 (ag_cons g32503 (ag_cons g48847 ag_nil))))))))
def c26999 : checkCut T 1000000 k26999 [] = true := by decide +kernel
theorem g26999 : Good k26999 :=
  checkCut_sound T T_ok 1000000 k26999 [] c26999 ag_nil
def c26507 : checkCut T 1000000 k26507 [k26999, k27651, k51469, k53543, k58657, k60051, k63121, k63481, k66887, k67182, k89580] = true := by decide +kernel
theorem g26507 : Good k26507 :=
  checkCut_sound T T_ok 1000000 k26507 [k26999, k27651, k51469, k53543, k58657, k60051, k63121, k63481, k66887, k67182, k89580] c26507 (ag_cons g26999 (ag_cons g27651 (ag_cons g51469 (ag_cons g53543 (ag_cons g58657 (ag_cons g60051 (ag_cons g63121 (ag_cons g63481 (ag_cons g66887 (ag_cons g67182 (ag_cons g89580 ag_nil)))))))))))
def c25925 : checkCut T 1000000 k25925 [k26507] = true := by decide +kernel
theorem g25925 : Good k25925 :=
  checkCut_sound T T_ok 1000000 k25925 [k26507] c25925 (ag_cons g26507 ag_nil)
def c23891 : checkCut T 1000000 k23891 [] = true := by decide +kernel
theorem g23891 : Good k23891 :=
  checkCut_sound T T_ok 1000000 k23891 [] c23891 ag_nil
def c23625 : checkCut T 1000000 k23625 [k23891] = true := by decide +kernel
theorem g23625 : Good k23625 :=
  checkCut_sound T T_ok 1000000 k23625 [k23891] c23625 (ag_cons g23891 ag_nil)
def c23545 : checkCut T 1000000 k23545 [k23625] = true := by decide +kernel
theorem g23545 : Good k23545 :=
  checkCut_sound T T_ok 1000000 k23545 [k23625] c23545 (ag_cons g23625 ag_nil)
def c23544 : checkCut T 1000000 k23544 [k23545] = true := by decide +kernel
theorem g23544 : Good k23544 :=
  checkCut_sound T T_ok 1000000 k23544 [k23545] c23544 (ag_cons g23545 ag_nil)
def c22852 : checkCut T 1000000 k22852 [] = true := by decide +kernel
theorem g22852 : Good k22852 :=
  checkCut_sound T T_ok 1000000 k22852 [] c22852 ag_nil
def c22639 : checkCut T 1000000 k22639 [k22852] = true := by decide +kernel
theorem g22639 : Good k22639 :=
  checkCut_sound T T_ok 1000000 k22639 [k22852] c22639 (ag_cons g22852 ag_nil)
def c21252 : checkCut T 1000000 k21252 [] = true := by decide +kernel
theorem g21252 : Good k21252 :=
  checkCut_sound T T_ok 1000000 k21252 [] c21252 ag_nil
def c21187 : checkCut T 1000000 k21187 [k21252] = true := by decide +kernel
theorem g21187 : Good k21187 :=
  checkCut_sound T T_ok 1000000 k21187 [k21252] c21187 (ag_cons g21252 ag_nil)
def c20747 : checkCut T 1000000 k20747 [] = true := by decide +kernel
theorem g20747 : Good k20747 :=
  checkCut_sound T T_ok 1000000 k20747 [] c20747 ag_nil
def c20746 : checkCut T 1000000 k20746 [k20747, k21187] = true := by decide +kernel
theorem g20746 : Good k20746 :=
  checkCut_sound T T_ok 1000000 k20746 [k20747, k21187] c20746 (ag_cons g20747 (ag_cons g21187 ag_nil))
def c19849 : checkCut T 1000000 k19849 [] = true := by decide +kernel
theorem g19849 : Good k19849 :=
  checkCut_sound T T_ok 1000000 k19849 [] c19849 ag_nil
def c18789 : checkCut T 1000000 k18789 [] = true := by decide +kernel
theorem g18789 : Good k18789 :=
  checkCut_sound T T_ok 1000000 k18789 [] c18789 ag_nil
def c18788 : checkCut T 1000000 k18788 [k18789] = true := by decide +kernel
theorem g18788 : Good k18788 :=
  checkCut_sound T T_ok 1000000 k18788 [k18789] c18788 (ag_cons g18789 ag_nil)
def c17964 : checkCut T 1000000 k17964 [] = true := by decide +kernel
theorem g17964 : Good k17964 :=
  checkCut_sound T T_ok 1000000 k17964 [] c17964 ag_nil
def c17961 : checkCut T 1000000 k17961 [k17964] = true := by decide +kernel
theorem g17961 : Good k17961 :=
  checkCut_sound T T_ok 1000000 k17961 [k17964] c17961 (ag_cons g17964 ag_nil)
def c17512 : checkCut T 1000000 k17512 [k17961, k18788] = true := by decide +kernel
theorem g17512 : Good k17512 :=
  checkCut_sound T T_ok 1000000 k17512 [k17961, k18788] c17512 (ag_cons g17961 (ag_cons g18788 ag_nil))
def c16869 : checkCut T 1000000 k16869 [] = true := by decide +kernel
theorem g16869 : Good k16869 :=
  checkCut_sound T T_ok 1000000 k16869 [] c16869 ag_nil
def c16867 : checkCut T 1000000 k16867 [k16869, k17512, k19849, k20746, k22639, k23544] = true := by decide +kernel
theorem g16867 : Good k16867 :=
  checkCut_sound T T_ok 1000000 k16867 [k16869, k17512, k19849, k20746, k22639, k23544] c16867 (ag_cons g16869 (ag_cons g17512 (ag_cons g19849 (ag_cons g20746 (ag_cons g22639 (ag_cons g23544 ag_nil))))))
def c16211 : checkCut T 1000000 k16211 [] = true := by decide +kernel
theorem g16211 : Good k16211 :=
  checkCut_sound T T_ok 1000000 k16211 [] c16211 ag_nil
def c14805 : checkCut T 1000000 k14805 [] = true := by decide +kernel
theorem g14805 : Good k14805 :=
  checkCut_sound T T_ok 1000000 k14805 [] c14805 ag_nil
def c14649 : checkCut T 1000000 k14649 [k14805] = true := by decide +kernel
theorem g14649 : Good k14649 :=
  checkCut_sound T T_ok 1000000 k14649 [k14805] c14649 (ag_cons g14805 ag_nil)
def c14192 : checkCut T 1000000 k14192 [] = true := by decide +kernel
theorem g14192 : Good k14192 :=
  checkCut_sound T T_ok 1000000 k14192 [] c14192 ag_nil
def c12985 : checkCut T 1000000 k12985 [] = true := by decide +kernel
theorem g12985 : Good k12985 :=
  checkCut_sound T T_ok 1000000 k12985 [] c12985 ag_nil
def c12981 : checkCut T 1000000 k12981 [k12985] = true := by decide +kernel
theorem g12981 : Good k12981 :=
  checkCut_sound T T_ok 1000000 k12981 [k12985] c12981 (ag_cons g12985 ag_nil)
def c12779 : checkCut T 1000000 k12779 [k12981] = true := by decide +kernel
theorem g12779 : Good k12779 :=
  checkCut_sound T T_ok 1000000 k12779 [k12981] c12779 (ag_cons g12981 ag_nil)
def c12396 : checkCut T 1000000 k12396 [] = true := by decide +kernel
theorem g12396 : Good k12396 :=
  checkCut_sound T T_ok 1000000 k12396 [] c12396 ag_nil
def c12225 : checkCut T 1000000 k12225 [k12396, k12779, k14192, k14649] = true := by decide +kernel
theorem g12225 : Good k12225 :=
  checkCut_sound T T_ok 1000000 k12225 [k12396, k12779, k14192, k14649] c12225 (ag_cons g12396 (ag_cons g12779 (ag_cons g14192 (ag_cons g14649 ag_nil))))
def c11738 : checkCut T 1000000 k11738 [k12225, k16211, k16867] = true := by decide +kernel
theorem g11738 : Good k11738 :=
  checkCut_sound T T_ok 1000000 k11738 [k12225, k16211, k16867] c11738 (ag_cons g12225 (ag_cons g16211 (ag_cons g16867 ag_nil)))
def c10907 : checkCut T 1000000 k10907 [] = true := by decide +kernel
theorem g10907 : Good k10907 :=
  checkCut_sound T T_ok 1000000 k10907 [] c10907 ag_nil
def c10365 : checkCut T 1000000 k10365 [k10907] = true := by decide +kernel
theorem g10365 : Good k10365 :=
  checkCut_sound T T_ok 1000000 k10365 [k10907] c10365 (ag_cons g10907 ag_nil)
def c9410 : checkCut T 1000000 k9410 [] = true := by decide +kernel
theorem g9410 : Good k9410 :=
  checkCut_sound T T_ok 1000000 k9410 [] c9410 ag_nil
def c9400 : checkCut T 1000000 k9400 [k9410, k10365, k11738] = true := by decide +kernel
theorem g9400 : Good k9400 :=
  checkCut_sound T T_ok 1000000 k9400 [k9410, k10365, k11738] c9400 (ag_cons g9410 (ag_cons g10365 (ag_cons g11738 ag_nil)))
def c9399 : checkCut T 1000000 k9399 [k9400, k25925, k90325, k104374, k112986] = true := by decide +kernel
theorem g9399 : Good k9399 :=
  checkCut_sound T T_ok 1000000 k9399 [k9400, k25925, k90325, k104374, k112986] c9399 (ag_cons g9400 (ag_cons g25925 (ag_cons g90325 (ag_cons g104374 (ag_cons g112986 ag_nil)))))
def c9398 : checkCut T 1000000 k9398 [k9399, k113799, k120798, k123456, k127904] = true := by decide +kernel
theorem g9398 : Good k9398 :=
  checkCut_sound T T_ok 1000000 k9398 [k9399, k113799, k120798, k123456, k127904] c9398 (ag_cons g9399 (ag_cons g113799 (ag_cons g120798 (ag_cons g123456 (ag_cons g127904 ag_nil)))))
def c8340 : checkCut T 1000000 k8340 [] = true := by decide +kernel
theorem g8340 : Good k8340 :=
  checkCut_sound T T_ok 1000000 k8340 [] c8340 ag_nil
def c7648 : checkCut T 1000000 k7648 [] = true := by decide +kernel
theorem g7648 : Good k7648 :=
  checkCut_sound T T_ok 1000000 k7648 [] c7648 ag_nil
def c6830 : checkCut T 1000000 k6830 [] = true := by decide +kernel
theorem g6830 : Good k6830 :=
  checkCut_sound T T_ok 1000000 k6830 [] c6830 ag_nil
def c6824 : checkCut T 1000000 k6824 [k6830, k7648] = true := by decide +kernel
theorem g6824 : Good k6824 :=
  checkCut_sound T T_ok 1000000 k6824 [k6830, k7648] c6824 (ag_cons g6830 (ag_cons g7648 ag_nil))
def c5732 : checkCut T 1000000 k5732 [] = true := by decide +kernel
theorem g5732 : Good k5732 :=
  checkCut_sound T T_ok 1000000 k5732 [] c5732 ag_nil
def c5125 : checkCut T 1000000 k5125 [] = true := by decide +kernel
theorem g5125 : Good k5125 :=
  checkCut_sound T T_ok 1000000 k5125 [] c5125 ag_nil
def c4081 : checkCut T 1000000 k4081 [] = true := by decide +kernel
theorem g4081 : Good k4081 :=
  checkCut_sound T T_ok 1000000 k4081 [] c4081 ag_nil
def c3161 : checkCut T 1000000 k3161 [] = true := by decide +kernel
theorem g3161 : Good k3161 :=
  checkCut_sound T T_ok 1000000 k3161 [] c3161 ag_nil
def c2823 : checkCut T 1000000 k2823 [] = true := by decide +kernel
theorem g2823 : Good k2823 :=
  checkCut_sound T T_ok 1000000 k2823 [] c2823 ag_nil
def c2532 : checkCut T 1000000 k2532 [k2823] = true := by decide +kernel
theorem g2532 : Good k2532 :=
  checkCut_sound T T_ok 1000000 k2532 [k2823] c2532 (ag_cons g2823 ag_nil)
def c2481 : checkCut T 1000000 k2481 [k2532, k3161] = true := by decide +kernel
theorem g2481 : Good k2481 :=
  checkCut_sound T T_ok 1000000 k2481 [k2532, k3161] c2481 (ag_cons g2532 (ag_cons g3161 ag_nil))
def c2248 : checkCut T 1000000 k2248 [] = true := by decide +kernel
theorem g2248 : Good k2248 :=
  checkCut_sound T T_ok 1000000 k2248 [] c2248 ag_nil
def c2128 : checkCut T 1000000 k2128 [k2248, k2481, k4081] = true := by decide +kernel
theorem g2128 : Good k2128 :=
  checkCut_sound T T_ok 1000000 k2128 [k2248, k2481, k4081] c2128 (ag_cons g2248 (ag_cons g2481 (ag_cons g4081 ag_nil)))
def c1609 : checkCut T 1000000 k1609 [] = true := by decide +kernel
theorem g1609 : Good k1609 :=
  checkCut_sound T T_ok 1000000 k1609 [] c1609 ag_nil
def c1599 : checkCut T 1000000 k1599 [k1609, k2128] = true := by decide +kernel
theorem g1599 : Good k1599 :=
  checkCut_sound T T_ok 1000000 k1599 [k1609, k2128] c1599 (ag_cons g1609 (ag_cons g2128 ag_nil))
def c1105 : checkCut T 1000000 k1105 [] = true := by decide +kernel
theorem g1105 : Good k1105 :=
  checkCut_sound T T_ok 1000000 k1105 [] c1105 ag_nil
def c1104 : checkCut T 1000000 k1104 [k1105, k1599, k5125, k5732] = true := by decide +kernel
theorem g1104 : Good k1104 :=
  checkCut_sound T T_ok 1000000 k1104 [k1105, k1599, k5125, k5732] c1104 (ag_cons g1105 (ag_cons g1599 (ag_cons g5125 (ag_cons g5732 ag_nil))))
def c287 : checkCut T 1000000 k287 [] = true := by decide +kernel
theorem g287 : Good k287 :=
  checkCut_sound T T_ok 1000000 k287 [] c287 ag_nil
def c3 : checkCut T 1000000 k3 [k287, k1104, k6824, k8340] = true := by decide +kernel
theorem g3 : Good k3 :=
  checkCut_sound T T_ok 1000000 k3 [k287, k1104, k6824, k8340] c3 (ag_cons g287 (ag_cons g1104 (ag_cons g6824 (ag_cons g8340 ag_nil))))
def c2 : checkCut T 1000000 k2 [k3, k9398] = true := by decide +kernel
theorem g2 : Good k2 :=
  checkCut_sound T T_ok 1000000 k2 [k3, k9398] c2 (ag_cons g3 (ag_cons g9398 ag_nil))
def c0 : checkCut T 1000000 k0 [k2] = true := by decide +kernel
theorem g0 : Good k0 :=
  checkCut_sound T T_ok 1000000 k0 [k2] c0 (ag_cons g2 ag_nil)

end C1052


private theorem anc_solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  refine ⟨0, fun n h hiff he hd => ?_⟩
  by_contra hlt
  obtain ⟨P, q, hc⟩ := C1052.ctx_of_H3 h hiff he hd (by omega)
  exact C1052.g0 P q hc {31, 61} (C1052.inv_root hc)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  obtain ⟨A, hA⟩ := anc_solved
  refine ⟨A, ?_⟩
  intro n h0 h1 h2 h3 _ _ _
  have hd33 : 2 ^ 33 ∣ padicValNat 2 n := (by norm_num : (2 : ℕ) ^ 33 ∣ 2 ^ 44).trans h3
  exact hA n h0 h1 h2 hd33
