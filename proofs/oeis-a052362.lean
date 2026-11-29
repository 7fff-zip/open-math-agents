import OMAStatements.S_oeis_a052362

/-!
A052362, English-name records. M. F. Hasler proposed the prefix and suffix rules
for Allan C. Wechsler's sequence. Michael S. Branicky supplied the num2words
implementation. This proof uses the English spelling and scale-name lengths from
the two linked programs, verifies an explicit prefix counterexample, and proves
the suffix rule throughout the defined names and for every linearly bounded
continuation of the scale-word lengths.
-/

namespace OMA.S_oeis_a052362

lemma cost0 (sc : ℕ → ℕ) (h : ℕ) : cost sc h 0=0 := by rw [cost]; simp
lemma split (sc : ℕ → ℕ) (h n : ℕ) :
    cost sc h n=block sc h (n%1000)+cost sc (h+1) (n/1000) := by
  by_cases e : n=0
  · subst n; simp [block, cost0]
  · rw [cost]; simp [e]

def eval (sc : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1,h,n => block sc h (n%1000)+eval sc d (h+1) (n/1000)
lemma eval_eq (sc : ℕ → ℕ) (d h n : ℕ) (hn : n<1000^d) : cost sc h n=eval sc d h n := by
  induction d generalizing h n with
  | zero => have : n=0 := by simpa using hn
            subst n; exact cost0 sc h
  | succ d ih =>
    rw [split, eval, ← ih]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<1000)).2
    simpa [pow_succ] using hn

lemma cost_pos (sc : ℕ → ℕ) (h n : ℕ) (hn : 0<n) : 0<cost sc h n := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    rw [split]
    by_cases g : n%1000=0
    · have := ih (n/1000) (Nat.div_lt_self hn (by decide)) (h+1) (by omega)
      omega
    · unfold block; simp [g]

lemma concat (sc : ℕ → ℕ) (h m g : ℕ) (hg : g<1000) :
  cost sc h (1000*m+g)=block sc h g+cost sc (h+1) m := by
  rw [split]
  have a : (1000*m+g)%1000=g := by omega
  have b : (1000*m+g)/1000=m := by omega
  rw [a,b]

lemma groups {Q : ℕ → Prop} (p : ∀ a b c : Fin 10, Q (100*a.val+10*b.val+c.val))
    (i : Fin 1000) : Q i := by
  let a : Fin 10 := ⟨i.val/100, by omega⟩
  let b : Fin 10 := ⟨i.val/10%10, Nat.mod_lt _ (by decide)⟩
  let c : Fin 10 := ⟨i.val%10,Nat.mod_lt _ (by decide)⟩
  have e : 100*a.val+10*b.val+c.val=i.val := by dsimp [a,b,c];omega
  rw [←e]; exact p a b c

/-- The tuple is the finite certificate for a single three-digit group.
It bounds all adjacent jumps as well as the two prefix maxima used below. -/
lemma localFacts : ∀ i : Fin 1000,
  groupLen i ≤ 27 ∧ (i.val<373 → groupLen i≤26) ∧ (i.val<23 → groupLen i≤10) ∧
  (0 < i.val → i.val<999 → groupLen (i.val+1) ≤ groupLen i+4) := by
  apply groups (Q := fun n=>groupLen n≤27 ∧ (n<373 → groupLen n≤26) ∧ (n<23 → groupLen n≤10) ∧ (0<n → n<999 → groupLen (n+1)≤groupLen n+4))
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

lemma scaleBound (extra : ℕ → ℕ) (h : ℕ) (hh : 0<h)
  (he : ∀ h,101<h → extra h≤15*h) : scale extra h≤15*h := by
  by_cases hbig : 101<h
  · simpa [scale,show h≠0 by omega,show h≠1 by omega,show ¬h≤10 by omega,
      show ¬h≤100 by omega,show h≠101 by omega] using he h hbig
  · have small : ∀ i : Fin 102, 0 < i.val → scale (fun _=>0) i≤15*i.val := by decide +kernel
    have a:=small ⟨h,by omega⟩ hh
    have eq : scale extra h=scale (fun _=>0) h := by
      unfold scale
      split_ifs <;> omega
    rw [eq]; exact a

end OMA.S_oeis_a052362

namespace OMA.S_oeis_a052362

def Peak (sc : ℕ → ℕ) (h n : ℕ) := ∀ m<n, cost sc h m<cost sc h n
lemma extend (sc : ℕ → ℕ) (h q : ℕ) (hp : Peak sc (h+1) q) : Peak sc h (1000*q+373) := by
  intro m hm
  rw [split,concat sc h q 373 (by decide)]
  have b:=Nat.mod_lt m (by decide : 0<1000)
  have f : groupLen (m%1000)≤27 := (localFacts ⟨m%1000,b⟩).1
  have l : groupLen 373=27 := by decide
  have u : block sc h (m%1000)≤block sc h 373 := by
    simp only [block, if_neg (by decide : 373≠0),l]
    split <;> omega
  by_cases sub : m/1000<q
  · have H:=hp _ sub; omega
  · have eq : m/1000=q := by omega
    rw [eq]
    have lt : m%1000<373 := by omega
    have a: groupLen (m%1000)≤26:=(localFacts ⟨m%1000,b⟩).2.1 lt
    simp only [block, if_neg (by decide : 373≠0),l]
    split <;> omega

lemma topPeak (extra : ℕ → ℕ) : Peak (scale extra) 4 1023 := by
  let sc:=scale extra
  change Peak sc 4 1023
  intro m hm
  have ca : cost sc 4 1023=38 := by
    rw [eval_eq sc 2 4 1023 (by decide)]
    rfl
  rw [ca,split]
  rcases lt_or_ge m 1000 with h|h
  · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,cost0]
    have g:=(localFacts ⟨m,h⟩).1
    change groupLen m≤27 at g
    have s : sc 4=8 := rfl
    simp [block,s]; split_ifs <;> omega
  · have d : m/1000=1 := by omega
    have b : m%1000<23 := by omega
    have g:=(localFacts ⟨m%1000,by omega⟩).2.2.1 b
    change groupLen (m%1000)≤10 at g
    have c : cost sc 5 1=16 := by rw [eval_eq sc 1 5 1 (by decide)];rfl
    have s : sc 4=8 := rfl
    rw [d,c]
    simp [block,s]; split_ifs <;> omega

lemma winner (extra : ℕ → ℕ) : Record (scale extra) 1023373373373373 := by
  let sc:=scale extra
  have p4:=topPeak extra
  have p3:=extend sc 3 _ p4
  have p2:=extend sc 2 _ p3
  have p1:=extend sc 1 _ p2
  have p0:=extend sc 0 _ p1
  change Peak sc 0 1023373373373373 at p0
  intro m hm
  change lengthName sc m < lengthName sc _
  by_cases z:m=0
  · subst m
    have e : cost sc 0 1023373373373373=175 := by rw [eval_eq sc 6 _ _ (by decide)];rfl
    simp [lengthName,e]
  · have h:=p0 m hm
    have H:=cost_pos sc 0 m (by omega)
    simp [lengthName,z]; omega

def certPrefix (n : ℕ) : ℕ := match n with
  | 1 => 0
  | 10 => 3
  | 102 => 101
  | 1023 => 373
  | 10233 => 3373
  | 102337 => 101373
  | 1023373 => 373373
  | 10233733 => 3373373
  | 102337337 => 101373373
  | 1023373373 => 373373373
  | 10233733733 => 3373373373
  | 102337337337 => 101373373373
  | 1023373373373 => 373373373373
  | 10233733733733 => 3373373373373
  | 102337337337337 => 101373373373373
  | _ => 0

def numericLen (sc : ℕ → ℕ) (n : ℕ) := if n=0 then 4 else eval sc 6 0 n - 1
lemma numeric_eq (sc : ℕ → ℕ) (n : ℕ) (hn:n<1000^6) : lengthName sc n = numericLen sc n := by
  simp only [lengthName,numericLen,eval_eq sc 6 0 n hn]
  rfl

lemma boundaryLengths (extra : ℕ → ℕ) :
    lengthName (scale extra) 1023373373373373 = 174 ∧
    lengthName (scale extra) 373373373373373 = 173 := by
  rw [numeric_eq _ _ (by decide),numeric_eq _ _ (by decide)]
  exact ⟨rfl,rfl⟩

lemma noPrefix (extra : ℕ → ℕ) : ¬ ∃ p, Prefix p 1023373373373373 ∧ Record (scale extra) p := by
  rintro ⟨p, ⟨p0,k,k0,hp⟩,R⟩
  have hk:k<16 := by
    by_contra! h
    have a : (10:ℕ)^16≤10^k := Nat.pow_le_pow_right (by decide) h
    have q : 1023373373373373/10^k=0 := Nat.div_eq_of_lt (by omega)
    omega
  subst p
  let sc:=scale extra
  have check : ∀ t : Fin 16, 0 < t.val →
      let u:=1023373373373373 / 10^t.val
      certPrefix u < u ∧ u<1000^6 ∧ numericLen sc u ≤ numericLen sc (certPrefix u) := by
    intro t ht
    fin_cases t <;> first | contradiction | exact of_decide_eq_true rfl
  obtain ⟨hw,hu,hl⟩:=check ⟨k,hk⟩ k0
  have r:=R _ hw
  change lengthName sc _ < lengthName sc _ at r
  rw [numeric_eq _ _ (lt_trans hw hu),numeric_eq _ _ hu] at r
  exact Nat.not_le_of_lt r hl
end OMA.S_oeis_a052362

namespace OMA.S_oeis_a052362

lemma incBound (sc : ℕ → ℕ) (H : ∀ h, 0<h → sc h≤15*h) (h m : ℕ) (hh : 0<h) :
    cost sc h (m+1) ≤ cost sc h m + 15*h+5 := by
  induction m using Nat.strong_induction_on generalizing h with
  | h m ih =>
    rw [split sc h (m+1),split sc h m]
    have rem:=Nat.mod_lt m (by decide : 0<1000)
    by_cases carry : m%1000=999
    · have a : (m+1)%1000=0 := by omega
      have b : (m+1)/1000=m/1000+1 := by omega
      rw [a,b,carry]
      have q:=ih (m/1000) (Nat.div_lt_self (by omega) (by decide)) (h+1) (by omega)
      have nine : groupLen 999=24 := by decide
      simp [block,show h≠0 by omega,nine]
      omega
    · have a : (m+1)%1000=m%1000+1 := by omega
      have b : (m+1)/1000=m/1000 := by omega
      rw [a,b]
      by_cases z : m%1000=0
      · rw [z]; have Hh:=H h hh
        have one : groupLen 1=3 := by decide
        simp [block,one,show h≠0 by omega]; omega
      · have j:=(localFacts ⟨m%1000,rem⟩).2.2.2 (show 0 < m % 1000 by omega) (show m%1000<999 by omega)
        change groupLen (m%1000+1)≤groupLen (m%1000)+4 at j
        simp [block,z,show h≠0 by omega]; omega

lemma record_small (sc : ℕ → ℕ) (r : ℕ) (hr : 0<r) (hR : r<1000) :
    lengthName sc r=groupLen r := by
  unfold lengthName
  rw [if_neg (by omega),split, Nat.mod_eq_of_lt hR, Nat.div_eq_of_lt hR, cost0]
  simp [block,show r≠0 by omega]

lemma threeRecord (sc : ℕ → ℕ) : Record sc 3 := by
  intro m hm
  rw [record_small sc 3 (by decide) (by decide)]
  interval_cases m
  · change 4<groupLen 3; decide
  all_goals rw [record_small sc _ (by decide) (by decide)]; decide

lemma suffixR (q r : ℕ) (hq : 0<q) (hr : r<1000) :
  Suffix r (1000*q+r) := by
  by_cases h : r<10
  · exact ⟨1,by decide,by omega,by omega,by simp; omega⟩
  by_cases h2 : r<100
  · exact ⟨2,by decide,by omega,by omega,Or.inl (by omega)⟩
  exact ⟨3,by decide,by omega,by omega,Or.inl (by omega)⟩

def witness (t : ℕ) := if 373<t then 373 else if 323<t then 323 else if 173<t then 173 else if 123<t then 123 else if 121<t then 121 else if 117<t then 117 else if 113<t then 113 else if 111<t then 111 else if 103<t then 103 else 101
set_option maxHeartbeats 500000 in
lemma finiteTable : ∀ i : Fin 1000, 103 ≤ i.val →
    (0 < witness i ∧ witness i < i ∧ groupLen i ≤ groupLen (witness i)) ∨
    i.val%10=3 ∨ i.val%100=11 ∨ i.val%100=13 ∨ i.val%100=17 ∨ i.val%100=21 := by
    apply groups (Q:=fun n=>103≤n → (0<witness n ∧ witness n<n ∧ groupLen n≤groupLen (witness n)) ∨
      n%10=3 ∨ n%100=11 ∨ n%100=13 ∨ n%100=17 ∨ n%100=21)
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

lemma smallSuffix (sc : ℕ → ℕ) (n : ℕ) (hlo : 103≤n) (hhi : n<1000)
    (h : Record sc n) : ∃ r, Suffix r n ∧ Record sc r := by
  have cases' := finiteTable ⟨n,hhi⟩ hlo
  rcases cases' with ⟨apos,alt,bad⟩ | cases'
  · have H:=h (witness n) alt
    rw [record_small sc _ apos (by omega),record_small sc _ (by omega) hhi] at H
    exact (Nat.not_le_of_lt H bad).elim
  change n%10=3 ∨ n%100=11 ∨ n%100=13 ∨ n%100=17 ∨ n%100=21 at cases'
  have base : ∀ j : Fin 22, j.val∈([11,13,17,21]:List ℕ) →
      (4<groupLen j ∧ ∀ i : Fin j.val,0 < i.val → groupLen i<groupLen j) := by decide +kernel
  have h2 : ∀ r : ℕ, r∈([11,13,17,21]:List ℕ) → n%100=r → ∃ t, Suffix t n ∧ Record sc t := by
    intro r hmem heq
    have hr : 10≤r ∧ r<22 := by simp at hmem; omega
    refine ⟨r,⟨2,by decide,by omega,heq,Or.inl (by omega)⟩,?_⟩
    obtain ⟨u,v⟩:=base ⟨r,by omega⟩ hmem
    intro m hm
    rw [record_small sc r (by omega) (by omega)]
    by_cases hh : m=0
    · subst m; exact u
    · rw [record_small sc m (by omega) (by omega)]
      exact v ⟨m,hm⟩ (show 0 < m by omega)
  rcases cases' with e|e|e|e|e
  · exact ⟨3,⟨1,by decide,by omega,e,Or.inl (by decide)⟩,threeRecord sc⟩
  all_goals exact h2 _ (by decide) e

lemma suffix (sc : ℕ → ℕ) (H : ∀ h,0<h → sc h≤15*h) (n : ℕ) (hn : 103≤n)
  (rec : Record sc n) : ∃ r, Suffix r n ∧ Record sc r := by
  by_cases hs : n<1000
  · exact smallSuffix sc n hn hs rec
  let q:=n/1000
  let r:=n%1000
  have hnq : n=1000*q+r := by dsimp [q,r]; omega
  have hq : 0<q := by dsimp [q]; omega
  have hr : r<1000 := Nat.mod_lt _ (by decide)
  by_cases z : r=0
  · refine ⟨0,?_,by intro m hm; omega⟩
    rw [hnq,← z]; exact suffixR q r hq hr
  have lower : ∀ s,0<s → s<r → groupLen s<groupLen r := by
    intro s spos slt
    have e:=rec (1000*q+s) (by omega)
    rw [hnq] at e
    simp only [lengthName,if_neg (show 1000*q+s≠0 by omega),if_neg (show 1000*q+r≠0 by omega),
      concat sc 0 q s (by omega),concat sc 0 q r hr,block,if_neg (show s≠0 by omega),if_neg z] at e
    omega
  have rne : r≠1 := by
    intro one
    obtain ⟨p, hp⟩:=Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    have e:=rec (1000*p+373) (by omega)
    rw [hnq,hp,one] at e
    have upper:=incBound sc H 1 p (by decide)
    have g1 : groupLen 1=3 := by decide
    have g373 : groupLen 373=27 := by decide
    simp only [lengthName,if_neg (show 1000*p+373≠0 by omega),
      if_neg (show 1000*(p+1)+1≠0 by omega),concat sc 0 p 373 (by decide),
      concat sc 0 (p+1) 1 (by decide),block,if_neg (by decide : 373≠0),if_neg (by decide : 1≠0),
      g1,g373] at e
    change 28+cost sc 1 p-1<4+cost sc 1 (p+1)-1 at e
    omega
  have rne2 : r≠2 := by
    intro two
    have a:=lower 1 (by decide) (by omega)
    rw [two] at a
    have b : ¬groupLen 1<groupLen 2 := by decide
    exact b a
  refine ⟨r,?_,?_⟩
  · rw [hnq]; exact suffixR q r hq hr
  intro m hm
  rw [record_small sc r (by omega) hr]
  by_cases mz : m=0
  · subst m
    change 4<groupLen r
    by_cases rr : r=3
    · rw [rr]; decide
    · have a:=lower 3 (by decide) (by omega)
      have b : groupLen 3=5 := by decide
      omega
  · rw [record_small sc m (by omega) (by omega)]
    exact lower m (by omega) hm
end OMA.S_oeis_a052362

namespace OMA.S_oeis_a052362

lemma cost_congr (a b : ℕ → ℕ) (d h n : ℕ) (hn : n<1000^d)
    (eq : ∀ j, h≤j → j<h+d → a j=b j) : cost a h n=cost b h n := by
  induction d generalizing h n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n; simp [cost0]
  | succ d ih =>
    rw [split, split b]
    have H : h<h+(d+1) := by omega
    have B : block a h (n%1000)=block b h (n%1000) := by simp only [block, eq h le_rfl H]
    rw [B, ih]
    · exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    · intro j l u; exact eq j (by omega) (by omega)

lemma agree (extra : ℕ → ℕ) (n:ℕ) (hn:n<1000^102) :
  lengthName (scale extra) n=lengthName (scale (fun _=>0)) n := by
  unfold lengthName
  have h : cost (scale extra) 0 n=cost (scale (fun _=>0)) 0 n := by
    apply cost_congr _ _ 102 _ _ hn
    intro j _ u; unfold scale; split_ifs <;> omega
  rw [h]

lemma record_agree (extra : ℕ → ℕ) (n:ℕ) (hn:n<1000^102) :
  Record (scale extra) n ↔ Record (scale (fun _=>0)) n := by
  unfold Record
  constructor <;> intro f m hm <;> have h:=f m hm
  · rwa [agree extra m (by omega),agree extra n hn] at h
  · rwa [agree extra m (by omega),agree extra n hn]

theorem result : Statement := by
  refine ⟨fun e=>⟨winner e,noPrefix e⟩,?_,?_⟩
  · intro extra H
    exact suffix _ (fun h hh=>scaleBound extra h hh H)
  · intro extra n hn lo rec
    have H : ∀ h,101<h → (0:ℕ)≤15*h := fun _ _=>Nat.zero_le _
    obtain ⟨r,suf,rrec⟩ := suffix _ (fun h hh=>scaleBound (fun _=>0) h hh H)
      n lo ((record_agree _ _ hn).mp rec)
    obtain ⟨k,hk,hle,heq,can⟩:=suf
    have hr : r < n := by
      have H':=Nat.mod_lt n (pow_pos (by decide : 0 < (10:ℕ)) k)
      omega
    exact ⟨r,⟨k,hk,hle,heq,can⟩,(record_agree _ _ (by omega)).mpr rrec⟩
end OMA.S_oeis_a052362

theorem OMA.solution : type_of% @OMA.S_oeis_a052362.main := OMA.S_oeis_a052362.result
