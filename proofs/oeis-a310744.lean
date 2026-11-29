import OMAStatements.S_oeis_a310744
-- Credit: @LordMike. Shortened from the proof by @jleguina.

namespace OMA.S_oeis_a310744






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 8

/-- Field k of the B-bit fields packed in the natural number T. -/
def γ (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def aZ (T B off k : ℕ) : ℤ := (γ T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 586406201480
  | 1 => 673734673205
  | 2 => 600452912180
  | 3 => 517973051511
  | 4 => 527152276805
  | 5 => 595853862486
  | 6 => 449271465830
  | 7 => 522572101205
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 10) : ℤ := aZ 444691290230 4 8 i.val

def Bc (i : Fin 10) : ℤ := aZ 747035308580 4 8 i.val

def Cc (s : Fin 8) (i : Fin 10) : ℤ := aZ (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def AcN (i : ℕ) : ℕ := γ 444691290230 4 i

def BcN (i : ℕ) : ℕ := γ 747035308580 4 i

def CcN (s i : ℕ) : ℕ := γ (CcT s) 4 i

theorem bθ (i : Fin 10) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem bρ (i : Fin 10) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem bχ (s : Fin 8) (i : Fin 10) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem bU (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem bY (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem bü (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem bV (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem bè (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem bñ (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem bé (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem bW (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem bä (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem bT (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem m (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [bU v, bY v, bü v, bV v, bè v, bñ v, bé v, bW v, bä v, bT v]

theorem bR (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem χ (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  bR v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem δ {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem bm (v : V) : ∃ i, F v = pot v i :=
  δ (δ (δ (δ (δ (δ (δ (δ (δ (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem aj : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem bJ : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem Y (e : Fin 8 × Fin 8 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases bJ e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem aN (x y : ℤ) (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 10) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply χ
    intro j
    have hs := (aj e he j).1
    have hu := m (x, y, e.1) j
    rw [aN x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply χ
    intro j
    have hs := (aj e he j).2
    have hu := m (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [aN x y e j] at hu
    omega

theorem aχ (v w : V) (ca : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := χ w (F v - 1) h
  have hl := lip w v ca.symm
  omega

theorem aγ {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bj {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem aJ {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem bL (x y : ℤ) (s : Fin 8) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- Certificates of the far facts, the same for every class: for maximal facet i and a facet j not
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 10 + j give the facts pot k1 ≤ pot i,
pot k2 ≤ pot i, 11 ≤ pot i and pot i ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fdN (i j f : ℕ) : ℕ := γ 268860624373473972294404262116045928403003137601743326643968991525689790733138520648643797917892560231633793974941952776643790596636185387419714063642039667738851337539334854371255117476495127058718894964712997835460237271478797564371145949082809376553893495099304002706514654215804218004441572265033718587369314501975083073146511531189098107785076030807968587211063136847855427784750257868236374966855962746962236121508155613869433805620622165036472358777485489821146041504768285064923197625721087802212419404709922080839228708023300306409873193011387726371621192904555867948951796237726283330374055635751634260895236338710194190826794640763213381636983839927917769156227625523895136542655835872861980232603422778764016121105149619219048860990368717386041735976238406165167764650322717626905911670795842688120846180133869678672473284706798057212801130990906410979501117015038067998720 5 ((i * 10 + j) * 6 + f)

def fd (i j : Fin 10) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 0 % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 1 % 10, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 10) : ℤ := fd i j 2

def fm2 (i j : Fin 10) : ℤ := fd i j 3

def fm0 (i j : Fin 10) : ℤ := fd i j 4

def fmj (i j : Fin 10) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 10 + j. -/
def ah (p : ℕ) : ℕ := γ 1237896852819680453504307200 3 p

def aü (p : ℕ) : ℕ := γ 1038747742858818385770777817 3 p

def dxv (p : ℕ) : ℕ := γ 456662665454309649 2 p

def dyv (p : ℕ) : ℕ := γ 384307168202282580 2 p

def ô (p j : ℕ) : ℕ := γ 8035292602420881618060354349048928879041204162232005646853320648336933887840440650806658123425650639761235319942436347895871777755869010086501580614969411305106439460868158492605779387859859764709297862083308031715620861555744065292184646027638533052926930478639333646627855217959785635203413907162882765524225833576638942192686913933369808792550794208535484825 4 (p * 10 + j)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (ô p j.val : ℤ) - 8

theorem bz (p : ℕ) (j : Fin 10) (h : ô p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem aä (p : ℕ) (j : Fin 10) (c : ℕ) (h : ô p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 10) : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 10) : Fin 10 := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def Z (i j : Fin 10) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel Z := fun i j => by unfold Z; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 8). -/
def aé (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 10) + fdN i j 3 * AcN (fdN i j 1 % 10) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 10) + fdN i j 3 * BcN (fdN i j 1 % 10) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def bτ (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 10) + fdN i j 3 * CcN s (fdN i j 1 % 10) + fdN i j 5 * CcN s i +
      fdN i j 4 * 19)

/-- j is i or a neighbor of i around the growth polygon. -/
def ρ (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

def bβ : Bool := (List.range 10).all fun i => (List.range 10).all fun j => ρ i j || aé i j

def aX : Bool :=
  (List.range 8).all fun s => (List.range 10).all fun i => (List.range 10).all fun j => ρ i j || bτ s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 8, dx = dxv - 1). -/
def bω : Bool :=
  (List.range 30).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = ah p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = aü p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 10).all fun j =>
      ô p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (ah p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (aü p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def é (s : Fin 8) (i j : Fin 10) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (11 - Cc s i)

/-- Beyond F = 10, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 8) (i j : Fin 10) (hc : é s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 10 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact bL x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 11 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (aγ (m _ _) h) (aγ (m _ _) h) (aJ hc') (bj hF h)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem aà (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem ä (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- Descent rules beyond F = 10, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 10 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def bZ (s : ℕ) : ℕ :=
  match s with
  | 0 => 1104066875259448720754207414536297857011207119680478915325383598192908040227799265368908415378458564782292128273602770910027986162355181610812352084714697999330470852796090717564843532659396090088945489356704768338459180808351442068181337302677385119229092390160006004175840497862527892785518108871719050569733840450424408643123620681664469265178405213859508997140899866422616111375794278012928750755531150227329550231962878736346780177323726322913356389218797238979035697952037054815880162041939306516892976380409955223491539977818302500554872941362222757462340337932953604228744692994703394382708681470626934082182668009872304476964056009580869295980133875068113223452059915735950356654352634629388990635002894820699835831807776350307530943145513281526178131645520111024210485091571941626308867979250063877904721452933017256744652276338350714045114071547974041314269633312818249658951058076012189979161181584863870964209239907310006161436947992822913635542218135798575925408
  | 1 => 1104066887405562127799829804201323081965582240533811838635903469693371167343111095367923390634973102794441125127891432038485167974661707941581371000703976633325011415587765410105665605553768252635757498893198066208605402103316419380367618027579654793839623219198126119946072885912644297033788204026474368809877321926469782303721160482231410649194069276011918566174086245230956578632793171286469050051241309688604098581377150718293105861308160618013639283952921720003454021946664610187366964115013841540111153529926635103986959944882525887860778588945205602322205679678089743601695012031532060823282699526307786953930225636841085480544504856112964808458503282908973092067846542377514727517888627100670336741446161019132176304799856605743792626898337403353610951944879310478966877950020711979524339334115152825515724666919434262030002608788913378035246795219506960025088000812299509372838188341566342502999115304960771413171999381212215769318588398266358985431091217872804038689
  | 2 => 1104066891454266596815037267423426830210240819181524267370077663255743535798507451949923860635290594547146944325325543424391762137691268923908659747132784146038238543327261138005996912913183894278214076812070183895398311518384792377032316231284517824492185205365338017185558697598789535744717761091332307062948611328062795490872468008380327181156646462746260406042350343490034965680186485077558249303358961743467391401024819872197620110404752769181447005694236862062935696958643797933793060902478444874044416276586604525484314702655564882756159543194672614092457535123767383324893128333128311723986791223558282975349856976300236982921207301680086342279995833589054832190674293234154902545911807401284300478693038172272512186871734216781883288623474054345639096029600348845149426842926258277550832480898635656934511986488483554926062791854399719474880210684885391717178553701103824587515757701798436874649524086284238710758976907818320642722628917019133022768782860352269453856
  | 3 => 1104066897527323300337848462255510769427571904606486409145487589788077111340956377619095885682716860093276067174524765491745230746893880239267504511766235976654064129714101225849160318654006593603587823697947887349917872524848953871799614359625425296995568370393126454530733162133730713983378543279853960387143327005670758741572886227594612159287351507750565399075297734463676177742971568049851242460862431298626195224682279453751074371825080103358665036917502870051419238701129300948441200075222915690952601146365919050952340065254094659197543346718121021604017393511018381468461953577509361723550975443216321886499126239902669365816143183102233658015054003841357491697898630905986250520377740767474076105708965266130535822155753159677888954603405844915970138619680543185264837835465649499971543055169461980326826313857913191501386380790450925157764460525763821246298638488766696863396821369172485528659987020123248503941961555936657328790943920357320733411151617186695613280
  | 4 => 1104066907649084472875867120309698456889561568679160979655071709882783055338801659870268380730460617392111009221158098945005293531669236690629186391831237491240118091942024781130101977171624957652926850472582184021536764173323309153590753435884039295764803084469879382662402410321620940054373534978373374736582389751298525845962436546049905802473974455500900307663285725338369377229071193695614691485316206864661499975891199811243852931665578460406675595496792587563456176291212683855771132159413407343593703694471540965783174490596743034624308849419280086642789965212540606265120486004356040041086341551544567687842036990270647230134508434048618281006469793585188579826966650005273395236200111559479746785395670147953029654830297180871201391829459046010723973145339306470829653808372493583519631691532538415369260792751658679756589186087174324470638060226724955389159124207451749121751405248704233235107087727107014065052633832646291095739955384374675592920128270105913247777
  | 5 => 1104066913722141176398678315143068415886480793160050923017216735237347317976819056042781607455663835783288074725459739643142590893083433968659798025574572676362702163761989837117217722813577485108755251440264832263133095765060417439681812475079163403112080337090377764621559036136784781585775083727060655264380702938235598106197246208432583825881053127110807546388644293436794027976042776011536558210669440665430649559467800619035011473520758361520297251244189308128454781229867073661377220500111784530746924543753226002464739623144633511548983600647068404681971887619795059133830286796623077307585223462202476543125643140975126814058213889777635901164019227373143914237013808729633585278609745202631835677434902907108767261988408764573243111034870506280483674661501271298193372940447456175216582623232792732864420074489365100469781820268564428724122812044447231055441706507450302091347056616513614564620021020977605028360872641762372332177816295522693315025043302814631202016
  | 6 => 1104066923843902348936696973196398756828745031195440292470406302034312565735354111472144372806850629070246798028746559188165721642328648147766026986939472604256307108742509513214198689368219210214570343696134133286054308337438836284130586001616108384307389574974704927264736175471740617384353787213244251612423771655305452692327331978032268892413575952732471859121330496165090034108458788395621895660032539090554376783119891118998101729454188108333903551352224490725404261232065859998370659306232728219158690207913806030857011057914061223132746070066549486698520848659316031010969457470350244482012845911212457787762537743319296709175632547039729612786215384937200975283121074887369411821332961916179093485222647553732369724588066266320859269792529840472455300708942493772550976191676566382856742653223228829477840037155887668464831285896575465113574057354821444651425974040427107392971601912544154303359227978723546239741231028147935555447023735161773586479451573039931770913
  | 7 => 1104066931941311286967111899640177580058199475472222549408414117215537950903808992230160174205070976484753409374107053763080348653176308090829927321362462487623222252548965105903549980198118584671533721193065413800182856504372616324350029509537220292147459001474440673492793495140058369775232380041723983899550785756687860515431492381203366786833489290906292115695721791225378736034364363329751702363423926372791107606679493989989601149382779483345925467159467753271281522502183821032221728615169271730515791842649023000071419547707419280971958014320447289847600190395030507949365827756073125618130411259377215919381730647311110544341882682677213265988082486253466488742086055428409489697606567982176588190734912582322182321246174931782533941444834619892453490113261641037984825519438803617507272851698226059501377868121234819107007798267675358676631487748567469035175286459694962632514672829537331108990594382344249986424652163894771970305580136903950103173474400989052276512
  | _ => 0

def rd (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  aZ (bZ s.val) 6 32 (((i.val * 3 + c1.val) * 3 + c2.val) * 6 + f)

def rk (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def añ (s : Fin 8) (i : Fin 10) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 30 ∧ ah (re s i c1 c2) = s.val ∧ ô (re s i c1 c2) i.val + 1 ≤ 8 ∧
      ô (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ ô (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 10)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules. -/
theorem ε : bβ = true ∧ aX = true ∧ bω = true ∧ (∀ s i c1 c2, añ s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem bn (s : Fin 8) (i j : Fin 10) (hij : Z i j) : é s i j := by
  have hn : ρ i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 10 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 9) % 10 := fun h => h3 (Fin.ext h)
    simp only [ρ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := ε.1
  have hc := ε.2.1
  unfold bβ at hxy
  unfold aX at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [aé, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [bτ, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [é, fm1, fm2, fmj, fm0, fd, bθ, bρ, bχ, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem bB (p : ℕ) (hp : p < 30) :
    ah p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := ε.2.2.1
  unfold bω at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (dxv p : ℤ) - 1 := by omega
  have ey : dy = (dyv p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, bθ, bρ, bχ, h1, h2]
  linear_combination hN

theorem bp (p : ℕ) (hp : p < 30) :
    (E.getD p (0, 0, 0, 0)).1.val = ah p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = aü p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := ε.2.2.1
  unfold bω at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem aa (x y : ℤ) (s : Fin 8) (i : Fin 10) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 10)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 10 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem U (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 10 every vertex has a neighbor where F is one less. -/
theorem bk (s : Fin 8) (i : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 10 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := m (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := m (x, y, s) (prv i); omega
  have hv := ε.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := aà _ p1
  have q2 := aà _ p2
  unfold añ at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨à, bv, hdi, hdn, hdp⟩ := hv
    have hdi := bz _ _ hdi
    have hdn := aä _ _ _ hdn
    have hdp := aä _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := bB _ à
    have br : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ à]
      exact List.getElem_mem à
    rw [hdl] at hdi hdn hdp
    rw [hs0] at bv
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at br bv hdi hdn hdp
    have hs : e.1 = s := Fin.ext bv
    have ha := Y e br x y
    rw [hs] at ha
    refine ⟨_, ha, aχ _ _ ha (fun j => ?_)⟩
    have hsh := aN x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (aj e br j).1
    have hj := m (x, y, s) j
    by_cases hji : j = i
    · subst hji
      omega
    by_cases hjn : j = nxt i
    · subst hjn
      omega
    by_cases hjp : j = prv i
    · subst hjp
      omega
    have hna : Z i j := ⟨hji, hjn, hjp⟩
    have := far s i j (bn s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 10
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (aa x y s i _ _ _ _ _ hu0 ha hb hc (ä _ p1 hc1) (ä _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := ä _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (U x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := ä _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (U x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem bc (v : V) (hF : 10 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := bm (x, y, s)
  exact bk s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem l (x y : ℤ) (s : Fin 8) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

theorem aν (x y : ℤ) (hF : F (x, y, 0) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 0) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 0 2 9 0 10 2 6 0 1 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 0 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 0 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 0 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aH (x y : ℤ) : 0 ≤ F (x, y, 0) := by
  by_contra hc
  have u := fun k => (m (x, y, 0) k).trans (show F (x, y, 0) ≤ -1 by omega)
  exact l x y 0 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aD (x y : ℤ) (hF : F (x, y, 1) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 1) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 1 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 1 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 1 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 1 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aV (x y : ℤ) : 0 ≤ F (x, y, 1) := by
  by_contra hc
  have u := fun k => (m (x, y, 1) k).trans (show F (x, y, 1) ≤ -1 by omega)
  exact l x y 1 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aζ (x y : ℤ) (hF : F (x, y, 2) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 2) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 2 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 2 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 2 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 2 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aK (x y : ℤ) : 0 ≤ F (x, y, 2) := by
  by_contra hc
  have u := fun k => (m (x, y, 2) k).trans (show F (x, y, 2) ≤ -1 by omega)
  exact l x y 2 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aκ (x y : ℤ) (hF : F (x, y, 3) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 3) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 3 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 3 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 3 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 3 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aφ (x y : ℤ) : 0 ≤ F (x, y, 3) := by
  by_contra hc
  have u := fun k => (m (x, y, 3) k).trans (show F (x, y, 3) ≤ -1 by omega)
  exact l x y 3 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aε (x y : ℤ) (hF : F (x, y, 4) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 4) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 4 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 4 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 4 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 4 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aL (x y : ℤ) : 0 ≤ F (x, y, 4) := by
  by_contra hc
  have u := fun k => (m (x, y, 4) k).trans (show F (x, y, 4) ≤ -1 by omega)
  exact l x y 4 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aC (x y : ℤ) (hF : F (x, y, 5) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 5) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 5 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 5 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 5 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 5 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aE (x y : ℤ) : 0 ≤ F (x, y, 5) := by
  by_contra hc
  have u := fun k => (m (x, y, 5) k).trans (show F (x, y, 5) ≤ -1 by omega)
  exact l x y 5 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aF (x y : ℤ) (hF : F (x, y, 6) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 6) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 6 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 6 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 6 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 6 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aW (x y : ℤ) : 0 ≤ F (x, y, 6) := by
  by_contra hc
  have u := fun k => (m (x, y, 6) k).trans (show F (x, y, 6) ≤ -1 by omega)
  exact l x y 6 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

theorem aσ (x y : ℤ) (hF : F (x, y, 7) ≤ 10) : -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, 7) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact l x y 7 1 9 0 10 2 6 0 1 0 7 14 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 7 4 7 0 10 6 2 0 (-1) 0 7 12 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 7 2 0 0 10 1 0 0 0 1 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)
  · exact l x y 7 7 0 0 10 1 0 0 0 (-1) 3 6 (by decide +kernel) (u _) (u _) (u _) (by omega)

theorem aη (x y : ℤ) : 0 ≤ F (x, y, 7) := by
  by_contra hc
  have u := fun k => (m (x, y, 7) k).trans (show F (x, y, 7) ≤ -1 by omega)
  exact l x y 7 4 9 0 (-1) 2 2 0 0 0 0 0 (by decide +kernel) (u _) (u _) (u _) (by norm_num)

/-- Every vertex with F at most 10 lies in the cells |x| ≤ 6, |y| ≤ 2. -/
theorem ba (x y : ℤ) (s : Fin 8) (hF : F (x, y, s) ≤ 10) :
    -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 :=
  cls (fun s => F (x, y, s) ≤ 10 → -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2)
    (aν x y) (aD x y) (aζ x y) (aκ x y) (aε x y) (aC x y) (aF x y) (aσ x y) s hF

theorem μ (v : V) : 0 ≤ F v :=
  cls (fun s => 0 ≤ F (v.1, v.2.1, s)) (aH v.1 v.2.1) (aV v.1 v.2.1) (aK v.1 v.2.1) (aφ v.1 v.2.1) (aL v.1 v.2.1) (aE v.1 v.2.1) (aW v.1 v.2.1) (aη v.1 v.2.1) v.2.2

/-- For the cell (a - 6, b - 2) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def ζ (a b s : ℕ) : ℕ := 223043778591879214785575853201050904943104316206433462259519535248507083490825554647835654253665735083439872780081158076303737096990942077645434366076694146325520121543753908748201562683482688440946510870566636683749211569131109466343081217694775831518544534232659789714697955844863782911473467354365444883460209990382389736719963054902528688814728447283712754466047877314454117223628280584288802781293845948200910778302577059953208265176142197475850782505263714522207475255823055322881651664204066078597807658754107750008625001434052654254148349949430797515091363793779521687079778741232435419585288807593823525905611330714296523666190442155742341558625063993696033977600753495766466560 >>> (5 * ((a * 5 + b) * 8 + s)) % 2 ^ 5

/-- The near box in natural numbers: at the cell (a - 6, b - 2) and class s, potential i plus
20 + 2 a + 6 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 10) : ℕ :=
  γ 4886639120 4 i.val * a + γ 600433758210 4 i.val * b + γ 1330064170520839269238296699563892066550816745510506402575297242688525341654582206144826821033882921659667500634481150153383535583395688894040488 6 (s * 10 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)

theorem bσ : ∀ s : Fin 8, ∀ i : Fin 10, (γ 4886639120 4 i.val : ℤ) = Ac i + 2 ∧
    (γ 600433758210 4 i.val : ℤ) = Bc i + 6 ∧
    (γ 1330064170520839269238296699563892066550816745510506402575297242688525341654582206144826821033882921659667500634481150153383535583395688894040488 6 (s.val * 10 + i.val) : ℤ) = Cc s i - Ac i * 6 - Bc i * 2 + 20 := by
  decide +kernel

theorem bK (a b : ℕ) (s : Fin 8) (i : Fin 10) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 6, (b : ℤ) - 2, s) i + (20 + 2 * a + 6 * b) := by
  obtain ⟨h1, h2, h3⟩ := bσ s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem bx (a b : ℕ) (s : Fin 8) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 6, (b : ℤ) - 2, s) + (20 + 2 * a + 6 * b) := by
  simp only [FN, F, Nat.cast_max, bK, max_add_add_right]

/-- Every vertex of the box with F at most 10, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (2 + 6) 1 = FN + 2 dx' + 6 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def aâ : Bool :=
  (List.range 13).all fun a => (List.range 5).all fun b => (List.range 8).all fun s =>
    Nat.blt (30 + 2 * a + 6 * b) (FN a b s) || (a == 6 && b == 2 && s == 0) ||
      (Nat.blt (ζ a b s) 30 && ah (ζ a b s) == s && Nat.ble 1 (a + dxv (ζ a b s)) &&
        Nat.ble 1 (b + dyv (ζ a b s)) &&
        FN (a + dxv (ζ a b s) - 1) (b + dyv (ζ a b s) - 1) (aü (ζ a b s)) + 1 + 8 ==
          FN a b s + 2 * dxv (ζ a b s) + 6 * dyv (ζ a b s))

theorem aG : aâ = true := by
  decide +kernel

theorem aQ (v : V) (hF : F v ≤ 10) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := ba x y s hF
  have h := aG
  unfold aâ at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 6).toNat (by omega) (y + 2).toNat (by omega) s.val s.isLt
  have ex : (((x + 6).toNat : ℕ) : ℤ) - 6 = x := by omega
  have ey : (((y + 2).toNat : ℕ) : ℤ) - 2 = y := by omega
  generalize (x + 6).toNat = a at h' ex
  generalize (y + 2).toNat = b at h' ey
  have fv := bx a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨à, hs⟩, hdx⟩, hdy⟩, hfe⟩
  · have c1 := (Nat.cast_lt (α := ℤ)).mpr h1
    push_cast at c1
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 0 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := bp _ à
    have he : E.getD (ζ a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ à]
      exact List.getElem_mem à
    rw [← e2] at hfe
    generalize E.getD (ζ a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := Y _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := bx (a + dxv (ζ a b s.val) - 1) (b + dyv (ζ a b s.val) - 1) s2
    have cw1 : (((a + dxv (ζ a b s.val) - 1 : ℕ) : ℤ)) - 6 = x + dx := by omega
    have cw2 : (((b + dyv (ζ a b s.val) - 1 : ℕ) : ℤ)) - 2 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem cd (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 10
  · exact aQ v hF hv
  · exact bc v (by omega)

theorem ξ {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (bê : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (bν : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := bν v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := bν v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := bê _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is the largest facet potential. -/
theorem bδ (v : V) : G.dist v0 v = (F v).toNat := by
  apply ξ G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := μ w
    have := μ u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := cd v hv
    refine ⟨w, hw, ?_⟩
    have := μ w
    show (F w).toNat + 1 = (F v).toNat
    omega


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 5 the other facets lie below by Farkas certificates (`cf1` .. `cf0`: the
gradient part is checked once by `certG_ok`, the constant part for every class by `certC_ok`). So
each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor quotients
(`cnt_eq_S`), and shifting n by 24 moves every quotient by an integer (`inner_shift`, `S_shift`).
The tables are fields of natural numbers (`ctab`), which the kernel reads in constant time. The
section lives in the namespace `Count`; `gf`, `recur`, `controls` and `a_step` (and `a_closed` for
a short period) are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T (a table entry plus its offset). -/
def β (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def gcV (k : ℕ) : ℕ := β 298132362 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := β 27280 2 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 1

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := β 530370073860 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 6

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := β 289168 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := β 627781 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 10) : ℤ := beN i.val

theorem ñ : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

theorem ö : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 8) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem ar (s : Fin 8) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem bu (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (ñ i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem ay (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := ñ i
  simp only [pot]
  rw [h1, h2]
  ring

theorem bη (s : Fin 8) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (ñ i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem σ (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := m v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := bR v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (σ v)

theorem aw (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (σ v), fun j hj =>
    lt_of_le_of_ne (m v j) (Fin.find_min (σ v) hj)⟩

theorem bC (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact aw v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := aw v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem bζ (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem ω (v : V) (i : Fin 10) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [bC]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := m v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (bζ _).1)
    have hF : F v = n := le_antisymm (χ v n h3) (h1 ▸ m v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (5 ≤ pot_i) is a contradiction, for every class. -/

def bκ (k : ℕ) : ℕ := β 4191426962816692481438959986263813632009035043982985364798359222352162209177861916138111051631014420230674131319853056 4 k

def bQ (k : ℕ) : ℤ := (bκ k : ℤ)

def cf1 (i : Fin 10) (j : Fin 10) : ℤ := bQ (j.val + 10 * i.val)

def bμ (k : ℕ) : ℕ := β 714200667518355835791709474011376249254679030263288384899783692430018522771815352205640697431801801251007217338336768 4 k

def bP (k : ℕ) : ℤ := (bμ k : ℤ)

def cf2 (i : Fin 10) (j : Fin 10) : ℤ := bP (j.val + 10 * i.val)

def bξ (k : ℕ) : ℕ := β 14059276899238767382224815160559342927061193394916648814739740118502354605076051003227392 3 k

def bN (k : ℕ) : ℤ := (bξ k : ℤ)

def cf3 (i : Fin 10) (j : Fin 10) : ℤ := bN (j.val + 10 * i.val)

def bφ (k : ℕ) : ℕ := β 8759745109709463813531072499169651139431913892793020546000 2 k

def bM (k : ℕ) : ℤ := (bφ k : ℤ)

def cf0 (i : Fin 10) (j : Fin 10) : ℤ := bM (j.val + 10 * i.val)


/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def aξ (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The class constants Cc s i, packed for the kernel. -/
def cTV (k : ℕ) : ℕ := β 587987157772600707245122703934903217325476943151645361202281661554808472759340476014207736042837 4 k

def cTN (k : ℕ) : ℤ := (cTV k : ℤ) - 5

def cT (s : Fin 8) (i : Fin 10) : ℤ := cTN (i.val + 10 * s.val)

theorem L : ∀ s : Fin 8, ∀ i : Fin 10, cT s i = Cc s i := by
  decide +kernel

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def bA (s : Fin 8) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (5 - cT s i)

instance (i j : Fin 10) : Decidable (aξ i j) := by
  unfold aξ; infer_instance

theorem bd : ∀ i j : Fin 10, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → aξ i j := by
  decide +kernel

/-- j is i or a neighbour of i around the growth polygon. -/
def ρ (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

/-- certC in natural numbers, for the kernel: Cc = cTV - 5, the negative terms moved across; the
previous facet of i is (i + 9) % 10, the next one (i + 1) % 10. -/
def ax (s i j : ℕ) : Bool :=
  Nat.blt ((bκ (j + 10 * i) + bμ (j + 10 * i) + bφ (j + 10 * i)) * cTV (i + 10 * s) +
      bξ (j + 10 * i) * cTV (j + 10 * s))
    (bκ (j + 10 * i) * (cTV ((i + 9) % 10 + 10 * s) + (if (i + 9) % 10 < i then 1 else 0)) +
      bμ (j + 10 * i) * (cTV ((i + 1) % 10 + 10 * s) + (if (i + 1) % 10 < i then 1 else 0)) +
      bξ (j + 10 * i) * cTV (i + 10 * s) + bφ (j + 10 * i) * 10)

def aç : Bool :=
  (List.range 8).all fun s => (List.range 10).all fun i => (List.range 10).all fun j =>
    ρ i j || ax s i j

theorem aθ : aç = true := by
  decide +kernel

theorem bg : ∀ i : Fin 10, (i - 1).val = (i.val + 9) % 10 := by decide +kernel

theorem bh : ∀ i : Fin 10, (i + 1).val = (i.val + 1) % 10 := by decide +kernel

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem bf (s : Fin 8) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    bA s i j := by
  have a1 := bg i
  have a2 := bh i
  have hn : ρ i.val j.val = false := by
    have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
    have n2 : j.val ≠ (i.val + 1) % 10 := fun h => e3 (Fin.ext (h.trans a2.symm))
    have n3 : j.val ≠ (i.val + 9) % 10 := fun h => e1 (Fin.ext (h.trans a1.symm))
    simp only [ρ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨n1, n2⟩, n3⟩
  have hc := aθ
  unfold aç at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hk
  simp only [ax, Nat.blt_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
    cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
    cf3 i j * (cT s i - cT s j) + cf0 i j * (5 - cT s i)
  simp only [cf1, cf2, cf3, cf0, bQ, bP, bN, bM, cT, cTN, Fin.lt_def, a1, a2]
  push_cast at ck ⊢
  ring_nf at ck ⊢
  linarith

theorem bq (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem aδ (s : Fin 8) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 8) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem η (s : Fin 8) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [ar, Rb]
  constructor <;> intro h <;> linarith

theorem â (s : Fin 8) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (ö i).1, mul_comm]

theorem ê (s : Fin 8) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(ö i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem bψ (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := ñ i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem bw (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := ñ i
  rw [Dm, h1, h2]
  ring

theorem ψ (s : Fin 8) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [ar, bψ, bw, aδ s i n hd]
  ring

/-- From n = 5 on, the points of the interval [lo, hi] are the piece. -/
theorem aψ (s : Fin 8) (i : Fin 10) (n u : ℤ) (hn : 5 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := ψ s i n u hd
  have hh := (η s i (i - 1) n u).2 ((â s i n u).1 h2)
  have hk := (η s i (i + 1) n u).2 ((ê s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := bd i j e1 e2 e3
  have cc := bf s i j e1 e2 e3
  simp only [bA, L] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (bζ (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact bq (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 5 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 5)) (1 * n + 5) ×ˢ
    (Finset.Icc (-(1 * n + 5)) (1 * n + 5) ×ˢ Finset.univ)

theorem θ : ∀ s : Fin 8, ∀ j : Fin 10, -5 ≤ Cc s j ∧ Cc s j ≤ 5 := by decide +kernel

/-- Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/
theorem aP : 2 * Ac 4 + 1 * Ac 5 = 6 ∧ 2 * Bc 4 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 2 * Ac 9 = (-6) ∧ 1 * Bc 0 + 2 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 6 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-6) := by
  decide +kernel

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem af (x y : ℤ) (s : Fin 8) :
    6 * x ≤ 3 * F (x, y, s) + 15 ∧
    6 * (-x) ≤ 3 * F (x, y, s) + 15 ∧
    6 * y ≤ 1 * F (x, y, s) + 5 ∧
    6 * (-y) ≤ 1 * F (x, y, s) + 5 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := aP
  have e0 : 2 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      6 * x + 2 * Cc s 4 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := m (x, y, s) 4
  have r0 := m (x, y, s) 5
  have k0 := θ s 4
  have l0 := θ s 5
  have e1 : 1 * pot (x, y, s) 0 + 2 * pot (x, y, s) 9 =
      6 * (-x) + 1 * Cc s 0 + 2 * Cc s 9 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := m (x, y, s) 0
  have r1 := m (x, y, s) 9
  have k1 := θ s 0
  have l1 := θ s 9
  have e2 : 1 * pot (x, y, s) 7 + 0 * pot (x, y, s) 7 =
      6 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := m (x, y, s) 7
  have r2 := m (x, y, s) 7
  have k2 := θ s 7
  have l2 := θ s 7
  have e3 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 =
      6 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := m (x, y, s) 2
  have r3 := m (x, y, s) 2
  have k3 := θ s 2
  have l3 := θ s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem aö (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := af x y s
  have h0 := μ (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 8) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem bl (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 5 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (ω v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, ay, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (ñ i).2.2.1)]
      have hv' := bu v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [ê, ← η, ← hv']
        exact h2 (i + 1)
      · rw [â, ← η, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := aψ s i n u hn hd h1 h2
      have hv := (ω (par s i (lev s i n) u) i n).2 ⟨ψ s i n u hd, hp⟩
      exact ⟨aö _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (ω v i n).1 hv
    apply hd
    rw [← hs, ← h1, ay, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def κ (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem az (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 5 ≤ n) :
    (PF s i n).card = (κ s i n).toNat := by
  rw [bl s i n hn, κ]
  split_ifs
  · rw [Finset.card_image_of_injective _ (bη s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem ak (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨aö v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem aβ (n : ℤ) : cnt n = ∑ p : Fin 8 × Fin 10, (PF p.1 p.2 n).card := by
  rw [ak, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 8 × Fin 10, κ p.1 p.2 n

/-! Shifting n by 24 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := β 448764368917260 5 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := β 58360650089 4 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 9

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := β 1032795916150 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 3

def mk (i : Fin 10) : ℤ := mkN i.val

theorem bo : ∀ i : Fin 10, (24 : ℤ) = gc i * Lq i ∧
    24 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    24 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem D (s : Fin 8) (i : Fin 10) (n : ℤ) :
    κ s i (n + 24) = κ s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := bo i
  have hg := (ñ i).2.2.1
  have hx : n + 24 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 24 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 24) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 24) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 24) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [κ, κ, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (ö i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(ö i).2]))]
    ring
  · ring

/-- The growth of S over one period, from the residue of n mod 6 = gc i * lgq i. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 8 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem bγ (n : ℤ) : S (n + 24) = S n + Gs n := by
  simp only [S, Gs, D, Finset.sum_add_distrib]

def bâ (k : ℕ) : ℕ := β 507100275 3 k

def bô (k : ℕ) : ℤ := (bâ k : ℤ)

def lgq (i : Fin 10) : ℤ := bô i.val

theorem bà : ∀ i : Fin 10, (6 : ℤ) = gc i * lgq i := by
  decide +kernel

theorem ai (x q : ℤ) : Gs (x + 6 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 6 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (lgq r.2 * q) := by
    linear_combination q * bà r.2
  rw [e, Int.add_mul_emod_self_left]

theorem av : ∀ i : Fin 10, 0 ≤ mh i + mk i := by decide +kernel

/-- The growth of the piece with index c = i + 10 s, read by the kernel from the tables. -/
def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then mhN (c % 10) + mkN (c % 10) else 0

theorem bF (s : Fin 8) (i : Fin 10) (n : ℤ) :
    gsN (i.val + 10 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [gsN, h, ← L]
  rfl

def GsN (n : ℤ) : ℤ := ((List.range (8 * 10)).map fun c => gsN c n).sum

/-! The piece length in table form, for the kernel: on a level with points, inner s i n is
(uh i c + vh s i) / dh i + (uk i c + vk s i) / dk i + 1 with c = lev s i n. -/

def uhV (k : ℕ) : ℕ := β 74025171 3 k

def uhN (k : ℕ) : ℤ := (uhV k : ℤ) - 3

def uh (i : Fin 10) : ℤ := uhN i.val

def dhV (k : ℕ) : ℕ := β 301056942470 4 k

def dhN (k : ℕ) : ℤ := (dhV k : ℤ)

def dh (i : Fin 10) : ℤ := dhN i.val

def ukV (k : ℕ) : ℕ := β 944337042 3 k

def ukN (k : ℕ) : ℤ := (ukV k : ℤ) - 1

def uk (i : Fin 10) : ℤ := ukN i.val

def dkV (k : ℕ) : ℕ := β 447050318180 4 k

def dkN (k : ℕ) : ℤ := (dkV k : ℤ)

def dk (i : Fin 10) : ℤ := dkN i.val

def vhV (k : ℕ) : ℕ := β 284572811348989001874527518627516914058982762718819339199553159639709404 3 k

def vhN (k : ℕ) : ℤ := (vhV k : ℤ) - 4

def vh (s : Fin 8) (i : Fin 10) : ℤ := vhN (i.val + 10 * s.val)

def vkV (k : ℕ) : ℕ := β 1289563696753788483005979560406479191231182209531496182104288692565854500 3 k

def vkN (k : ℕ) : ℤ := (vkV k : ℤ) - 4

def vk (s : Fin 8) (i : Fin 10) : ℤ := vkN (i.val + 10 * s.val)

def aô (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ := (n - cT s i) / gc i

def K (s : Fin 8) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then
    (uh i * aô s i n + vh s i) / dh i + (uk i * aô s i n + vk s i) / dk i + 1 else 0

theorem aA : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧
    uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) := by
  decide +kernel

theorem aρ : ∀ s : Fin 8, ∀ i : Fin 10,
    vh s i = cT s i - cT s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    vk s i = cT s i - cT s (i + 1) - (if i + 1 < i then 1 else 0) := by
  decide +kernel

theorem bD (s : Fin 8) (i : Fin 10) : uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := aA i
  obtain ⟨c1, c2⟩ := aρ s i
  simp only [L] at c1 c2
  exact ⟨f1, c1, f2, f3, c2, f4⟩

theorem ae (s : Fin 8) (i : Fin 10) (n : ℤ) : κ s i n = K s i n := by
  have hl : aô s i n = lev s i n := by rw [aô, lev, L]
  rw [κ, K, L, hl]
  split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := bD s i
    have hc := aδ s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by
      rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by
      rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]
    ring
  · rfl

/-- The closed form in table form. -/
def ST (n : ℤ) : ℤ := ∑ p : Fin 8 × Fin 10, K p.1 p.2 n

theorem bs (n : ℤ) : S n = ST n := by
  simp only [S, ST, ae]

/-- The piece length with index c = i + 10 s, read by the kernel from the tables directly. -/
def τ (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then
    (uhN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vhN c) / dhN (c % 10) +
      (ukN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vkN c) / dkN (c % 10) + 1
  else 0

theorem ç (s : Fin 8) (i : Fin 10) (n : ℤ) :
    τ (i.val + 10 * s.val) n = K s i n := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [τ, h]
  rfl

theorem ν (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The closed form over the indices of the pieces. -/
def STN (n : ℤ) : ℤ := ((List.range (8 * 10)).map fun c => τ c n).sum

theorem aB (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 8 × Fin 10 => K q.1 q.2 n)
    (fun c : Fin (8 * 10) => τ c.val n) (fun q => (ç q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => τ c n) (8 * 10), ν]

theorem aμ (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 8 × Fin 10 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (8 * 10) => gsN c.val n) (fun q => (bF q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (8 * 10), ν]

/-- The closed form's tables, packed: the steps, the values on one period from 1 and below 1. -/
def bS (k : ℕ) : ℕ := β 795598551 5 k

def Q (k : ℕ) : ℕ := β 791162084 5 k

def bö (k : ℕ) : ℕ := β 1 1 k

/-- The step of the closed form at residue t mod 6. -/
def dv (t : ℕ) : ℕ := bS (t % 6)

/-- The sequence in closed form: b(n + 6) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then bö n else dv (n - 1) * ((n - 1) / 6) + Q ((n - 1) % 6)

theorem J (n : ℕ) (hn : 1 ≤ n) : b (n + 6) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 6 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 6 - 1 = n - 1 + 6 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 6)]
  ring

theorem bα (n : ℕ) (hn : 1 ≤ n) : b (n + 24) = b n + 4 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 24 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 24 - 1 = n - 1 + 6 * 4 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 6)]
  ring

/-- b on the residue class of 1 + j mod 6. -/
theorem M (k j : ℕ) (hj : j < 6) : b (6 * k + (1 + j)) = dv j * k + Q j := by
  rw [b, if_neg (show ¬ (6 * k + (1 + j) < 1) by omega),
    show 6 * k + (1 + j) - 1 = j + 6 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 6), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The growth of S over one period at each residue mod 6. -/
def GsT : List ℤ := [92, 92, 88, 92, 92, 88]

theorem bH : ∀ r : ℕ, r < 6 → GsN (r : ℤ) = GsT.getD r 0 := by
  decide +kernel

/-- The growth of b over 24 terms is that of S, on one period of the residues. -/
theorem aU : ∀ t : ℕ, t < 6 → 4 * (dv t : ℤ) = GsT.getD ((1 + t) % 6) 0 := by
  decide +kernel

theorem cb (n : ℕ) (_hn : 1 ≤ n) : 4 * (dv (n - 1) : ℤ) = Gs n := by
  have h1 := aU ((n - 1) % 6) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 1) % 6) = dv (n - 1) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 6 ∣ 6)]
  have e2 : (1 + (n - 1) % 6) % 6 = n % 6 := by omega
  rw [e1, e2, ← bH (n % 6) (Nat.mod_lt _ (by norm_num)), ← aμ] at h1
  rw [h1]
  have e3 : (((n % 6 : ℕ) : ℤ) + 6 * ((n / 6 : ℕ) : ℤ)) = n := by omega
  rw [← e3, ai]

/-- One kernel pass over n = 5, ..., 28: every piece length is nonnegative and the
closed form agrees with b. -/
theorem è : ∀ r : ℕ, r < 24 →
    ((List.range (8 * 10)).all fun c => decide (0 ≤ τ c (5 + (r : ℤ)))) = true ∧
      STN (5 + (r : ℤ)) = b (5 + r) := by
  decide +kernel

/-- Every piece length is nonnegative from n = 5 on: checked on one period, then shifted. -/
theorem ab (s : Fin 8) (i : Fin 10) (n : ℤ) (hn : 5 ≤ n) : 0 ≤ κ s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 5 + t := ⟨(n - 5).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 24
    · rw [ae, ← ç]
      have hc : i.val + 10 * s.val < 8 * 10 := by
        have := i.isLt
        have := s.isLt
        omega
      exact of_decide_eq_true (List.all_eq_true.1 (è t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 24) (by omega) (by omega)
      have e : (5 : ℤ) + t = (5 + (t - 24 : ℕ)) + 24 := by
        push_cast [Nat.cast_sub (by omega : 24 ≤ t)]; ring
      rw [e, D]
      have hpos := av i
      split_ifs <;> linarith

theorem bb (n : ℤ) (hn : 5 ≤ n) : (cnt n : ℤ) = S n := by
  rw [aβ, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [az p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (ab p.1 p.2 n hn)

theorem bG (n : ℕ) (hn : 5 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 29
    · obtain ⟨r, rfl⟩ : ∃ r, n = 5 + r := ⟨n - 5, by omega⟩
      rw [bs, aB]
      push_cast
      exact (è r (by omega)).2
    · have h1 := ih (n - 24) (by omega) (by omega)
      have h2 := bγ ((n - 24 : ℕ) : ℤ)
      have h3 := bα (n - 24) (by omega)
      have h4 := cb (n - 24) (by omega)
      rw [show n - 24 + 24 = n by omega] at h3
      rw [show ((n - 24 : ℕ) : ℤ) + 24 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 4 lie in the box -4 ≤ x ≤ 4, -1 ≤ y ≤ 1 (`small_box`), and
the kernel checks that those of the box are the 39 points of `smallL` (`smallOK_eq`). -/

theorem aM (x y : ℤ) (s : Fin 8) (h : F (x, y, s) ≤ 4) :
    -4 ≤ x ∧ x ≤ 4 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := af x y s
  omega

/-- The points with F ≤ 4, with their values of F. -/
def ü : List (V × ℤ) :=
  [((0, 0, 0), 0), (((-1), 0, 3), 1), (((-1), 0, 6), 1), ((0, (-1), 1), 1), ((0, 0, 3), 1), (((-2), 0, 6), 2), (((-1), (-1), 2), 2), (((-1), 0, 0), 2), (((-1), 0, 7), 2), ((0, (-1), 2), 2), ((0, 0, 6), 2), ((1, 0, 0), 2), (((-2), 0, 3), 3), (((-2), 0, 7), 3), (((-1), (-1), 1), 3), (((-1), (-1), 4), 3), (((-1), 0, 4), 3), (((-1), 0, 5), 3), ((0, (-1), 4), 3), ((0, 0, 5), 3), ((0, 0, 7), 3), ((1, (-1), 1), 3), ((1, 0, 3), 3), (((-3), 0, 6), 4), (((-2), (-1), 2), 4), (((-2), 0, 0), 4), (((-2), 0, 4), 4), (((-2), 0, 5), 4), (((-1), (-1), 5), 4), (((-1), (-1), 7), 4), (((-1), 0, 2), 4), ((0, (-1), 5), 4), ((0, (-1), 7), 4), ((0, 0, 4), 4), ((1, (-1), 2), 4), ((1, (-1), 5), 4), ((1, 0, 5), 4), ((1, 0, 6), 4), ((2, 0, 0), 4)]

def aè : List V := ü.map Prod.fst

theorem aR : (ü.all fun q => decide (F q.1 = q.2)) = true := by
  decide +kernel

/-- The potentials, packed: Ac = ATV - 2, Bc = BTV - 6. -/
def ATV (k : ℕ) : ℕ := β 21907080 3 k

def ATN (k : ℕ) : ℤ := (ATV k : ℤ) - 2

def AT (i : Fin 10) : ℤ := ATN i.val

def BTV (k : ℕ) : ℕ := β 600433758210 4 k

def BTN (k : ℕ) : ℤ := (BTV k : ℤ) - 6

def BT (i : Fin 10) : ℤ := BTN i.val

theorem bX : ∀ i : Fin 10, AT i = Ac i ∧ BT i = Bc i := by
  decide +kernel

/-- Some potential exceeds 4 at the box point ((a : ℤ) - 4, (b : ℤ) - 1, s), in natural
numbers: the negative terms moved across. -/
def aê (a b s : ℕ) : Bool :=
  (List.range 10).any fun i =>
    Nat.blt (9 + ATV i * 4 + 2 * a + BTV i * 1 + 6 * b)
      (ATV i * a + 8 + BTV i * b + 6 + cTV (i + 10 * s))

theorem bε (a b : ℕ) (s : Fin 8) (h : aê a b s.val = true) :
    (4 : ℤ) < F ((a : ℤ) - 4, (b : ℤ) - 1, s) := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hi
  have hl := (Nat.cast_lt (α := ℤ)).mpr (Nat.blt_eq.mp hb)
  have hp := m ((a : ℤ) - 4, (b : ℤ) - 1, s) ⟨i, hi⟩
  obtain ⟨eA, eB⟩ := bX ⟨i, hi⟩
  have e3 := L s ⟨i, hi⟩
  simp only [pot] at hp
  rw [← eA, ← eB, ← e3] at hp
  simp only [AT, BT, ATN, BTN, cT, cTN] at hp
  push_cast at hl hp
  ring_nf at hl hp ⊢
  linarith

def ao : Bool :=
  (List.range 9).all fun a => (List.range 3).all fun b => (List.finRange 8).all fun s =>
    aê a b s.val || decide (((a : ℤ) - 4, (b : ℤ) - 1, s) ∈ aè)

theorem ap : ao = true := by
  decide +kernel

theorem aS (v : V) (hF : F v ≤ 4) : v ∈ aè := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := aM x y s hF
  have h := ap
  unfold ao at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x + 4).toNat (by omega) (y + 1).toNat (by omega) s
  have ex : (((x + 4).toNat : ℕ) : ℤ) - 4 = x := by omega
  have ey : (((y + 1).toNat : ℕ) : ℤ) - 1 = y := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · have := bε _ _ s h1
    rw [ex, ey] at this
    omega
  · rw [ex, ey] at h1
    exact h1

theorem aω (n : ℤ) (hn : n ≤ 4) :
    cnt n = (((ü.filter (fun q => decide (q.2 = n))).map Prod.fst).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  have hv := aR
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (aS v (by omega))
    exact ⟨q, ⟨hq, by rw [← hv q hq]; exact h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    rw [hv q hq]
    exact h2

/-- The small spheres in closed form. -/
theorem bi : ∀ n : ℕ, n < 5 →
    (((ü.filter (fun q => decide (q.2 = (n : ℤ)))).map Prod.fst).toFinset).card = b n := by
  decide +kernel

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 5 are counted in
`smallL`, those from 5 on are S(n), and both agree with the closed form b (`a_eq_b`). The step
from n to n + 6, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f.
follow, their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem ad (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, bδ]
  have := μ v
  omega

theorem bE (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = S n := by
  rw [ad]
  exact bb n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem φ (n : ℕ) : a n = b n := by
  rcases (show n < 5 ∨ 5 ≤ n by omega) with h | h
  · rw [ad, aω _ (by omega)]
    exact bi n h
  · have h1 := bE n h
    rw [bG n h] at h1
    exact_mod_cast h1

/-- The step a(n + 6) = a(n) + dv (n - 1) for n ≥ 1. -/
theorem aY (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + dv (n - 1) := by
  rw [φ, φ]
  exact J n hn

/-- The steps and the values on one period, by the kernel. -/
theorem am : dv 0 = 23 ∧ Q 0 = 4 ∧ dv 1 = 22 ∧ Q 1 = 7 ∧ dv 2 = 23 ∧ Q 2 = 11 ∧ dv 3 = 23 ∧ Q 3 = 16 ∧ dv 4 = 22 ∧ Q 4 = 18 ∧ dv 5 = 23 ∧ Q 5 = 23 := by
  decide +kernel

/-- The closed form per residue of n mod 6, for n ≥ 1. -/
theorem ag (k : ℕ) :
    a (6 * k + 1) = 23 * k + 4 ∧
    a (6 * k + 2) = 22 * k + 7 ∧
    a (6 * k + 3) = 23 * k + 11 ∧
    a (6 * k + 4) = 23 * k + 16 ∧
    a (6 * k + 5) = 22 * k + 18 ∧
    a (6 * k + 6) = 23 * k + 23 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := am
  simp only [φ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6 * k + 1 = 6 * k + (1 + 0) from rfl, M k 0 (by norm_num), c0, c1]
  · rw [show 6 * k + 2 = 6 * k + (1 + 1) from rfl, M k 1 (by norm_num), c2, c3]
  · rw [show 6 * k + 3 = 6 * k + (1 + 2) from rfl, M k 2 (by norm_num), c4, c5]
  · rw [show 6 * k + 4 = 6 * k + (1 + 3) from rfl, M k 3 (by norm_num), c6, c7]
  · rw [show 6 * k + 5 = 6 * k + (1 + 4) from rfl, M k 4 (by norm_num), c8, c9]
  · rw [show 6 * k + 6 = 6 * k + (1 + 5) from rfl, M k 5 (by norm_num), c10, c11]

/-- Controls: the entry's data a(0..49). -/
theorem ac : (List.range 50).map a =
    [1, 4, 7, 11, 16, 18, 23, 27, 29, 34, 39, 40, 46, 50, 51, 57, 62, 62, 69, 73, 73, 80, 85, 84, 92, 96, 95, 103, 108, 106, 115, 119, 117, 126, 131, 128, 138, 142, 139, 149, 154, 150, 161, 165, 161, 172, 177, 172, 184, 188] := by
  rw [show a = b from funext φ]
  decide +kernel

/-- The steps satisfy the recurrence, on one period of the residues. -/
theorem aτ : ∀ t : ℕ, t < 6 → (dv (t + 9) : ℤ) = (dv (t + 6) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem bç (t : ℕ) : (dv (t + 9) : ℤ) = (dv (t + 6) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 6 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 3, e 6, e 9]
  exact aτ (t % 6) (Nat.mod_lt _ (by norm_num))

/-- The recurrence on its first 6 terms, by the kernel. -/
theorem au : ∀ q : ℕ, q < 6 → (b (q + 10) : ℤ) = b (q + 7) + b (q + 4) - b (q + 1) := by
  decide +kernel

theorem aα (q : ℕ) : (b (q + 10) : ℤ) = b (q + 7) + b (q + 4) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 6 ∨ 6 ≤ q by omega) with hq | hq
    · exact au q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 6 := ⟨q - 6, by omega⟩
      have h0 : (b (v + 10) : ℤ) = b (v + 7) + b (v + 4) - b (v + 1) := ih (v + 0) (by omega)
      have s1 : b (v + 7) = b (v + 1) + dv (v + 0) := by
        have h := J (v + 1) (by omega)
        rw [show v + 1 + 6 = v + 7 by omega,
          show v + 1 - 1 = v + 0 by omega] at h
        exact h
      have s4 : b (v + 10) = b (v + 4) + dv (v + 3) := by
        have h := J (v + 4) (by omega)
        rw [show v + 4 + 6 = v + 10 by omega,
          show v + 4 - 1 = v + 3 by omega] at h
        exact h
      have s7 : b (v + 13) = b (v + 7) + dv (v + 6) := by
        have h := J (v + 7) (by omega)
        rw [show v + 7 + 6 = v + 13 by omega,
          show v + 7 - 1 = v + 6 by omega] at h
        exact h
      have s10 : b (v + 16) = b (v + 10) + dv (v + 9) := by
        have h := J (v + 10) (by omega)
        rw [show v + 10 + 6 = v + 16 by omega,
          show v + 10 - 1 = v + 9 by omega] at h
        exact h
      have hd := bç v
      show (b (v + 16) : ℤ) = b (v + 13) + b (v + 10) - b (v + 7)
      omega

/-- The recurrence. -/
theorem aT : ∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 10 := ⟨n - 10, by omega⟩
  rw [show q + 10 - 3 = q + 7 by omega, show q + 10 - 6 = q + 4 by omega, show q + 10 - 9 = q + 1 by omega]
  simp only [φ]
  exact aα q

/-- The coefficients of the g.f. below 10, by the kernel. -/
theorem bt : ∀ n : ℕ, n < 10 → 1 * (b n : ℤ) - 1 * (if 3 ≤ n then (b (n - 3) : ℤ) else 0) - 1 * (if 6 ≤ n then (b (n - 6) : ℤ) else 0) + 1 * (if 9 ≤ n then (b (n - 9) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 4 + (if n = 2 then (1 : ℤ) else 0) * 7 + (if n = 3 then (1 : ℤ) else 0) * 10 + (if n = 4 then (1 : ℤ) else 0) * 12 + (if n = 5 then (1 : ℤ) else 0) * 11 + (if n = 6 then (1 : ℤ) else 0) * 11 + (if n = 7 then (1 : ℤ) else 0) * 7 + (if n = 8 then (1 : ℤ) else 0) * 4 + (if n = 9 then (1 : ℤ) else 0) * 1 := by
  decide +kernel

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 6 - X ^ 3 + 1) =
      X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 11 * X ^ 6 + 11 * X ^ 5 + 12 * X ^ 4 + 10 * X ^ 3 + 7 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 9 - X ^ 6 - X ^ 3 + 1) = C 1 * A - C 1 * (A * X ^ 3) - C 1 * (A * X ^ 6) + C 1 * (A * X ^ 9) := by
    simp only [map_one]
    ring
  have e2 : (X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 11 * X ^ 6 + 11 * X ^ 5 + 12 * X ^ 4 + 10 * X ^ 3 + 7 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 4 + X ^ 2 * C 7 + X ^ 3 * C 10 + X ^ 4 * C 12 + X ^ 5 * C 11 + X ^ 6 * C 11 + X ^ 7 * C 7 + X ^ 8 * C 4 + X ^ 9 * C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, φ]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (bt n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 10 := ⟨n - 10, by omega⟩
    have h : (b (q + 10) : ℤ) = b (q + 7) + b (q + 4) - b (q + 1) := aα (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 10 - 3 = q + 7 by omega, show q + 10 - 6 = q + 4 by omega, show q + 10 - 9 = q + 1 by omega, show 3 ≤ q + 10 by omega, show 6 ≤ q + 10 by omega, show 9 ≤ q + 10 by omega, show ¬ q + 10 = 0 by omega, show ¬ q + 10 = 1 by omega, show ¬ q + 10 = 2 by omega, show ¬ q + 10 = 3 by omega, show ¬ q + 10 = 4 by omega, show ¬ q + 10 = 5 by omega, show ¬ q + 10 = 6 by omega, show ¬ q + 10 = 7 by omega, show ¬ q + 10 = 8 by omega, show ¬ q + 10 = 9 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 6 - X ^ 3 + 1) =
      X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 11 * X ^ 6 + 11 * X ^ 5 + 12 * X ^ 4 + 10 * X ^ 3 + 7 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem aT : ∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9) := Count.aT

/-- Controls: the entry's data a(0..49). -/
theorem ac : (List.range 50).map a =
    [1, 4, 7, 11, 16, 18, 23, 27, 29, 34, 39, 40, 46, 50, 51, 57, 62, 62, 69, 73, 73, 80, 85, 84, 92, 96, 95, 103, 108, 106, 115, 119, 117, 126, 131, 128, 138, 142, 139, 149, 154, 150, 161, 165, 161, 172, 177, 172, 184, 188] := Count.ac

/-- The step a(n + 6) = a(n) + Count.dv (n - 1) for n ≥ 1. -/
theorem aY (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + Count.dv (n - 1) := Count.aY n hn

/-- The closed form per residue of n mod 6, for n ≥ 1. -/
theorem ag (k : ℕ) :
    a (6 * k + 1) = 23 * k + 4 ∧
    a (6 * k + 2) = 22 * k + 7 ∧
    a (6 * k + 3) = 23 * k + 11 ∧
    a (6 * k + 4) = 23 * k + 16 ∧
    a (6 * k + 5) = 22 * k + 18 ∧
    a (6 * k + 6) = 23 * k + 23 := Count.ag k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem aq :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 9 - X ^ 6 - X ^ 3 + 1) =
      X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 11 * X ^ 6 + 11 * X ^ 5 + 12 * X ^ 4 + 10 * X ^ 3 + 7 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9) :=
  ⟨gf, aT⟩

end OMA.S_oeis_a310744

theorem OMA.solution : type_of% @OMA.S_oeis_a310744.main :=
  OMA.S_oeis_a310744.aq
