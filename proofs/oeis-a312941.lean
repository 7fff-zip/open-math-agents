import OMAStatements.S_oeis_a312941
-- Credit: @LordMike. Shortened from the proof by @jleguina.

namespace OMA.S_oeis_a312941






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 9

/-- Field k of the B-bit fields packed in the natural number T. -/
def β (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def aM (T B off k : ℕ) : ℤ := (β T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 586406201480
  | 1 => 517991925605
  | 2 => 591273686630
  | 3 => 605301523236
  | 4 => 664574322005
  | 5 => 596141172036
  | 6 => 673734673205
  | 7 => 669154497605
  | 8 => 600721347636
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 10) : ℤ := aM 444691290230 4 8 i.val

def Bc (i : Fin 10) : ℤ := aM 678314848805 4 8 i.val

def Cc (s : Fin 9) (i : Fin 10) : ℤ := aM (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def AcN (i : ℕ) : ℕ := β 444691290230 4 i

def BcN (i : ℕ) : ℕ := β 678314848805 4 i

def CcN (s i : ℕ) : ℕ := β (CcT s) 4 i

theorem bx (i : Fin 10) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem bi (i : Fin 10) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem bm (s : Fin 9) (i : Fin 10) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem bQ (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem bU (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem bX (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem bV (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem bW (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem bJ (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem bN (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem bR (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem bP (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem bK (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem m (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [bQ v, bU v, bX v, bV v, bW v, bJ v, bN v, bR v, bP v, bK v]

theorem bE (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem χ (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  bE v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem γ {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aö (v : V) : ∃ i, F v = pot v i :=
  γ (γ (γ (γ (γ (γ (γ (γ (γ (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 9 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 9 × Fin 9 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem ai : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem bA : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem U (e : Fin 9 × Fin 9 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases bA e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem aE (x y : ℤ) (e : Fin 9 × Fin 9 × ℤ × ℤ) (j : Fin 10) :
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
    have hs := (ai e he j).1
    have hu := m (x, y, e.1) j
    rw [aE x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply χ
    intro j
    have hs := (ai e he j).2
    have hu := m (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [aE x y e j] at hu
    omega

theorem aχ (v w : V) (bé : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := χ w (F v - 1) h
  have hl := lip w v bé.symm
  omega

theorem aε {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem aZ {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem aC {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem bB (x y : ℤ) (s : Fin 9) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
def fdN (i j f : ℕ) : ℕ := β 303248174444006392936352905127815613891094349109375460782149278414980043210973694082452121787000239053930742872310341402164333898106668274776485129598256771497365210316075171334343096822246325755423882097928220097320861944417727306862391496576761778120916314500025585287090233886049972860046602933527050086499548548669471532548177539271359656215173593189754674734516768390097285807180666311007326313777629446526485381772741501713982612154615674619145679948620161386763826228995969836992624685508468683260791721130422671982740411054751825444451023621906209707699874153434630909889120921382092592407834381013994277076106058019746586289145477719675976758287383573631006150906791906100935628465387931197533928818048254936059632266183819326482511636583902025150878133684950382878610629400430449815038174534647093425102287370272949546517156592886259865768980385170815712404583386716877881344 5 ((i * 10 + j) * 6 + f)

def fd (i j : Fin 10) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 0 % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 1 % 10, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 10) : ℤ := fd i j 2

def fm2 (i j : Fin 10) : ℤ := fd i j 3

def fm0 (i j : Fin 10) : ℤ := fd i j 4

def fmj (i j : Fin 10) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 10 + j. -/
def ag (p : ℕ) : ℕ := β 199543688730196176581496558847552211120921053822976 4 p

def aV (p : ℕ) : ℕ := β 174502874744604726358180022923128919188504951415601 4 p

def dxv (p : ℕ) : ℕ := β 11585239271884192006612560 2 p

def dyv (p : ℕ) : ℕ := β 6447604371559497247053057 2 p

def ñ (p j : ℕ) : ℕ := β 25085085729753124589252284909162124336552921740269444651920218786792241537546835194709546402110726219794478926250690333575740625622448387128282862820445394510105587570293698780742837804514731555311114673836610200166894775621203224220158881716220791591990726992957184737448043933302550122053207716346542729296057887126230263430265648804427184794546093688373344225139275792052953354387849037536763237778677529130480098827181792181805462670530532003983009888642835417907125081275580589098273568700876272924535 4 (p * 10 + j)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (ñ p j.val : ℤ) - 8

theorem bη (p : ℕ) (j : Fin 10) (h : ñ p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem aS (p : ℕ) (j : Fin 10) (c : ℕ) (h : ñ p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 10) : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 10) : Fin 10 := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def ä (i j : Fin 10) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel ä := fun i j => by unfold ä; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 8). -/
def aL (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 10) + fdN i j 3 * AcN (fdN i j 1 % 10) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 10) + fdN i j 3 * BcN (fdN i j 1 % 10) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def bθ (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 10) + fdN i j 3 * CcN s (fdN i j 1 % 10) + fdN i j 5 * CcN s i +
      fdN i j 4 * 19)

/-- j is i or a neighbor of i around the growth polygon. -/
def σ (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

def bζ : Bool := (List.range 10).all fun i => (List.range 10).all fun j => σ i j || aL i j

def aR : Bool :=
  (List.range 9).all fun s => (List.range 10).all fun i => (List.range 10).all fun j => σ i j || bθ s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 8, dx = dxv - 1). -/
def bδ : Bool :=
  (List.range 42).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = ag p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = aV p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 10).all fun j =>
      ñ p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (ag p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (aV p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def ç (s : Fin 9) (i j : Fin 10) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (11 - Cc s i)

/-- Beyond F = 10, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 9) (i j : Fin 10) (hc : ç s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 10 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact bB x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 11 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (aε (m _ _) h) (aε (m _ _) h) (aC hc') (aZ hF h)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem aP (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem ü (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- Descent rules beyond F = 10, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 10 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def bM (s : ℕ) : ℕ :=
  match s with
  | 0 => 3942392527041636870385029499473016521819423852083950228175385620989269217189936943292033695487749395826550579347808832010897190964613149682347025579844332409283813358896675098486847325096795374479475802582884196627382282067279642546586081548090538743776670286122180046559372195576647203646218196848385100138665559249859754070538956169744990362183267515373483411064359216822402350594479753861679363170925194244308450970509682546388682496284622908072606574351594194074039467850999444074594379317111470222559899797398703204557435141654774775031418181834234303743542450985414956737921958800800309976673739558810629949056526685746100973778502063315412849734253227798001134401586076209315914185953541748811022166075343342647001170411631883438931633459120280697005146915860987455312211526905290360144613391641751785494585707873018006036392371515048141201292918914933701452950302488583737290649660634477007098650948392288411905531356935581366641640475594192397728967979986657778961858231585519466671010394270224896126348114163218711541516001440173070532819402423912480821552893715005651031014033325001195565927075639938148602202819982055630315585
  | 1 => 3942392527497006180020536644742563244894676783466337288455580181718778916849279244963900083926764001194809878361708639375930461846094770603702414653987033299331799321415867968998697873610417737569383685498570125302820757903617735354466515436331027559507867472311254962701540700895323604218585369859069350241278216359494503168109368879522119033006437779073821906275619331512877671229345164262036558130876689243953134556285814817615519051071484102588276609243532619560068628932156298588115573451739280022777091500715654601956718961371531738840690158788971594251115532705337067634311917848484314898254870780753816812155216491265268510926345856221004552851901733614900829674971429643742039135028429638901862266048698088979044865956021464562908374995854384620779791469073081203346583547534704997055763081398201028047518508085466075225851826788537923912184598121164418501761704430775774192935661949428332794433253486825963480342388533699858110080581756652981663989163385498889948489413154314366841468474050353274459687749298625819452874972349148748259293095205385372032089616951995234213014741240733136042023982200920913877509769524864915350336
  | 2 => 3942392528407744799291550935281656691045182646215052887485537792070023099162083659662328638436070831116143332424021561221048711901360409956538760722292813102403686229147913215932817494072115285353970024454740232694731189102169653637221383261550352001778292363829350764145244424999222705612023907582736317038740630545386331819457999278161217445948595842044244508233476633823728304196268752572594276980378256769690075692863895989142722022141094996029346628769294386700847748296451299884241260416098493415639155996388344206945840050441769994186229652178973119208161132215610545747938708023718990685611613177121172835161965607978318363297435628407539567724758318817278481476743126529194038036218846838108183559015058287093066921493526998138479166718413126639467453426264194507484852117877444638859903921816985740475686977529740519892606701275198417478482334631945797770526511558663616560223424185302790674604621479282780710790458413341908128583897716662359176403684882922607701547094958771077197865508975691167612784563330478580628305724135319338758527344339334905233122608999897580118474713209588137211934490779179661528639698456509294977089
  | 3 => 3942392529090798763744811653185976799200103573409509368502947680141840454567531831655797979680574795651237161770869117932435409240280523179647668934566083474286188221249743593377317122445731803285823266962676056694745388805697945504104149487315650238497625100961066698588482504949143501187925329626221308510815688118350942336919504989612813367280254087216871037714385789931951515708868031874667081680100613322121251633758314875818420017767117929310640384360835481914941695470661204431811842505616829775254200406161384608598888346904544052990761287069599676163924287205363312735943447402928840985160827757086275192858463862879493570931640454605896190948105496315741182207216531876546805023665289416273667097003952906267463837945337349679123899569150413207969728016508409566540178805840951264764940594099228224216196877876030971508490875650642080330702881007040017385314288888936769344226737058143281055196092955236544888340978531118910109953085841233986104163297695793005332545867465310903056198775467905600021482969724147073245864344083435387692165830857573649165863584739758096784413589103313998544309841752234566025817985847431651141056
  | 4 => 3942392530001537383015825943725070221808567906040025497190859162033494365609503699574145960164001542756870711759729539578201405173473807814044086741104146905278536058035016413171832949764579433486663182073987894062130195483486890226981404641810791305756872485338289074634219994699203532487328529803575187690192498023674858274798814294845474005801792570938789561910618304642152401745155032320185125191651541258507428056849979735625720674036339695230881569868648007728664443191414998229349310975077977461244007265819257520587392876036648232747638743108022023867415984089595355519627869032484612824260431333708282125604722834216515373156682648389192582406137975241703491934019509067393199735240208065238988641193454623978159373255300746146693812817411708867675016074957871826491688185020955268863022841266051659861114407686192401726328470958486948845169178429402260054772711489996766197219871393591554041184893457724002255146947297571809077843144898156016178643555292066900433884515955556572797920302596494576708248882239872723258986138643402160696967708900034614546986446226628694811554094860552313148089698250760186276818904839335646865600
  | 5 => 3942392531139960657104593806898937029496700234477258206105842134231530863106377092402918524332713701695328838576447019641351753774854930504922231007228013421209919439416736524090620129744678115777135084703791162048653270687658602596268487404075235515418321147978162301194570817530645148988055647037025657343959855985565449380271365127938735819346942187645810871300792025658742931222191053356074672633261821694839347007258008556971427483626828673142687873603861689687678359508330991454162299026880230743398360013823455943818315975785405317406899176709469392390720260181686488540122925528347707663983039203624829595611043479489653825890519438496165630633407261140486167963093436693912462840106072425443056045449553042394930360601723487743342990600658076063127423614427290331371335724600274778810219548219084505562601209963516573210242833737633864459042951775191314767277882373501660998927742299382938178765097992004309809643464417854590827158344155682856930990621125204385931530214374912312561081816821792773380686731255554901006175323651392897265811258178818840795907756533096086816891867264890956538319442087620787531498587963035745266496
  | 6 => 3942392532506068586011115242707577234035521323801718592459495009109445366707586029485696271936550007320367770865771537010968940368895609169558435081887173611292886350283211860279161988359572336538592570199856751044934847808617395212410077930166118204275342807453469925257817839036543035819456211982746548735015353419236446456811300776085775202160763545091843527846811603089152863205158083948709177115261306482252511878965939574627117386154215909553603492386004935676380855485325270197009844721532792501872789866966239831771059499136618856452015120344185023252374093675836826567394191371174204524922034138282966706937616321359240358286131386884118665514150355214964769358868119275665604370084925246502624561628896176119656434682216844434129238332358420546630425886321135973812563388446018570252425193178409956836638403245719198236787180950677081767949023597821225479067232428858429114756596904382228154105129276869963669793923396414260315616602059617947617063578659287914114459575995354643315544700787929161243124004575173379531914333750772623888403923434999523710969129111838737698860632815207863447158623914018141102325839854128583421248
  | 7 => 3942392533872176514917636678516217367948217822739463524726146476393038627050670525143508410229356572274514344728872478061654055999823144814730609262795568332424587421115686688750489852012640036261082134155872578229595369640619862042443878892350826587531382553914904677452697630628948025629454210592906726774880507206959608073011687573676811696935035066698069655973551738733777604242358844831609291324530875610889758942562081937823322584979049837702354976880726903388943330628255801178986844637542032014662947209424892546081751616294274730592201799964933673266927375597444480621084934268542310215316265408888450892783401007236782871753388436247240364549962176662900132675626553584800541697184684580400931924870231455163680774223484177420698661017179568706760902699747959064211486691630410235726418704967731855189919659070319721510905347467839319612958054416590501456259680755022189331009729277487317261261273674334858349387567381340595938618932148673332839874117519607894628205769200840141367912709057969111600773955846153954672911750606931856584719312997897614579097259408891896329995746883396666786731360195913361453816427317211253715392
  | 8 => 3942392535465969098641911686959630922253644612687988445283657811852025237104216508050507713439408160336003342793195187579807694314715125315392248874012926736317601921403918358749657445539176587728105719283189198841270246547600155615473126585459801025911600363275769541965353434044964536947435685296726867054891077952575304000212762581044268195985355509630686830460417703164017578586778827540710923628132594694512624152420271879685230127302583080561288468024913112177746418715807873254436289939692331124393112171880071393860081743539032210067357790132945607479349308019694027931796291405591791853452433697851763122421939173237199182200072827833766306276898375902425766759086825953015236137935604313855831532198419002988446788236394573902427894967513943747440018806813440920289605113552658269922320126279778169144778041186437823025965314011844578044429350435896106859979296303124251345583052769739384588195503168099014571509920714637005283305009604875630890888233096896473727528216786596771756882169067111469256035961565615187181476288970302128066782451767751817580269860075327286791006633238570390962526700633847649106149558508082869318592
  | _ => 0

def rd (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  aM (bM s.val) 7 64 (((i.val * 3 + c1.val) * 3 + c2.val) * 6 + f)

def rk (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def aG (s : Fin 9) (i : Fin 10) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 42 ∧ ag (re s i c1 c2) = s.val ∧ ñ (re s i c1 c2) i.val + 1 ≤ 8 ∧
      ñ (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ ñ (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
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
theorem ε : bζ = true ∧ aR = true ∧ bδ = true ∧ (∀ s i c1 c2, aG s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem aç (s : Fin 9) (i j : Fin 10) (hij : ä i j) : ç s i j := by
  have hn : σ i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 10 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 9) % 10 := fun h => h3 (Fin.ext h)
    simp only [σ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := ε.1
  have hc := ε.2.1
  unfold bζ at hxy
  unfold aR at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [aL, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [bθ, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [ç, fm1, fm2, fmj, fm0, fd, bx, bi, bm, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem bc (p : ℕ) (hp : p < 42) :
    ag p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := ε.2.2.1
  unfold bδ at h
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
  simp only [dlv, dl, bx, bi, bm, h1, h2]
  linear_combination hN

theorem aô (p : ℕ) (hp : p < 42) :
    (E.getD p (0, 0, 0, 0)).1.val = ag p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = aV p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := ε.2.2.1
  unfold bδ at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem ab (x y : ℤ) (s : Fin 9) (i : Fin 10) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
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

theorem Y (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 10 every vertex has a neighbor where F is one less. -/
theorem añ (s : Fin 9) (i : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 10 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := m (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := m (x, y, s) (prv i); omega
  have hv := ε.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := aP _ p1
  have q2 := aP _ p2
  unfold aG at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨è, bu, hdi, hdn, hdp⟩ := hv
    have hdi := bη _ _ hdi
    have hdn := aS _ _ _ hdn
    have hdp := aS _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := bc _ è
    have bo : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ è]
      exact List.getElem_mem è
    rw [hdl] at hdi hdn hdp
    rw [hs0] at bu
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at bo bu hdi hdn hdp
    have hs : e.1 = s := Fin.ext bu
    have ha := U e bo x y
    rw [hs] at ha
    refine ⟨_, ha, aχ _ _ ha (fun j => ?_)⟩
    have hsh := aE x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (ai e bo j).1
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
    have hna : ä i j := ⟨hji, hjn, hjp⟩
    have := far s i j (aç s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 10
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (ab x y s i _ _ _ _ _ hu0 ha hb hc (ü _ p1 hc1) (ü _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := ü _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (Y x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := ü _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (Y x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem aà (v : V) (hF : 10 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := aö (x, y, s)
  exact añ s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem ζ (x y : ℤ) (s : Fin 9) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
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

theorem bτ : ∀ s : Fin 9, 0 < 1 * (Cc s 0 - 10) + 3 * (Cc s 9 - 10) + 0 * (Cc s 0 - 10) + 8 * 6 := by
  decide +kernel

theorem bχ : ∀ s : Fin 9, 0 < 6 * (Cc s 4 - 10) + 1 * (Cc s 6 - 10) + 0 * (Cc s 0 - 10) + 13 * 6 := by
  decide +kernel

theorem bν : ∀ s : Fin 9, 0 < 1 * (Cc s 2 - 10) + 0 * (Cc s 0 - 10) + 0 * (Cc s 0 - 10) + 6 * 3 := by
  decide +kernel

theorem bφ : ∀ s : Fin 9, 0 < 1 * (Cc s 7 - 10) + 0 * (Cc s 0 - 10) + 0 * (Cc s 0 - 10) + 6 * 3 := by
  decide +kernel

theorem bC : ∀ s : Fin 9, 0 < 2 * (Cc s 4 - (-1)) + 2 * (Cc s 9 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 10 lies in the cells |x| ≤ 5, |y| ≤ 2 (one certificate per
direction for all classes). -/
theorem aW (x y : ℤ) (s : Fin 9) (hF : F (x, y, s) ≤ 10) :
    -5 ≤ x ∧ x ≤ 5 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (m (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact ζ x y s 0 9 0 10 1 3 0 1 0 6 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, bτ s⟩ (u _) (u _) (u _) (by omega)
  · exact ζ x y s 4 6 0 10 6 1 0 (-1) 0 6 13 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, bχ s⟩ (u _) (u _) (u _) (by omega)
  · exact ζ x y s 2 0 0 10 1 0 0 0 1 3 6 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, bν s⟩ (u _) (u _) (u _) (by omega)
  · exact ζ x y s 7 0 0 10 1 0 0 0 (-1) 3 6 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, bφ s⟩ (u _) (u _) (u _) (by omega)

theorem μ (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (m (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact ζ x y s 4 9 0 (-1) 2 2 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, bC s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 5, b - 2) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def δ (a b s : ℕ) : ℕ := 197489248081604851997631321500599506330943988733718920669762876556216768079931831954711962892893896373706653527905871611542913387943399103452099901524507790520599952853919745656275158249342651103159632184409425061657983095839439875607524936535480220770420858850237074490386737465385340356013530996990608977340236101245199575677853784625296931361836810757447382396901609564765577186747943439914202795237356790775012459712982691548857599208012169352349289212506764138189012639670851939976512482758620655235793546182595993650911715228083790267047390057640348199947149254482476003267773651804352203931845829445546608903845144779006986560796866069902071014541226426203520731943169313347689620222120847746449378231335425521759011263971835670286664688519062506941341224924390600100672713170263671517926218789202975451972001990177351450862069341969448960 >>> (6 * ((a * 5 + b) * 9 + s)) % 2 ^ 6

/-- The near box in natural numbers: at the cell (a - 5, b - 2) and class s, potential i plus
17 + 2 a + 6 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 10) : ℕ :=
  β 4886639120 4 i.val * a + β 531713298435 4 i.val * b + β 1419229358127038966063243784224697809642389095940363389778833989971057473752253806199263479486417025346279179927114716859487096629209980635612938881107721878886561 6 (s * 10 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)

theorem bt : ∀ s : Fin 9, ∀ i : Fin 10, (β 4886639120 4 i.val : ℤ) = Ac i + 2 ∧
    (β 531713298435 4 i.val : ℤ) = Bc i + 6 ∧
    (β 1419229358127038966063243784224697809642389095940363389778833989971057473752253806199263479486417025346279179927114716859487096629209980635612938881107721878886561 6 (s.val * 10 + i.val) : ℤ) = Cc s i - Ac i * 5 - Bc i * 2 + 17 := by
  decide +kernel

theorem bκ (a b : ℕ) (s : Fin 9) (i : Fin 10) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 5, (b : ℤ) - 2, s) i + (17 + 2 * a + 6 * b) := by
  obtain ⟨h1, h2, h3⟩ := bt s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem bh (a b : ℕ) (s : Fin 9) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 5, (b : ℤ) - 2, s) + (17 + 2 * a + 6 * b) := by
  simp only [FN, F, Nat.cast_max, bκ, max_add_add_right]

/-- Every vertex of the box with F at most 10, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (2 + 6) 1 = FN + 2 dx' + 6 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def aK : Bool :=
  (List.range 11).all fun a => (List.range 5).all fun b => (List.range 9).all fun s =>
    Nat.blt (27 + 2 * a + 6 * b) (FN a b s) || (a == 5 && b == 2 && s == 0) ||
      (Nat.blt (δ a b s) 42 && ag (δ a b s) == s && Nat.ble 1 (a + dxv (δ a b s)) &&
        Nat.ble 1 (b + dyv (δ a b s)) &&
        FN (a + dxv (δ a b s) - 1) (b + dyv (δ a b s) - 1) (aV (δ a b s)) + 1 + 8 ==
          FN a b s + 2 * dxv (δ a b s) + 6 * dyv (δ a b s))

theorem aτ : aK = true := by
  decide +kernel

theorem aρ (v : V) (hF : F v ≤ 10) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := aW x y s hF
  have h := aτ
  unfold aK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 5).toNat (by omega) (y + 2).toNat (by omega) s.val s.isLt
  have ex : (((x + 5).toNat : ℕ) : ℤ) - 5 = x := by omega
  have ey : (((y + 2).toNat : ℕ) : ℤ) - 2 = y := by omega
  generalize (x + 5).toNat = a at h' ex
  generalize (y + 2).toNat = b at h' ey
  have fv := bh a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨è, hs⟩, hdx⟩, hdy⟩, hfe⟩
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
  · obtain ⟨e1, e2, e3, e4⟩ := aô _ è
    have he : E.getD (δ a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ è]
      exact List.getElem_mem è
    rw [← e2] at hfe
    generalize E.getD (δ a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := U _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := bh (a + dxv (δ a b s.val) - 1) (b + dyv (δ a b s.val) - 1) s2
    have cw1 : (((a + dxv (δ a b s.val) - 1 : ℕ) : ℤ)) - 5 = x + dx := by omega
    have cw2 : (((b + dyv (δ a b s.val) - 1 : ℕ) : ℤ)) - 2 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem bö (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 10
  · exact aρ v hF hv
  · exact aà v (by omega)

theorem ξ {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (bY : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (bw : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := bw v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := bw v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := bY _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is the largest facet potential. -/
theorem bβ (v : V) : G.dist v0 v = (F v).toNat := by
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
    obtain ⟨w, hw, he⟩ := bö v hv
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
from below, and for n ≥ 7 the other facets lie below by Farkas certificates (`cf1` .. `cf0`: the
gradient part is checked once by `certG_ok`, the constant part for every class by `certC_ok`). So
each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor quotients
(`cnt_eq_S`), and shifting n by 18 moves every quotient by an integer (`inner_shift`, `S_shift`).
The tables are fields of natural numbers (`ctab`), which the kernel reads in constant time. The
section lives in the namespace `Count`; `gf`, `recur`, `controls` and `a_step` (and `a_closed` for
a short period) are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T (a table entry plus its offset). -/
def l (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def gcV (k : ℕ) : ℕ := l 163877769 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := l 21907080 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 2

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := l 530371122435 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 6

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := l 287122 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := l 628804 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 10) : ℤ := beN i.val

theorem é : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

theorem Z : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 9) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem av (s : Fin 9) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem bs (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (é i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem az (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := é i
  simp only [pot]
  rw [h1, h2]
  ring

theorem bv (s : Fin 9) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (é i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem ρ (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := m v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := bE v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (ρ v)

theorem aα (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (ρ v), fun j hj =>
    lt_of_le_of_ne (m v j) (Fin.find_min (ρ v) hj)⟩

theorem bψ (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact aα v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := aα v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem bg (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem ω (v : V) (i : Fin 10) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [bψ]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := m v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (bg _).1)
    have hF : F v = n := le_antisymm (χ v n h3) (h1 ▸ m v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (7 ≤ pot_i) is a contradiction, for every class. -/

def bε (k : ℕ) : ℕ := l 2817291578771250986649103627953021215596539564335043832599231241112365166957993689725908550332286012624209000788275200 4 k

def bG (k : ℕ) : ℤ := (bε k : ℤ)

def cf1 (i : Fin 10) (j : Fin 10) : ℤ := bG (j.val + 10 * i.val)

def bj (k : ℕ) : ℕ := l 133070376727432475441845240817340503877300333457225785779972848899876373610970185464961326561099626194337396444132352 4 k

def bD (k : ℕ) : ℤ := (bj k : ℤ)

def cf2 (i : Fin 10) (j : Fin 10) : ℤ := bD (j.val + 10 * i.val)

def bn (k : ℕ) : ℕ := l 2017074280339864925193183630049833371579554152016811356759169370708454854871692415370000076178644053186822807934415616 4 k

def bF (k : ℕ) : ℤ := (bn k : ℤ)

def cf3 (i : Fin 10) (j : Fin 10) : ℤ := bF (j.val + 10 * i.val)

def bb (k : ℕ) : ℕ := l 4617981967657802547733150564092101739959488177054844790264044668574523934753220041712192 3 k

def bH (k : ℕ) : ℤ := (bb k : ℤ)

def cf0 (i : Fin 10) (j : Fin 10) : ℤ := bH (j.val + 10 * i.val)


/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def aξ (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The class constants Cc s i, packed for the kernel. -/
def cTV (k : ℕ) : ℕ := l 969993999716223093582577851601902840061783898118715548252202968569701003523766015675058004471419564959622758 4 k

def cTN (k : ℕ) : ℤ := (cTV k : ℤ) - 6

def cT (s : Fin 9) (i : Fin 10) : ℤ := cTN (i.val + 10 * s.val)

theorem M : ∀ s : Fin 9, ∀ i : Fin 10, cT s i = Cc s i := by
  decide +kernel

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def bα (s : Fin 9) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (7 - cT s i)

instance (i j : Fin 10) : Decidable (aξ i j) := by
  unfold aξ; infer_instance

theorem ba : ∀ i j : Fin 10, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → aξ i j := by
  decide +kernel

/-- j is i or a neighbour of i around the growth polygon. -/
def σ (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

/-- certC in natural numbers, for the kernel: Cc = cTV - 6, the negative terms moved across; the
previous facet of i is (i + 9) % 10, the next one (i + 1) % 10. -/
def ax (s i j : ℕ) : Bool :=
  Nat.blt ((bε (j + 10 * i) + bj (j + 10 * i) + bb (j + 10 * i)) * cTV (i + 10 * s) +
      bn (j + 10 * i) * cTV (j + 10 * s))
    (bε (j + 10 * i) * (cTV ((i + 9) % 10 + 10 * s) + (if (i + 9) % 10 < i then 1 else 0)) +
      bj (j + 10 * i) * (cTV ((i + 1) % 10 + 10 * s) + (if (i + 1) % 10 < i then 1 else 0)) +
      bn (j + 10 * i) * cTV (i + 10 * s) + bb (j + 10 * i) * 13)

def aJ : Bool :=
  (List.range 9).all fun s => (List.range 10).all fun i => (List.range 10).all fun j =>
    σ i j || ax s i j

theorem aψ : aJ = true := by
  decide +kernel

theorem aä : ∀ i : Fin 10, (i - 1).val = (i.val + 9) % 10 := by decide +kernel

theorem aâ : ∀ i : Fin 10, (i + 1).val = (i.val + 1) % 10 := by decide +kernel

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem aü (s : Fin 9) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    bα s i j := by
  have a1 := aä i
  have a2 := aâ i
  have hn : σ i.val j.val = false := by
    have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
    have n2 : j.val ≠ (i.val + 1) % 10 := fun h => e3 (Fin.ext (h.trans a2.symm))
    have n3 : j.val ≠ (i.val + 9) % 10 := fun h => e1 (Fin.ext (h.trans a1.symm))
    simp only [σ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨n1, n2⟩, n3⟩
  have hc := aψ
  unfold aJ at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hk
  simp only [ax, Nat.blt_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
    cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
    cf3 i j * (cT s i - cT s j) + cf0 i j * (7 - cT s i)
  simp only [cf1, cf2, cf3, cf0, bG, bD, bF, bH, cT, cTN, Fin.lt_def, a1, a2]
  push_cast at ck ⊢
  ring_nf at ck ⊢
  linarith

theorem bp (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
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
def lev (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem au (s : Fin 9) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 9) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem θ (s : Fin 9) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [av, Rb]
  constructor <;> intro h <;> linarith

theorem â (s : Fin 9) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (Z i).1, mul_comm]

theorem ê (s : Fin 9) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(Z i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem bf (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := é i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem bd (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := é i
  rw [Dm, h1, h2]
  ring

theorem ψ (s : Fin 9) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [av, bf, bd, au s i n hd]
  ring

/-- From n = 7 on, the points of the interval [lo, hi] are the piece. -/
theorem aζ (s : Fin 9) (i : Fin 10) (n u : ℤ) (hn : 7 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := ψ s i n u hd
  have hh := (θ s i (i - 1) n u).2 ((â s i n u).1 h2)
  have hk := (θ s i (i + 1) n u).2 ((ê s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := ba i j e1 e2 e3
  have cc := aü s i j e1 e2 e3
  simp only [bα, M] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (bg (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact bp (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 7 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ
    (Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ Finset.univ)

theorem η : ∀ s : Fin 9, ∀ j : Fin 10, -6 ≤ Cc s j ∧ Cc s j ≤ 6 := by decide +kernel

/-- Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/
theorem aφ : 3 * Ac 4 + 1 * Ac 5 = 8 ∧ 3 * Bc 4 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 3 * Ac 9 = (-8) ∧ 1 * Bc 0 + 3 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 6 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-6) := by
  decide +kernel

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem ac (x y : ℤ) (s : Fin 9) :
    8 * x ≤ 4 * F (x, y, s) + 24 ∧
    8 * (-x) ≤ 4 * F (x, y, s) + 24 ∧
    6 * y ≤ 1 * F (x, y, s) + 6 ∧
    6 * (-y) ≤ 1 * F (x, y, s) + 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := aφ
  have e0 : 3 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      8 * x + 3 * Cc s 4 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := m (x, y, s) 4
  have r0 := m (x, y, s) 5
  have k0 := η s 4
  have l0 := η s 5
  have e1 : 1 * pot (x, y, s) 0 + 3 * pot (x, y, s) 9 =
      8 * (-x) + 1 * Cc s 0 + 3 * Cc s 9 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := m (x, y, s) 0
  have r1 := m (x, y, s) 9
  have k1 := η s 0
  have l1 := η s 9
  have e2 : 1 * pot (x, y, s) 7 + 0 * pot (x, y, s) 7 =
      6 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := m (x, y, s) 7
  have r2 := m (x, y, s) 7
  have k2 := η s 7
  have l2 := η s 7
  have e3 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 =
      6 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := m (x, y, s) 2
  have r3 := m (x, y, s) 2
  have k3 := η s 2
  have l3 := η s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem aT (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := ac x y s
  have h0 := μ (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 9) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem aê (s : Fin 9) (i : Fin 10) (n : ℤ) (hn : 7 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (ω v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, az, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (é i).2.2.1)]
      have hv' := bs v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [ê, ← θ, ← hv']
        exact h2 (i + 1)
      · rw [â, ← θ, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := aζ s i n u hn hd h1 h2
      have hv := (ω (par s i (lev s i n) u) i n).2 ⟨ψ s i n u hd, hp⟩
      exact ⟨aT _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (ω v i n).1 hv
    apply hd
    rw [← hs, ← h1, az, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def κ (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem aβ (s : Fin 9) (i : Fin 10) (n : ℤ) (hn : 7 ≤ n) :
    (PF s i n).card = (κ s i n).toNat := by
  rw [aê s i n hn, κ]
  split_ifs
  · rw [Finset.card_image_of_injective _ (bv s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem ak (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨aT v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem aδ (n : ℤ) : cnt n = ∑ p : Fin 9 × Fin 10, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 9 × Fin 10, κ p.1 p.2 n

/-! Shifting n by 18 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := l 653232936914514 5 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := l 12376519057617 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 8

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := l 605121181592928 5 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 8

def mk (i : Fin 10) : ℤ := mkN i.val

theorem aY : ∀ i : Fin 10, (18 : ℤ) = gc i * Lq i ∧
    18 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    18 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem J (s : Fin 9) (i : Fin 10) (n : ℤ) :
    κ s i (n + 18) = κ s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := aY i
  have hg := (é i).2.2.1
  have hx : n + 18 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 18 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 18) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 18) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 18) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [κ, κ, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (Z i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(Z i).2]))]
    ring
  · ring

/-- The growth of S over one period, from the residue of n mod 6 = gc i * lgq i. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 9 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem bq (n : ℤ) : S (n + 18) = S n + Gs n := by
  simp only [S, Gs, J, Finset.sum_add_distrib]

def bñ (k : ℕ) : ℕ := l 909864054 3 k

def bü (k : ℕ) : ℤ := (bñ k : ℤ)

def lgq (i : Fin 10) : ℤ := bü i.val

theorem bS : ∀ i : Fin 10, (6 : ℤ) = gc i * lgq i := by
  decide +kernel

theorem ao (x q : ℤ) : Gs (x + 6 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 6 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (lgq r.2 * q) := by
    linear_combination q * bS r.2
  rw [e, Int.add_mul_emod_self_left]

theorem aq : ∀ i : Fin 10, 0 ≤ mh i + mk i := by decide +kernel

/-- The growth of the piece with index c = i + 10 s, read by the kernel from the tables. -/
def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then mhN (c % 10) + mkN (c % 10) else 0

theorem bσ (s : Fin 9) (i : Fin 10) (n : ℤ) :
    gsN (i.val + 10 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [gsN, h, ← M]
  rfl

def GsN (n : ℤ) : ℤ := ((List.range (9 * 10)).map fun c => gsN c n).sum

/-! The piece length in table form, for the kernel: on a level with points, inner s i n is
(uh i c + vh s i) / dh i + (uk i c + vk s i) / dk i + 1 with c = lev s i n. -/

def uhV (k : ℕ) : ℕ := l 22607320120 4 k

def uhN (k : ℕ) : ℤ := (uhV k : ℤ) - 4

def uh (i : Fin 10) : ℤ := uhN i.val

def dhV (k : ℕ) : ℕ := l 644673528216 4 k

def dhN (k : ℕ) : ℤ := (dhV k : ℤ)

def dh (i : Fin 10) : ℤ := dhN i.val

def ukV (k : ℕ) : ℕ := l 564067317072 4 k

def ukN (k : ℕ) : ℤ := (ukV k : ℤ) - 4

def uk (i : Fin 10) : ℤ := ukN i.val

def dkV (k : ℕ) : ℕ := l 588789617001 4 k

def dkN (k : ℕ) : ℤ := (dkV k : ℤ)

def dk (i : Fin 10) : ℤ := dkN i.val

def vhV (k : ℕ) : ℕ := l 167623522976947131773921062018318373102262191739064074634783488220811898730798689500574955035629705629025349 4 k

def vhN (k : ℕ) : ℤ := (vhV k : ℤ) - 5

def vh (s : Fin 9) (i : Fin 10) : ℤ := vhN (i.val + 10 * s.val)

def vkV (k : ℕ) : ℕ := l 1095295662536620615728760381278834618737159146460642434460008864415947672154633057897257859603459054435058756 4 k

def vkN (k : ℕ) : ℤ := (vkV k : ℤ) - 4

def vk (s : Fin 9) (i : Fin 10) : ℤ := vkN (i.val + 10 * s.val)

def aU (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ := (n - cT s i) / gc i

def D (s : Fin 9) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then
    (uh i * aU s i n + vh s i) / dh i + (uk i * aU s i n + vk s i) / dk i + 1 else 0

theorem aD : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧
    uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) := by
  decide +kernel

theorem aF : ∀ s : Fin 9, ∀ i : Fin 10,
    vh s i = cT s i - cT s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    vk s i = cT s i - cT s (i + 1) - (if i + 1 < i then 1 else 0) := by
  decide +kernel

theorem bρ (s : Fin 9) (i : Fin 10) : uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := aD i
  obtain ⟨c1, c2⟩ := aF s i
  simp only [M] at c1 c2
  exact ⟨f1, c1, f2, f3, c2, f4⟩

theorem ad (s : Fin 9) (i : Fin 10) (n : ℤ) : κ s i n = D s i n := by
  have hl : aU s i n = lev s i n := by rw [aU, lev, M]
  rw [κ, D, M, hl]
  split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := bρ s i
    have hc := au s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by
      rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by
      rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]
    ring
  · rfl

/-- The closed form in table form. -/
def ST (n : ℤ) : ℤ := ∑ p : Fin 9 × Fin 10, D p.1 p.2 n

theorem bk (n : ℤ) : S n = ST n := by
  simp only [S, ST, ad]

/-- The piece length with index c = i + 10 s, read by the kernel from the tables directly. -/
def τ (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 10) = 0 then
    (uhN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vhN c) / dhN (c % 10) +
      (ukN (c % 10) * ((n - cTN c) / gcN (c % 10)) + vkN c) / dkN (c % 10) + 1
  else 0

theorem à (s : Fin 9) (i : Fin 10) (n : ℤ) :
    τ (i.val + 10 * s.val) n = D s i n := by
  have hi := i.isLt
  have h : (i.val + 10 * s.val) % 10 = i.val := by omega
  rw [τ, h]
  rfl

theorem ν (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The closed form over the indices of the pieces. -/
def STN (n : ℤ) : ℤ := ((List.range (9 * 10)).map fun c => τ c n).sum

theorem aA (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 9 × Fin 10 => D q.1 q.2 n)
    (fun c : Fin (9 * 10) => τ c.val n) (fun q => (à q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => τ c n) (9 * 10), ν]

theorem aν (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 9 × Fin 10 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (9 * 10) => gsN c.val n) (fun q => (bσ q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (9 * 10), ν]

/-- The closed form's tables, packed: the steps, the values on one period from 1 and below 1. -/
def bl (k : ℕ) : ℕ := l 935194491 5 k

def Q (k : ℕ) : ℕ := l 930690340 5 k

def bT (k : ℕ) : ℕ := l 1 1 k

/-- The step of the closed form at residue t mod 6. -/
def dv (t : ℕ) : ℕ := bl (t % 6)

/-- The sequence in closed form: b(n + 6) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then bT n else dv (n - 1) * ((n - 1) / 6) + Q ((n - 1) % 6)

theorem K (n : ℕ) (hn : 1 ≤ n) : b (n + 6) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 6 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 6 - 1 = n - 1 + 6 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 6)]
  ring

theorem bz (n : ℕ) (hn : 1 ≤ n) : b (n + 18) = b n + 3 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 18 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 18 - 1 = n - 1 + 6 * 3 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 6)]
  ring

/-- b on the residue class of 1 + j mod 6. -/
theorem L (k j : ℕ) (hj : j < 6) : b (6 * k + (1 + j)) = dv j * k + Q j := by
  rw [b, if_neg (show ¬ (6 * k + (1 + j) < 1) by omega),
    show 6 * k + (1 + j) - 1 = j + 6 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 6), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The growth of S over one period at each residue mod 6. -/
def GsT : List ℤ := [81, 81, 81, 81, 81, 81]

theorem bμ : ∀ r : ℕ, r < 6 → GsN (r : ℤ) = GsT.getD r 0 := by
  decide +kernel

/-- The growth of b over 18 terms is that of S, on one period of the residues. -/
theorem aB : ∀ t : ℕ, t < 6 → 3 * (dv t : ℤ) = GsT.getD ((1 + t) % 6) 0 := by
  decide +kernel

theorem bä (n : ℕ) (_hn : 1 ≤ n) : 3 * (dv (n - 1) : ℤ) = Gs n := by
  have h1 := aB ((n - 1) % 6) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 1) % 6) = dv (n - 1) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 6 ∣ 6)]
  have e2 : (1 + (n - 1) % 6) % 6 = n % 6 := by omega
  rw [e1, e2, ← bμ (n % 6) (Nat.mod_lt _ (by norm_num)), ← aν] at h1
  rw [h1]
  have e3 : (((n % 6 : ℕ) : ℤ) + 6 * ((n / 6 : ℕ) : ℤ)) = n := by omega
  rw [← e3, ao]

/-- One kernel pass over n = 7, ..., 24: every piece length is nonnegative and the
closed form agrees with b. -/
theorem ô : ∀ r : ℕ, r < 18 →
    ((List.range (9 * 10)).all fun c => decide (0 ≤ τ c (7 + (r : ℤ)))) = true ∧
      STN (7 + (r : ℤ)) = b (7 + r) := by
  decide +kernel

/-- Every piece length is nonnegative from n = 7 on: checked on one period, then shifted. -/
theorem aa (s : Fin 9) (i : Fin 10) (n : ℤ) (hn : 7 ≤ n) : 0 ≤ κ s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 7 + t := ⟨(n - 7).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 18
    · rw [ad, ← à]
      have hc : i.val + 10 * s.val < 9 * 10 := by
        have := i.isLt
        have := s.isLt
        omega
      exact of_decide_eq_true (List.all_eq_true.1 (ô t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 18) (by omega) (by omega)
      have e : (7 : ℤ) + t = (7 + (t - 18 : ℕ)) + 18 := by
        push_cast [Nat.cast_sub (by omega : 18 ≤ t)]; ring
      rw [e, J]
      have hpos := aq i
      split_ifs <;> linarith

theorem aX (n : ℤ) (hn : 7 ≤ n) : (cnt n : ℤ) = S n := by
  rw [aδ, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [aβ p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (aa p.1 p.2 n hn)

theorem bξ (n : ℕ) (hn : 7 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 25
    · obtain ⟨r, rfl⟩ : ∃ r, n = 7 + r := ⟨n - 7, by omega⟩
      rw [bk, aA]
      push_cast
      exact (ô r (by omega)).2
    · have h1 := ih (n - 18) (by omega) (by omega)
      have h2 := bq ((n - 18 : ℕ) : ℤ)
      have h3 := bz (n - 18) (by omega)
      have h4 := bä (n - 18) (by omega)
      rw [show n - 18 + 18 = n by omega] at h3
      rw [show ((n - 18 : ℕ) : ℤ) + 18 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 6 lie in the box -6 ≤ x ≤ 6, -2 ≤ y ≤ 2 (`small_box`), and
the kernel checks that those of the box are the 95 points of `smallL` (`smallOK_eq`). -/

theorem aκ (x y : ℤ) (s : Fin 9) (h : F (x, y, s) ≤ 6) :
    -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := ac x y s
  omega

/-- The points with F ≤ 6, with their values of F. -/
def ö : List (V × ℤ) :=
  [((0, 0, 0), 0), (((-1), (-1), 3), 1), (((-1), 0, 1), 1), ((0, (-1), 3), 1), ((0, (-1), 6), 1), (((-1), (-1), 6), 2), (((-1), (-1), 8), 2), (((-1), 0, 0), 2), (((-1), 0, 2), 2), ((0, (-1), 7), 2), ((0, (-1), 8), 2), ((0, 0, 2), 2), ((1, (-1), 6), 2), ((1, 0, 0), 2), (((-2), (-1), 3), 3), (((-2), (-1), 8), 3), (((-2), 0, 1), 3), (((-1), (-1), 5), 3), (((-1), (-1), 7), 3), (((-1), 0, 4), 3), ((0, (-1), 4), 3), ((0, (-1), 5), 3), ((0, 0, 1), 3), ((0, 0, 4), 3), ((1, (-1), 3), 3), ((1, (-1), 7), 3), ((1, (-1), 8), 3), (((-2), (-1), 5), 4), (((-2), (-1), 6), 4), (((-2), (-1), 7), 4), (((-2), 0, 0), 4), (((-2), 0, 2), 4), (((-2), 0, 5), 4), (((-1), (-1), 4), 4), (((-1), 0, 5), 4), (((-1), 0, 7), 4), ((0, (-1), 2), 4), ((0, 0, 5), 4), ((0, 0, 7), 4), ((1, (-1), 4), 4), ((1, (-1), 5), 4), ((1, 0, 2), 4), ((2, (-1), 6), 4), ((2, (-1), 7), 4), ((2, 0, 0), 4), (((-3), (-1), 3), 5), (((-3), (-1), 5), 5), (((-3), (-1), 8), 5), (((-3), 0, 1), 5), (((-2), (-1), 4), 5), (((-2), 0, 4), 5), (((-2), 0, 7), 5), (((-2), 0, 8), 5), (((-1), (-1), 1), 5), (((-1), (-1), 2), 5), (((-1), 0, 6), 5), (((-1), 0, 8), 5), ((0, (-1), 1), 5), ((0, 0, 6), 5), ((0, 0, 8), 5), ((1, (-1), 2), 5), ((1, 0, 1), 5), ((1, 0, 4), 5), ((1, 0, 7), 5), ((2, (-1), 3), 5), ((2, (-1), 4), 5), ((2, (-1), 5), 5), ((2, (-1), 8), 5), (((-3), (-1), 4), 6), (((-3), (-1), 6), 6), (((-3), (-1), 7), 6), (((-3), 0, 0), 6), (((-3), 0, 2), 6), (((-3), 0, 5), 6), (((-3), 0, 8), 6), (((-2), (-1), 1), 6), (((-2), (-1), 2), 6), (((-2), 0, 3), 6), (((-2), 0, 6), 6), (((-1), 0, 3), 6), (((-1), 1, 0), 6), ((0, (-1), 0), 6), ((0, 0, 3), 6), ((0, 1, 0), 6), ((1, (-1), 0), 6), ((1, (-1), 1), 6), ((1, 0, 5), 6), ((1, 0, 6), 6), ((1, 0, 8), 6), ((2, (-1), 2), 6), ((2, 0, 2), 6), ((3, (-1), 4), 6), ((3, (-1), 6), 6), ((3, (-1), 7), 6), ((3, 0, 0), 6)]

def aH : List V := ö.map Prod.fst

theorem aω : (ö.all fun q => decide (F q.1 = q.2)) = true := by
  decide +kernel

/-- The potentials, packed: Ac = ATV - 2, Bc = BTV - 6. -/
def ATV (k : ℕ) : ℕ := l 21907080 3 k

def ATN (k : ℕ) : ℤ := (ATV k : ℤ) - 2

def AT (i : Fin 10) : ℤ := ATN i.val

def BTV (k : ℕ) : ℕ := l 531713298435 4 k

def BTN (k : ℕ) : ℤ := (BTV k : ℤ) - 6

def BT (i : Fin 10) : ℤ := BTN i.val

theorem bL : ∀ i : Fin 10, AT i = Ac i ∧ BT i = Bc i := by
  decide +kernel

/-- Some potential exceeds 6 at the box point ((a : ℤ) - 6, (b : ℤ) - 2, s), in natural
numbers: the negative terms moved across. -/
def aQ (a b s : ℕ) : Bool :=
  (List.range 10).any fun i =>
    Nat.blt (12 + ATV i * 6 + 2 * a + BTV i * 2 + 6 * b)
      (ATV i * a + 12 + BTV i * b + 12 + cTV (i + 10 * s))

theorem br (a b : ℕ) (s : Fin 9) (h : aQ a b s.val = true) :
    (6 : ℤ) < F ((a : ℤ) - 6, (b : ℤ) - 2, s) := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hi
  have hl := (Nat.cast_lt (α := ℤ)).mpr (Nat.blt_eq.mp hb)
  have hp := m ((a : ℤ) - 6, (b : ℤ) - 2, s) ⟨i, hi⟩
  obtain ⟨eA, eB⟩ := bL ⟨i, hi⟩
  have e3 := M s ⟨i, hi⟩
  simp only [pot] at hp
  rw [← eA, ← eB, ← e3] at hp
  simp only [AT, BT, ATN, BTN, cT, cTN] at hp
  push_cast at hl hp
  ring_nf at hl hp ⊢
  linarith

def ar : Bool :=
  (List.range 13).all fun a => (List.range 5).all fun b => (List.finRange 9).all fun s =>
    aQ a b s.val || decide (((a : ℤ) - 6, (b : ℤ) - 2, s) ∈ aH)

theorem aw : ar = true := by
  decide +kernel

theorem aη (v : V) (hF : F v ≤ 6) : v ∈ aH := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := aκ x y s hF
  have h := aw
  unfold ar at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x + 6).toNat (by omega) (y + 2).toNat (by omega) s
  have ex : (((x + 6).toNat : ℕ) : ℤ) - 6 = x := by omega
  have ey : (((y + 2).toNat : ℕ) : ℤ) - 2 = y := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · have := br _ _ s h1
    rw [ex, ey] at this
    omega
  · rw [ex, ey] at h1
    exact h1

theorem aθ (n : ℤ) (hn : n ≤ 6) :
    cnt n = (((ö.filter (fun q => decide (q.2 = n))).map Prod.fst).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  have hv := aω
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (aη v (by omega))
    exact ⟨q, ⟨hq, by rw [← hv q hq]; exact h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    rw [hv q hq]
    exact h2

/-- The small spheres in closed form. -/
theorem aé : ∀ n : ℕ, n < 7 →
    (((ö.filter (fun q => decide (q.2 = (n : ℤ)))).map Prod.fst).toFinset).card = b n := by
  decide +kernel

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 7 are counted in
`smallL`, those from 7 on are S(n), and both agree with the closed form b (`a_eq_b`). The step
from n to n + 6, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f.
follow, their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem ae (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, bβ]
  have := μ v
  omega

theorem bω (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = S n := by
  rw [ae]
  exact aX n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem φ (n : ℕ) : a n = b n := by
  rcases (show n < 7 ∨ 7 ≤ n by omega) with h | h
  · rw [ae, aθ _ (by omega)]
    exact aé n h
  · have h1 := bω n h
    rw [bξ n h] at h1
    exact_mod_cast h1

theorem aj : ∀ r : ℕ, r < 6 → bl r = 27 := by
  decide +kernel
theorem aè : ∀ t : ℕ, dv t = 27 := by
  intro t
  rw [dv]
  exact aj _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 6) = a(n) + 27 for n ≥ 1. -/
theorem aN (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + 27 := by
  rw [φ, φ, K n hn, aè]

/-- The steps and the values on one period, by the kernel. -/
theorem am : dv 0 = 27 ∧ Q 0 = 4 ∧ dv 1 = 27 ∧ Q 1 = 9 ∧ dv 2 = 27 ∧ Q 2 = 13 ∧ dv 3 = 27 ∧ Q 3 = 18 ∧ dv 4 = 27 ∧ Q 4 = 23 ∧ dv 5 = 27 ∧ Q 5 = 27 := by
  decide +kernel

/-- The closed form per residue of n mod 6, for n ≥ 1. -/
theorem af (k : ℕ) :
    a (6 * k + 1) = 27 * k + 4 ∧
    a (6 * k + 2) = 27 * k + 9 ∧
    a (6 * k + 3) = 27 * k + 13 ∧
    a (6 * k + 4) = 27 * k + 18 ∧
    a (6 * k + 5) = 27 * k + 23 ∧
    a (6 * k + 6) = 27 * k + 27 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := am
  simp only [φ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6 * k + 1 = 6 * k + (1 + 0) from rfl, L k 0 (by norm_num), c0, c1]
  · rw [show 6 * k + 2 = 6 * k + (1 + 1) from rfl, L k 1 (by norm_num), c2, c3]
  · rw [show 6 * k + 3 = 6 * k + (1 + 2) from rfl, L k 2 (by norm_num), c4, c5]
  · rw [show 6 * k + 4 = 6 * k + (1 + 3) from rfl, L k 3 (by norm_num), c6, c7]
  · rw [show 6 * k + 5 = 6 * k + (1 + 4) from rfl, L k 4 (by norm_num), c8, c9]
  · rw [show 6 * k + 6 = 6 * k + (1 + 5) from rfl, L k 5 (by norm_num), c10, c11]

/-- Controls: the entry's data a(0..49). -/
theorem ah : (List.range 50).map a =
    [1, 4, 9, 13, 18, 23, 27, 31, 36, 40, 45, 50, 54, 58, 63, 67, 72, 77, 81, 85, 90, 94, 99, 104, 108, 112, 117, 121, 126, 131, 135, 139, 144, 148, 153, 158, 162, 166, 171, 175, 180, 185, 189, 193, 198, 202, 207, 212, 216, 220] := by
  rw [show a = b from funext φ]
  decide +kernel

/-- The steps satisfy the recurrence, on one period of the residues. -/
theorem aσ : ∀ t : ℕ, t < 6 → (dv (t + 7) : ℤ) = (dv (t + 6) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem bZ (t : ℕ) : (dv (t + 7) : ℤ) = (dv (t + 6) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 6 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 6, e 7]
  exact aσ (t % 6) (Nat.mod_lt _ (by norm_num))

/-- The recurrence on its first 6 terms, by the kernel. -/
theorem ay : ∀ q : ℕ, q < 6 → (b (q + 8) : ℤ) = b (q + 7) + b (q + 2) - b (q + 1) := by
  decide +kernel

theorem ap (q : ℕ) : (b (q + 8) : ℤ) = b (q + 7) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 6 ∨ 6 ≤ q by omega) with hq | hq
    · exact ay q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 6 := ⟨q - 6, by omega⟩
      have h0 : (b (v + 8) : ℤ) = b (v + 7) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have s1 : b (v + 7) = b (v + 1) + dv (v + 0) := by
        have h := K (v + 1) (by omega)
        rw [show v + 1 + 6 = v + 7 by omega,
          show v + 1 - 1 = v + 0 by omega] at h
        exact h
      have s2 : b (v + 8) = b (v + 2) + dv (v + 1) := by
        have h := K (v + 2) (by omega)
        rw [show v + 2 + 6 = v + 8 by omega,
          show v + 2 - 1 = v + 1 by omega] at h
        exact h
      have s7 : b (v + 13) = b (v + 7) + dv (v + 6) := by
        have h := K (v + 7) (by omega)
        rw [show v + 7 + 6 = v + 13 by omega,
          show v + 7 - 1 = v + 6 by omega] at h
        exact h
      have s8 : b (v + 14) = b (v + 8) + dv (v + 7) := by
        have h := K (v + 8) (by omega)
        rw [show v + 8 + 6 = v + 14 by omega,
          show v + 8 - 1 = v + 7 by omega] at h
        exact h
      have hd := bZ v
      show (b (v + 14) : ℤ) = b (v + 13) + b (v + 8) - b (v + 7)
      omega

/-- The recurrence. -/
theorem aμ : ∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + a (n - 6) - a (n - 7) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 8 := ⟨n - 8, by omega⟩
  rw [show q + 8 - 1 = q + 7 by omega, show q + 8 - 6 = q + 2 by omega, show q + 8 - 7 = q + 1 by omega]
  simp only [φ]
  exact ap q

/-- The coefficients of the g.f. below 8, by the kernel. -/
theorem bγ : ∀ n : ℕ, n < 8 → 1 * (b n : ℤ) - 1 * (if 1 ≤ n then (b (n - 1) : ℤ) else 0) - 1 * (if 6 ≤ n then (b (n - 6) : ℤ) else 0) + 1 * (if 7 ≤ n then (b (n - 7) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 3 + (if n = 2 then (1 : ℤ) else 0) * 5 + (if n = 3 then (1 : ℤ) else 0) * 4 + (if n = 4 then (1 : ℤ) else 0) * 5 + (if n = 5 then (1 : ℤ) else 0) * 5 + (if n = 6 then (1 : ℤ) else 0) * 3 + (if n = 7 then (1 : ℤ) else 0) * 1 := by
  decide +kernel

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 7 - X ^ 6 - X + 1) =
      X ^ 7 + 3 * X ^ 6 + 5 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 7 - X ^ 6 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) - C 1 * (A * X ^ 6) + C 1 * (A * X ^ 7) := by
    simp only [map_one]
    ring
  have e2 : (X ^ 7 + 3 * X ^ 6 + 5 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 3 + X ^ 2 * C 5 + X ^ 3 * C 4 + X ^ 4 * C 5 + X ^ 5 * C 5 + X ^ 6 * C 3 + X ^ 7 * C 1 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, φ]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (bγ n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 8 := ⟨n - 8, by omega⟩
    have h : (b (q + 8) : ℤ) = b (q + 7) + b (q + 2) - b (q + 1) := ap (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 8 - 1 = q + 7 by omega, show q + 8 - 6 = q + 2 by omega, show q + 8 - 7 = q + 1 by omega, show 1 ≤ q + 8 by omega, show 6 ≤ q + 8 by omega, show 7 ≤ q + 8 by omega, show ¬ q + 8 = 0 by omega, show ¬ q + 8 = 1 by omega, show ¬ q + 8 = 2 by omega, show ¬ q + 8 = 3 by omega, show ¬ q + 8 = 4 by omega, show ¬ q + 8 = 5 by omega, show ¬ q + 8 = 6 by omega, show ¬ q + 8 = 7 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 7 - X ^ 6 - X + 1) =
      X ^ 7 + 3 * X ^ 6 + 5 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 := Count.gf

/-- The recurrence. -/
theorem aμ : ∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + a (n - 6) - a (n - 7) := Count.aμ

/-- Controls: the entry's data a(0..49). -/
theorem ah : (List.range 50).map a =
    [1, 4, 9, 13, 18, 23, 27, 31, 36, 40, 45, 50, 54, 58, 63, 67, 72, 77, 81, 85, 90, 94, 99, 104, 108, 112, 117, 121, 126, 131, 135, 139, 144, 148, 153, 158, 162, 166, 171, 175, 180, 185, 189, 193, 198, 202, 207, 212, 216, 220] := Count.ah

/-- The step a(n + 6) = a(n) + 27 for n ≥ 1. -/
theorem aN (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + 27 := Count.aN n hn

/-- The closed form per residue of n mod 6, for n ≥ 1. -/
theorem af (k : ℕ) :
    a (6 * k + 1) = 27 * k + 4 ∧
    a (6 * k + 2) = 27 * k + 9 ∧
    a (6 * k + 3) = 27 * k + 13 ∧
    a (6 * k + 4) = 27 * k + 18 ∧
    a (6 * k + 5) = 27 * k + 23 ∧
    a (6 * k + 6) = 27 * k + 27 := Count.af k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem aγ :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 7 - X ^ 6 - X + 1) =
      X ^ 7 + 3 * X ^ 6 + 5 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + a (n - 6) - a (n - 7) :=
  ⟨gf, aμ⟩

end OMA.S_oeis_a312941

theorem OMA.solution : type_of% @OMA.S_oeis_a312941.main :=
  OMA.S_oeis_a312941.aγ
