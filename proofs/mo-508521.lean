import OMAStatements.S_mo_508521

/-! Proof by a kernel-checked enumeration. The twelve edges are numbered and edge sets are coded
as 12-bit masks; connectivity is decided by growing the component of the lowest edge, and the
rotation classes are counted through their least mask. -/

namespace OMA.Helpers_mo_508521
open OMA.S_mo_508521 Finset

/-! ## Computation on 12-bit masks -/

def tb (c j : ℕ) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight c j)) 0)

def actL : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | v :: L, m, j => Nat.lor (cond (tb m j) v 0) (actL L m (j + 1))

/-- neighbour masks of the edges -/
def NBl : List ℕ := [817, 3122, 964, 3272, 1299, 2595, 1356, 2700, 341, 677, 1114, 2218]

def nbm (c : ℕ) : ℕ := actL NBl c 0

def step (m c : ℕ) : ℕ := Nat.lor c (Nat.land (nbm c) m)

def loop (m : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => cond (Nat.beq (step m c) c) c (loop m n (step m c))

def hd (m : ℕ) : ℕ := cond (tb m 0) 0 (cond (tb m 1) 1 (cond (tb m 2) 2 (cond (tb m 3) 3 (cond (tb m 4) 4 (cond (tb m 5) 5 (cond (tb m 6) 6 (cond (tb m 7) 7 (cond (tb m 8) 8 (cond (tb m 9) 9 (cond (tb m 10) 10 (11)))))))))))

def cl (m : ℕ) : ℕ := loop m 11 (2 ^ hd m)

def dirB (m : ℕ) : Bool := !(Nat.beq (Nat.land m 15) 0) && !(Nat.beq (Nat.land m 240) 0) &&
  !(Nat.beq (Nat.land m 3840) 0)

def iocB (m : ℕ) : Bool := !(Nat.beq m 4095) && dirB m && !(Nat.beq m 0) && Nat.beq (cl m) m

def actT (g : List ℕ) (m : ℕ) : ℕ := actL (g.map (2 ^ ·)) m 0

/-- the 24 rotations, as permutations of the edge numbers -/
def Gt : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11],
   [0,2,1,3,9,8,11,10,5,4,7,6],
   [1,0,3,2,5,4,7,6,11,10,9,8],
   [1,3,0,2,10,11,8,9,4,5,6,7],
   [2,0,3,1,8,9,10,11,6,7,4,5],
   [2,3,0,1,7,6,5,4,9,8,11,10],
   [3,1,2,0,11,10,9,8,7,6,5,4],
   [3,2,1,0,6,7,4,5,10,11,8,9],
   [4,5,6,7,1,0,3,2,10,8,11,9],
   [4,6,5,7,8,10,9,11,0,1,2,3],
   [5,4,7,6,0,1,2,3,9,11,8,10],
   [5,7,4,6,11,9,10,8,1,0,3,2],
   [6,4,7,5,10,8,11,9,3,2,1,0],
   [6,7,4,5,2,3,0,1,8,10,9,11],
   [7,5,6,4,9,11,8,10,2,3,0,1],
   [7,6,5,4,3,2,1,0,11,9,10,8],
   [8,9,10,11,0,2,1,3,4,6,5,7],
   [8,10,9,11,6,4,7,5,2,0,3,1],
   [9,8,11,10,2,0,3,1,7,5,6,4],
   [9,11,8,10,5,7,4,6,0,2,1,3],
   [10,8,11,9,4,6,5,7,1,3,0,2],
   [10,11,8,9,3,1,2,0,6,4,7,5],
   [11,9,10,8,7,5,6,4,3,1,2,0],
   [11,10,9,8,1,3,0,2,5,7,4,6]]

def canB (m : ℕ) : Bool := iocB m && Gt.all (fun g => !iocB (actT g m) || Nat.ble m (actT g m))

set_option maxRecDepth 100000 in
theorem D_cut : (List.range 4096).all (fun m => Nat.beq m 0 || Nat.beq (cl m) m ||
    Nat.beq (step m (cl m)) (cl m)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem D_hd : (List.range 4096).all (fun m => Nat.beq m 0 || (tb m (hd m) && Nat.ble (hd m + 1) 12)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem D_count : ((range 4096).filter (fun m => canB m = true)).card = 122 := by decide +kernel

/-! ## Bits -/

theorem tb_eq (c j : ℕ) : tb c j = c.testBit j := by
  unfold tb Nat.testBit
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight c j)) 0
  · have := Nat.ne_of_beq_eq_false h
    simp only [Bool.not_false]
    exact (bne_iff_ne.mpr this).symm
  · have := Nat.eq_of_beq_eq_true h
    simp only [Bool.not_true]
    exact (bne_eq_false_iff_eq.mpr this).symm

theorem bits_hi {m : ℕ} (hm : m < 4096) {k : ℕ} (hk : 12 ≤ k) : m.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
    calc (4096 : ℕ) = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk))

theorem lt_of_bits {m : ℕ} (h : ∀ k, 12 ≤ k → m.testBit k = false) : m < 4096 := by
  have := Nat.lt_pow_two_of_testBit m (n := 12) (fun i hi => h i hi)
  simpa using this

theorem cond_tb (b : Bool) (v k : ℕ) : (cond b v 0).testBit k = (b && v.testBit k) := by
  cases b <;> simp

theorem actL_tb (L : List ℕ) (m j0 k : ℕ) :
    (actL L m j0).testBit k = true ↔
      ∃ i < L.length, m.testBit (j0 + i) = true ∧ (L.getD i 0).testBit k = true := by
  induction L generalizing j0 with
  | nil => simp [actL]
  | cons v L ih =>
    have e : actL (v :: L) m j0 = (cond (tb m j0) v 0) ||| actL L m (j0 + 1) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, cond_tb, tb_eq, Bool.and_eq_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
      · exact ⟨0, by simp, by simpa using h1, by simpa using h2⟩
      · exact ⟨i + 1, by simp; omega, by rw [show j0 + (i + 1) = j0 + 1 + i by omega]; exact h1,
          by simpa using h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      rcases i with _ | i
      · left; exact ⟨by simpa using h1, by simpa using h2⟩
      · right
        exact ⟨i, by simp at hi; omega, by rw [show j0 + 1 + i = j0 + (i + 1) by omega]; exact h1,
          by simpa using h2⟩

theorem nbm_tb (c k : ℕ) :
    (nbm c).testBit k = true ↔ ∃ i < 12, c.testBit i = true ∧ (NBl.getD i 0).testBit k = true := by
  rw [nbm, actL_tb]
  simp [NBl]

theorem step_tb (m c k : ℕ) :
    (step m c).testBit k = true ↔ c.testBit k = true ∨ ((nbm c).testBit k = true ∧ m.testBit k = true) := by
  show (c ||| (nbm c &&& m)).testBit k = true ↔ _
  simp [Nat.testBit_or, Nat.testBit_and]

theorem loop_inv (m : ℕ) (Q : ℕ → Prop) (h : ∀ c, Q c → Q (step m c)) :
    ∀ n c, Q c → Q (loop m n c) := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    show Q (cond (Nat.beq (step m c) c) c (loop m n (step m c)))
    cases Nat.beq (step m c) c
    · exact ih _ (h c hc)
    · exact hc

theorem land_ne_zero (x y : ℕ) : Nat.land x y ≠ 0 ↔ ∃ k, x.testBit k = true ∧ y.testBit k = true := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    show (x &&& y).testBit i = _
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit i
    · rfl
    · simpa using hn i hx
  · rintro ⟨k, h1, h2⟩ h
    have : (x &&& y).testBit k = true := by rw [Nat.testBit_and, h1, h2]; rfl
    rw [show x &&& y = Nat.land x y from rfl, h, Nat.zero_testBit] at this
    exact absurd this (by simp)

theorem mask_tb (M lo k : ℕ) (hM : M < 4096) (h : ∀ k < 12, M.testBit k = decide (lo ≤ k ∧ k < lo + 4)) :
    M.testBit k = true ↔ lo ≤ k ∧ k < lo + 4 ∧ k < 12 := by
  rcases Nat.lt_or_ge k 12 with hk | hk
  · rw [h k hk]; simp; omega
  · rw [bits_hi hM hk]; simp; omega

theorem beqf (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  refine ⟨Nat.ne_of_beq_eq_false, fun h => ?_⟩
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! ## The cube -/

def vx (n : ℕ) : Vertex := fun i => n.testBit i

def P : Fin 12 → ℕ × ℕ := ![(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7)]

def E (j : Fin 12) : Finset Vertex := {vx (P j).1, vx (P j).2}

def code (v : Vertex) : ℕ := (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)

def sig (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (j : Fin 12) : Fin 12 :=
  let a := code (rot π s (vx (P j).1))
  let b := code (rot π s (vx (P j).2))
  ((List.finRange 12).find? (fun k => P k == (min a b, max a b))).getD 0

def sigL (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : List ℕ := (List.finRange 12).map (fun j => (sig π s j : ℕ))

theorem edges_eq : edges = univ.image E := by decide +kernel

theorem E_inj' : ∀ a b : Fin 12, E a = E b → a = b := by decide +kernel

theorem E_inj : Function.Injective E := fun a b h => E_inj' a b h

theorem sig_spec : ∀ π s j, (E j).image (rot π s) = E (sig π s j) := by decide +kernel

theorem adj_iff : ∀ j k : Fin 12, (E j ∩ E k).Nonempty ↔ (NBl.getD j 0).testBit k = true := by
  decide +kernel

theorem nb_symm : ∀ j k : Fin 12, (NBl.getD j 0).testBit k = (NBl.getD k 0).testBit j := by
  decide +kernel

theorem Dir_E : ∀ (j : Fin 12) (i : Fin 3), Dir (E j) i ↔ (j : ℕ) / 4 = i := by decide +kernel

theorem R_mem : ∀ π s, IsRot π s → sigL π s ∈ Gt := by decide +kernel

theorem R_surj : ∀ g ∈ Gt, ∃ π s, IsRot π s ∧ sigL π s = g := by decide +kernel

theorem R_get : ∀ π s (j : Fin 12), (sigL π s).getD j 0 = sig π s j := by decide +kernel

theorem G_wf : ∀ g ∈ Gt, g.length = 12 ∧ ∀ x ∈ g, x < 12 := by decide +kernel

theorem G_id : List.range 12 ∈ Gt := by decide +kernel

theorem G_comp : ∀ g ∈ Gt, ∀ h ∈ Gt, h.map (fun j => g.getD j 0) ∈ Gt := by decide +kernel

theorem G_inv : ∀ g ∈ Gt, ∃ h ∈ Gt, g.map (fun j => h.getD j 0) = List.range 12 := by decide +kernel

/-! ## Masks and edge sets -/

def toS (m : ℕ) : Finset (Fin 12) := univ.filter (fun i => m.testBit i = true)

def F (m : ℕ) : Finset (Finset Vertex) := (toS m).image E

theorem toS_inj {m m' : ℕ} (hm : m < 4096) (hm' : m' < 4096) (h : toS m = toS m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i 12 with hi | hi
  · have := congrArg (fun T => (⟨i, hi⟩ : Fin 12) ∈ T) h
    simp only [toS, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases h1 : m.testBit i <;> cases h2 : m'.testBit i <;> simp_all
  · rw [bits_hi hm hi, bits_hi hm' hi]

theorem toS_surj (T : Finset (Fin 12)) : ∃ m < 4096, toS m = T := by
  have hinj : Set.InjOn toS (range 4096 : Set ℕ) := fun a ha b hb h =>
    toS_inj (by simpa using ha) (by simpa using hb) h
  have hc : ((range 4096).image toS).card = 4096 := by rw [card_image_of_injOn hinj, card_range]
  have huniv : (range 4096).image toS = univ := eq_univ_of_card _ (by rw [hc]; simp)
  have : T ∈ (range 4096).image toS := by rw [huniv]; exact mem_univ _
  simpa using this

theorem F_inj {m m' : ℕ} (hm : m < 4096) (hm' : m' < 4096) (h : F m = F m') : m = m' :=
  toS_inj hm hm' (image_injective E_inj h)

theorem mem_F (m : ℕ) (j : Fin 12) : E j ∈ F m ↔ m.testBit j = true := by
  simp [F, toS, E_inj.eq_iff]

theorem F_sub (m : ℕ) : F m ⊆ edges := by
  rw [edges_eq]; exact image_subset_image (subset_univ _)

theorem sub_edges (S : Finset (Finset Vertex)) (h : S ⊆ edges) : ∃ m < 4096, F m = S := by
  obtain ⟨m, hm, he⟩ := toS_surj (univ.filter (fun j => E j ∈ S))
  refine ⟨m, hm, ?_⟩
  rw [F, he]
  ext e
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro he'
    have := h he'
    rw [edges_eq, mem_image] at this
    obtain ⟨j, -, rfl⟩ := this
    exact ⟨j, he', rfl⟩

theorem ne_zero_iff {m : ℕ} (hm : m < 4096) : m ≠ 0 ↔ ∃ j : Fin 12, m.testBit j = true := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    rcases Nat.lt_or_ge i 12 with hi | hi
    · simpa using hn ⟨i, hi⟩
    · exact bits_hi hm hi
  · rintro ⟨j, hj⟩ rfl
    simp at hj

theorem F_nonempty {m : ℕ} (hm : m < 4096) : (F m).Nonempty ↔ m ≠ 0 := by
  rw [ne_zero_iff hm, F, image_nonempty]
  simp [Finset.Nonempty, toS]

/-! ## Connectivity -/

def CC (m : ℕ) : Prop := ∀ t < 4096, (∀ k, t.testBit k = true → m.testBit k = true) → t ≠ 0 → t ≠ m →
  ∃ j k : Fin 12, t.testBit j = true ∧ m.testBit k = true ∧ t.testBit k = false ∧
    (NBl.getD j 0).testBit k = true

theorem conn_iff {m : ℕ} (hm : m < 4096) : Conn (F m) ↔ m ≠ 0 ∧ CC m := by
  unfold Conn
  rw [F_nonempty hm]
  refine and_congr_right fun _ => ?_
  constructor
  · intro H t ht hsub ht0 htm
    have hT : F t ∈ (F m).powerset := by
      rw [mem_powerset]
      refine image_subset_image ?_
      intro j hj
      simp only [toS, mem_filter, mem_univ, true_and] at hj ⊢
      exact hsub _ hj
    obtain ⟨e, he, f, hf, hft, hef⟩ := H _ hT ((F_nonempty ht).2 ht0) (fun h => htm (F_inj ht hm h))
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
    simp only [toS, mem_filter, mem_univ, true_and] at hj hk
    refine ⟨j, k, hj, hk, ?_, (adj_iff j k).1 hef⟩
    rw [mem_F] at hft
    simpa using hft
  · intro H T hT hne hTS
    rw [mem_powerset] at hT
    obtain ⟨t, ht, rfl⟩ := sub_edges T (hT.trans (F_sub m))
    have hsub : ∀ k, t.testBit k = true → m.testBit k = true := by
      intro k hk
      rcases Nat.lt_or_ge k 12 with hk' | hk'
      · have := hT ((mem_F t ⟨k, hk'⟩).2 hk)
        exact (mem_F m ⟨k, hk'⟩).1 this
      · rw [bits_hi ht hk'] at hk; exact absurd hk (by simp)
    obtain ⟨j, k, h1, h2, h3, h4⟩ := H t ht hsub ((F_nonempty ht).1 hne) (fun h => hTS (by rw [h]))
    refine ⟨E j, (mem_F t j).2 h1, E k, (mem_F m k).2 h2, ?_, (adj_iff j k).2 h4⟩
    rw [mem_F]; simp [h3]

theorem hd_spec {m : ℕ} (hm : m < 4096) (h0 : m ≠ 0) : m.testBit (hd m) = true ∧ hd m < 12 := by
  have := List.all_eq_true.mp D_hd m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq] at this
  rcases this with h | ⟨h1, h2⟩
  · exact absurd h h0
  · exact ⟨by rw [← tb_eq]; exact h1, by omega⟩

theorem cl_sub {m : ℕ} (hm : m < 4096) (h0 : m ≠ 0) :
    (∀ k, (cl m).testBit k = true → m.testBit k = true) ∧ (cl m).testBit (hd m) = true := by
  obtain ⟨hh, -⟩ := hd_spec hm h0
  apply loop_inv m (fun c => (∀ k, c.testBit k = true → m.testBit k = true) ∧ c.testBit (hd m) = true)
  · rintro c ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, (step_tb m c _).2 (Or.inl h2)⟩
    rcases (step_tb m c k).1 hk with h | ⟨-, h⟩
    · exact h1 k h
    · exact h
  · refine ⟨fun k hk => ?_, by rw [Nat.testBit_two_pow]; simp⟩
    rw [Nat.testBit_two_pow] at hk
    simp at hk
    rw [← hk]; exact hh

theorem CC_of_cl {m : ℕ} (hm : m < 4096) (h0 : m ≠ 0) (hc : cl m = m) : CC m := by
  intro t ht hsub ht0 htm
  by_contra hno
  push Not at hno
  obtain ⟨hh, hh12⟩ := hd_spec hm h0
  have inv := loop_inv m (fun c => (∀ k, c.testBit k = true → m.testBit k = true) ∧
      ∀ k, c.testBit k = true → t.testBit k = t.testBit (hd m)) (by
    rintro c ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases (step_tb m c k).1 hk with h | ⟨-, h⟩
      · exact h1 k h
      · exact h
    · rcases (step_tb m c k).1 hk with h | ⟨hn, hmk⟩
      · exact h2 k h
      · obtain ⟨i, hi, hci, hik⟩ := (nbm_tb c k).1 hn
        rw [← h2 i hci]
        have hk12 : k < 12 := by
          by_contra hk; rw [bits_hi hm (by omega)] at hmk; exact absurd hmk (by simp)
        cases hti : t.testBit i <;> cases htk : t.testBit k
        · rfl
        · have := hno ⟨k, hk12⟩ ⟨i, hi⟩ htk (h1 i hci) hti
          rw [nb_symm] at this
          exact absurd hik this
        · exact absurd hik (hno ⟨i, hi⟩ ⟨k, hk12⟩ hti hmk htk)
        · rfl) 11 (2 ^ hd m) (by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [Nat.testBit_two_pow] at hk; simp at hk; rw [← hk]; exact hh
    · rw [Nat.testBit_two_pow] at hk; simp at hk; rw [hk])
  have key : ∀ k, m.testBit k = true → t.testBit k = t.testBit (hd m) := by
    intro k hk; apply inv.2; change (cl m).testBit k = true; rw [hc]; exact hk
  cases hth : t.testBit (hd m)
  · apply ht0
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    cases htk : t.testBit k
    · rfl
    · have := key k (hsub k htk); rw [htk, hth] at this; exact this
  · apply htm
    apply Nat.eq_of_testBit_eq
    intro k
    cases hmk : m.testBit k
    · cases htk : t.testBit k
      · rfl
      · rw [hsub k htk] at hmk; exact absurd hmk (by simp)
    · rw [key k hmk, hth]

theorem not_CC {m : ℕ} (hm : m < 4096) (h0 : m ≠ 0) (hc : cl m ≠ m) (hs : step m (cl m) = cl m) :
    ¬ CC m := by
  intro H
  obtain ⟨hsub, hh⟩ := cl_sub hm h0
  have hlt : cl m < 4096 := lt_of_bits fun k hk => by
    cases h : (cl m).testBit k
    · rfl
    · have := hsub k h; rw [bits_hi hm hk] at this; exact absurd this (by simp)
  obtain ⟨j, k, h1, h2, h3, h4⟩ := H (cl m) hlt hsub (fun h => by rw [h, Nat.zero_testBit] at hh; exact absurd hh (by simp)) hc
  have : (step m (cl m)).testBit k = true :=
    (step_tb m _ _).2 (Or.inr ⟨(nbm_tb _ _).2 ⟨j, j.isLt, h1, h4⟩, h2⟩)
  rw [hs, h3] at this
  exact absurd this (by simp)

theorem conn_iff2 {m : ℕ} (hm : m < 4096) : Conn (F m) ↔ m ≠ 0 ∧ cl m = m := by
  rw [conn_iff hm]
  constructor
  · rintro ⟨h0, hC⟩
    refine ⟨h0, ?_⟩
    have := List.all_eq_true.mp D_cut m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, Nat.beq_eq] at this
    rcases this with (h | h) | h
    · exact absurd h h0
    · exact h
    · by_contra hc; exact not_CC hm h0 hc h hC
  · rintro ⟨h0, hc⟩; exact ⟨h0, CC_of_cl hm h0 hc⟩

/-! ## Directions and the full cube -/

theorem dir_iff {m : ℕ} (hm : m < 4096) : (∀ i : Fin 3, ∃ e ∈ F m, Dir e i) ↔ dirB m = true := by
  have key : ∀ (M lo : ℕ), M < 4096 → (∀ k < 12, M.testBit k = decide (lo ≤ k ∧ k < lo + 4)) → lo % 4 = 0 →
      (Nat.land m M ≠ 0 ↔ ∃ j : Fin 12, m.testBit j = true ∧ (j : ℕ) / 4 = lo / 4) := by
    intro M lo hM h hlo
    rw [land_ne_zero]
    constructor
    · rintro ⟨k, h1, h2⟩
      obtain ⟨a, b, c⟩ := (mask_tb M lo k hM h).1 h2
      exact ⟨⟨k, c⟩, h1, by simp; omega⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨j, h1, (mask_tb M lo j hM h).2 ⟨by omega, by omega, j.isLt⟩⟩
  have e0 := key 15 0 (by norm_num) (by decide) (by norm_num)
  have e1 := key 240 4 (by norm_num) (by decide) (by norm_num)
  have e2 := key 3840 8 (by norm_num) (by decide) (by norm_num)
  have hD : ∀ i : Fin 3, (∃ e ∈ F m, Dir e i) ↔ ∃ j : Fin 12, m.testBit j = true ∧ (j : ℕ) / 4 = i := by
    intro i
    simp only [F, mem_image, toS, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hd⟩; exact ⟨j, hj, (Dir_E j i).1 hd⟩
    · rintro ⟨j, hj, hd⟩; exact ⟨E j, ⟨j, hj, rfl⟩, (Dir_E j i).2 hd⟩
  simp only [hD]
  have hb : dirB m = true ↔ Nat.land m 15 ≠ 0 ∧ Nat.land m 240 ≠ 0 ∧ Nat.land m 3840 ≠ 0 := by
    unfold dirB
    simp only [Bool.and_eq_true, Bool.not_eq_true', beqf, and_assoc]
  rw [hb, e0, e1, e2]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem toS_full : toS 4095 = univ := by decide +kernel

theorem edges_F : edges = F 4095 := by rw [edges_eq, F, toS_full]

theorem ioc_iff {m : ℕ} (hm : m < 4096) : IOC (F m) ↔ iocB m = true := by
  unfold IOC
  rw [dir_iff hm, conn_iff2 hm, edges_F]
  have hne : F m ≠ F 4095 ↔ m ≠ 4095 := ⟨fun h e => h (by rw [e]), fun h e => h (F_inj hm (by norm_num) e)⟩
  rw [hne]
  have hs : F m ⊆ F 4095 := edges_F ▸ F_sub m
  simp only [iocB, Bool.and_eq_true, Bool.not_eq_true', beqf, Nat.beq_eq, and_assoc]
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

/-! ## Rotations -/

theorem getD_el {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_map_lt {f : ℕ → ℕ} {g : List ℕ} {i : ℕ} (hi : i < g.length) :
    (g.map f).getD i 0 = f (g.getD i 0) := by
  rw [getD_el (by simpa using hi), List.getElem_map, getD_el hi]

theorem actT_tb {g : List ℕ} (hl : g.length = 12) (m k : ℕ) :
    (actT g m).testBit k = true ↔ ∃ i < 12, m.testBit i = true ∧ g.getD i 0 = k := by
  rw [actT, actL_tb]
  simp only [List.length_map, hl, zero_add]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [getD_map_lt (by omega), Nat.testBit_two_pow] at h2
    exact ⟨i, hi, h1, by simpa using h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, hi, h1, ?_⟩
    rw [getD_map_lt (by omega), Nat.testBit_two_pow]; simpa using h2

theorem getD_lt {g : List ℕ} (hg : g ∈ Gt) {i : ℕ} (hi : i < 12) : g.getD i 0 < 12 := by
  have hl := (G_wf g hg).1
  rw [getD_el (by omega)]
  exact (G_wf g hg).2 _ (List.getElem_mem _)

theorem actT_lt {g : List ℕ} (hg : g ∈ Gt) (m : ℕ) : actT g m < 4096 := lt_of_bits fun k hk => by
  cases h : (actT g m).testBit k
  · rfl
  · obtain ⟨i, hi, -, h2⟩ := (actT_tb (G_wf g hg).1 m k).1 h
    have := getD_lt hg hi
    omega

theorem toS_actT (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (m : ℕ) :
    toS (actT (sigL π s) m) = (toS m).image (sig π s) := by
  have hl : (sigL π s).length = 12 := by simp [sigL]
  ext k
  simp only [toS, mem_filter, mem_univ, true_and, mem_image, actT_tb hl]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨⟨i, hi⟩, h1, Fin.ext ?_⟩
    rw [← h2, ← R_get π s ⟨i, hi⟩]
  · rintro ⟨i, h1, rfl⟩
    exact ⟨i, i.isLt, h1, R_get π s i⟩

theorem F_rot (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (m : ℕ) :
    (F m).image (fun e => e.image (rot π s)) = F (actT (sigL π s) m) := by
  rw [F, F, toS_actT, image_image, image_image]
  apply image_congr
  intro j _
  simp only [Function.comp_apply]
  exact sig_spec π s j

theorem congr_iff {m m' : ℕ} (hm : m < 4096) (hm' : m' < 4096) :
    Congr (F m) (F m') ↔ ∃ g ∈ Gt, m' = actT g m := by
  unfold Congr
  constructor
  · rintro ⟨π, s, hr, h⟩
    rw [F_rot] at h
    exact ⟨sigL π s, R_mem π s hr, F_inj hm' (actT_lt (R_mem π s hr) m) h⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨π, s, hr, rfl⟩ := R_surj g hg
    exact ⟨π, s, hr, by rw [F_rot]⟩

theorem actT_comp {g h : List ℕ} (hg : g ∈ Gt) (hh : h ∈ Gt) (m : ℕ) :
    actT g (actT h m) = actT (h.map (fun j => g.getD j 0)) m := by
  have hlh := (G_wf h hh).1
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, actT_tb (G_wf g hg).1, actT_tb (by simp [hlh])]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    obtain ⟨i', hi', h1', h2'⟩ := (actT_tb hlh m i).1 h1
    refine ⟨i', hi', h1', ?_⟩
    rw [getD_map_lt (by omega), h2', h2]
  · rintro ⟨i', hi', h1', h2'⟩
    rw [getD_map_lt (by omega)] at h2'
    exact ⟨h.getD i' 0, getD_lt hh hi', (actT_tb hlh m _).2 ⟨i', hi', h1', rfl⟩, h2'⟩

theorem actT_id {m : ℕ} (hm : m < 4096) : actT (List.range 12) m = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, actT_tb (by simp)]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [getD_el (by simpa using hi), List.getElem_range] at h2
    rw [← h2]; exact h1
  · intro h
    have hk : k < 12 := by
      by_contra hk; rw [bits_hi hm (by omega)] at h; exact absurd h (by simp)
    exact ⟨k, hk, h, by rw [getD_el (by simpa using hk), List.getElem_range]⟩

theorem orbit {m : ℕ} (hm : m < 4096) {g0 : List ℕ} (hg0 : g0 ∈ Gt) (t : ℕ) :
    (∃ g ∈ Gt, t = actT g (actT g0 m)) ↔ (∃ g ∈ Gt, t = actT g m) := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨_, G_comp g hg g0 hg0, actT_comp hg hg0 m⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hinv⟩ := G_inv g0 hg0
    refine ⟨h.map (fun j => g.getD j 0), G_comp g hg h hh, ?_⟩
    rw [← actT_comp hg hh, actT_comp hh hg0, hinv, actT_id hm]

/-! ## Counting the classes -/

theorem iocs_eq : iocs = ((range 4096).filter (fun m => iocB m = true)).image F := by
  ext S
  simp only [iocs, mem_filter, mem_powerset, mem_image, mem_range]
  constructor
  · rintro ⟨hS, hI⟩
    obtain ⟨m, hm, rfl⟩ := sub_edges S hS
    exact ⟨m, ⟨hm, (ioc_iff hm).1 hI⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hb⟩, rfl⟩
    exact ⟨F_sub m, (ioc_iff hm).2 hb⟩

theorem canB_iff (m : ℕ) :
    canB m = true ↔ iocB m = true ∧ ∀ g ∈ Gt, iocB (actT g m) = true → m ≤ actT g m := by
  simp only [canB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
  refine and_congr_right fun _ => forall₂_congr fun g _ => ?_
  cases iocB (actT g m) <;> simp

def Mset : Finset ℕ := (range 4096).filter (fun m => iocB m = true)

def Cset : Finset ℕ := (range 4096).filter (fun m => canB m = true)

def cls (m : ℕ) : Finset (Finset (Finset Vertex)) := (Mset.image F).filter (Congr (F m))

theorem memM {t : ℕ} : t ∈ Mset ↔ t < 4096 ∧ iocB t = true := by simp [Mset]

theorem mem_cls {m t : ℕ} (hm : m < 4096) (ht : t < 4096) :
    F t ∈ cls m ↔ iocB t = true ∧ ∃ g ∈ Gt, t = actT g m := by
  simp only [cls, mem_filter, mem_image]
  rw [congr_iff hm ht]
  constructor
  · rintro ⟨⟨t', ht', he⟩, h⟩
    rw [memM] at ht'
    obtain rfl := F_inj ht'.1 ht he
    exact ⟨ht'.2, h⟩
  · rintro ⟨hb, h⟩
    exact ⟨⟨t, memM.2 ⟨ht, hb⟩, rfl⟩, h⟩

theorem cls_eq {m m1 : ℕ} (hm : m < 4096) (hm1 : m1 < 4096)
    (ho : ∀ t, (∃ g ∈ Gt, t = actT g m1) ↔ (∃ g ∈ Gt, t = actT g m)) : cls m1 = cls m := by
  ext S
  constructor
  · intro hS
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_filter.1 hS).1
    have ht' := (memM.1 ht).1
    rw [mem_cls hm1 ht'] at hS
    rw [mem_cls hm ht', ← ho]; exact hS
  · intro hS
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_filter.1 hS).1
    have ht' := (memM.1 ht).1
    rw [mem_cls hm ht'] at hS
    rw [mem_cls hm1 ht', ho]; exact hS

theorem img_eq : Mset.image cls = Cset.image cls := by
  apply Subset.antisymm
  · intro X hX
    obtain ⟨m, hmM, rfl⟩ := mem_image.1 hX
    obtain ⟨hm, hbm⟩ := memM.1 hmM
    have hmO : m ∈ (Gt.toFinset.image (fun g => actT g m)).filter (fun x => iocB x = true) := by
      rw [mem_filter, mem_image]
      exact ⟨⟨List.range 12, List.mem_toFinset.2 G_id, actT_id hm⟩, hbm⟩
    have hOne : ((Gt.toFinset.image (fun g => actT g m)).filter (fun x => iocB x = true)).Nonempty := ⟨m, hmO⟩
    have h0 := min'_mem _ hOne
    rw [mem_filter, mem_image] at h0
    obtain ⟨⟨g0, hg0, he0⟩, hb0⟩ := h0
    rw [List.mem_toFinset] at hg0
    have hm0 : (((Gt.toFinset.image (fun g => actT g m)).filter (fun x => iocB x = true))).min' hOne < 4096 :=
      he0 ▸ actT_lt hg0 m
    refine mem_image.2 ⟨_, ?_, cls_eq hm hm0 (fun t => by rw [← he0]; exact orbit hm hg0 t)⟩
    rw [Cset, mem_filter, mem_range, canB_iff]
    refine ⟨hm0, hb0, fun g hg hb => ?_⟩
    apply min'_le
    rw [mem_filter, mem_image]
    refine ⟨⟨_, List.mem_toFinset.2 (G_comp g hg g0 hg0), ?_⟩, hb⟩
    rw [← he0, actT_comp hg hg0]
  · apply image_subset_image
    intro m hm
    rw [Cset, mem_filter, canB_iff] at hm
    exact memM.2 ⟨mem_range.1 hm.1, hm.2.1⟩

theorem inj : Set.InjOn cls Cset := by
  intro m hmC m' hm'C he
  rw [mem_coe, Cset, mem_filter, mem_range, canB_iff] at hmC hm'C
  obtain ⟨hm, hbm, hcm⟩ := hmC
  obtain ⟨hm', hbm', hcm'⟩ := hm'C
  have h1 : F m' ∈ cls m := by rw [he, mem_cls hm' hm']; exact ⟨hbm', _, G_id, (actT_id hm').symm⟩
  have h2 : F m ∈ cls m' := by rw [← he, mem_cls hm hm]; exact ⟨hbm, _, G_id, (actT_id hm).symm⟩
  obtain ⟨-, g, hg, e1⟩ := (mem_cls hm hm').1 h1
  obtain ⟨-, g', hg', e2⟩ := (mem_cls hm' hm).1 h2
  have a1 := hcm g hg (e1 ▸ hbm')
  have a2 := hcm' g' hg' (e2 ▸ hbm)
  rw [← e1] at a1
  rw [← e2] at a2
  omega

theorem result : type_of% @OMA.S_mo_508521.main := by
  show (iocs.image (fun S => iocs.filter (Congr S))).card = 122
  rw [iocs_eq, image_image]
  show (Mset.image cls).card = 122
  rw [img_eq, card_image_of_injOn inj]
  exact D_count

end OMA.Helpers_mo_508521

theorem OMA.solution : type_of% @OMA.S_mo_508521.main := OMA.Helpers_mo_508521.result
