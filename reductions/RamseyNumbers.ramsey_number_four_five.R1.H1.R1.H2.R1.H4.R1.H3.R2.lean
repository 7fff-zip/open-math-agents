import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Reduce the 8-by-16 gluing to first columns of weights three and four.
Under the dihedral symmetries of the fixed eight-vertex graph, the 256
possible first columns give 30 binary bracelets. We choose the largest
crossing in its row and column automorphism orbit. The kernel checks a
resolution refutation for each of the 17 bracelets of weights zero through
two and five through eight, leaving five bracelets of weight three and eight
of weight four. Row zero is the high bit of a first-column word.

The generic clique transport, orbit normalization, and resolution checker
are adapted from Cole Dexter's fixed-graph gluing proof, PR #52414.
The fixed-graph instance, conditioned certificate data, and classification
below are specific to this gluing. -/


namespace OMA.R45
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
private theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨i, hi, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_⟩
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := i * 16 + j
      set v := getAt al i * 16 + getAt ag j
      have hu_lt : u < n * 16 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private def columnClauses (n col : Nat) : List (Nat × Nat) :=
  (List.finRange n).map fun i =>
    if col.testBit (n - 1 - i.val) then (bit (i.val * 16), 0)
    else (0, bit (i.val * 16))

private lemma columnClauses_sound {n col : Nat} {a : Nat → Bool}
    (ha : ∀ i : Fin n, a (i.val * 16) = col.testBit (n - 1 - i.val)) :
    ∀ cl ∈ columnClauses n col, validCl a cl := by
  intro cl hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  split
  next h =>
    refine ⟨by simp, i.val * 16, Or.inl ⟨by simp [testBit_bit], (ha i).trans h⟩⟩
  next h =>
    refine ⟨by simp, i.val * 16, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩
    simpa [ha i] using Bool.eq_false_iff.mpr h

private def checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat) : Bool :=
  let rCls := filterMask rMask (ramseyClauses n mask)
  let sCls := filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)
  match loadTree depth (rCls ++ sCls) with
  | none => false
  | some t =>
    runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
private theorem refute_of_checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat)
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true)
    (hSpec : symSpec.all (fun sp => decide (sp.1 < autsL.length) && decide (sp.2.1 < autsG.length)) = true)
    (hCheck : checkColumn n mask col depth tokBits tokMask perChunkM1 steps chainFuel autsL autsG symSpec rMask sMask chunks = true)
    (rows' : Fin n → Fin 16 → Bool)
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
       IsAuto n mask al → IsAuto 16 g16Mask ag →
       lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
       lexValNat (extendRows n rows') (colOrderNat n))
    (hCol : ∀ i : Fin n, rows' i 0 = col.testBit (n - 1 - i.val)) :
    HasClique n mask rows' := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < n * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin n) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < n * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ symSpec, sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex hAutsL hAutsG symSpec (n * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hAllValid : ∀ cl ∈ filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col), validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · have hm := mem_filterMask h1
      exact validCl_agree (hRam cl hm).1 (hRam cl hm).2 hAgree
    · rcases List.mem_append.mp (mem_filterMask h2) with hs | hu
      · exact hSym cl hs
      · apply columnClauses_sound (a := aExt) (col := col) _ cl hu
        intro i
        have hi := i.isLt
        have hh := hAgree (i.val * 16) (by omega)
        rw [hh]
        simpa using (ha0 i 0).trans (hCol i)
  unfold checkColumn at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ chainFuel (loadTree_all hAllValid hload) hCheck

end OMA.R45

namespace RamseyColumnCert

open OMA.R45

private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private def c0 : List Nat := [
0x23456815087808660855084408330822]

set_option maxRecDepth 2000000 in
private theorem checked0 : checkColumn 8 59186376 0 3 4 15 63 7 7 leftAuts rightAuts specs 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000400000001 c0 = true := by decide +kernel

private theorem glue0 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (0 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 0 3 4 15 63 7 7 leftAuts rightAuts specs 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000400000001 c0 autL_ok autG_ok specs_ok checked0 r hm hw

private def c128 : List Nat := [
0xde9d97de3707be93f6038c41cde25739c1e4fcfde4e95258e0f212901fa54201d29ce02f0c5070a5,
0x38de9d8706f975f01ff35a00ed5b05fbef9c5f05f9df1c21074fc]

set_option maxRecDepth 2000000 in
private theorem checked128 : checkColumn 8 59186376 128 5 5 31 63 15 11 leftAuts rightAuts specs 0x8000000000000008000000000000008000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a000000000000000000000000000000000000000000000000000000000000000003620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000322000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b400000000000000000000000000000000000000000000000000000000000 c128 = true := by decide +kernel

private theorem glue128 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (128 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 128 5 5 31 63 15 11 leftAuts rightAuts specs 0x8000000000000008000000000000008000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a000000000000000000000000000000000000000000000000000000000000000003620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000322000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b400000000000000000000000000000000000000000000000000000000000 c128 autL_ok autG_ok specs_ok checked128 r hm hw

private def c136 : List Nat := [
0x93ecee949400efeb9e9e00efeb93930022ec1b23220021ed1d2222001fee202121001fee1e202000ee1e1f1f001ded1c1e1e00ed1c1d1d001bec1c1c00ec1b1b,
0xeea5a500a0ed1da4a000a0ec1fa3a000971b1f989700a0ebefa2a000951b1f979700a01beea1a00095ebef9695009eed1da0a00094ecee9595009eec1f9f9e00,
0x65455565758595a070503030097edeceeeb1f1d1bef9969c77d68c67e08c47f8070c281826f1a0e83848586870a010f09047d001feeebec0c0bb1b2b200a01b,
0xebecedeeb6bcb5be17c0c1c000eb1d1f1becedee03c5eac4e9c2e81ae71a0097ecedee1f1d1befeb990dbbba7d0c1567c16f3e5066c0713d51be72735253bc74,
0xb602bfdebeddbcdb19da0200efecebedeeb6cdcc25262728292d2c42413f6e6d6b6a02c0180200efebecedee2d2c42413f6e6d6b6a02a9aca8adaeaf14b0b600,
0xc8d8c9cacb37d7e67c92361035162e342f33303231d900eeedec1b1f1debbfdebeddbcdb19dabf009902a5a6a5009902979a9a000297999900eeedec1b1f1deb,
0xc300021b99eb1dec1fedefee192b2a3a39384f4e4d4cbf1288898a8c8d8e8f906f717375767778797a917bdadbdddfe0e1e2e3e4e5cecfd0d1d2d3d4d5d618d9,
0xeca9a9006c8b8b009aebedec5c9b6a5b6c6b6c00eea59902edebecbfc38bc08aa78940883fb21a9db4b19cb38b00a502eceb99bfd9a7bb40ba3f1aabc3aac20e,
0xedaeafaf00adedaeae00dcebdadc008becbdb7b700aceca9adad00dcecbddbdc00bdebbcbd00a9eba8a9008bebb58b008bebacac008beddcdc008becbdbd008b,
0xa700eb22242200afec6c5d5d003feceb4141003ceb3beb00afeb5baf00afeb3f3f00afec3c3c00afae6c99a914af00b8eeb9b800afeeb0af00b7eddcb8b800ad,
0x1d99474500601f22616000451fa74645005defb860600041efb84545005deea75f5d0041ee224441002202dcb8bd11b8005ded995e5d0041ed02434100eba5a7,
0xeb6cecedee491349001beb65eb006ceb4b6c0049021b641b006c02494a6c006c02494900621beb631b00451b6c486c00601d0262620045]

set_option maxRecDepth 2000000 in
private theorem checked136 : checkColumn 8 59186376 136 8 8 255 63 84 83 leftAuts rightAuts specs 0x5000000000000400000000000000500000000000000c00000000000000003000000000000400000000000000100000000000000000000000000000000000000000000000000000000000000000000a0000000000000200000000000000000100000000028000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000 0x7c00000000000000c880000000003648ad88000000000000000000000000a000000000000000000000000000000000003248a488000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000032200000000000000000000000da800000000000000da8000000000000000000000000a0000000000000000000000000000000000000000ca80000000000000000000000000000000000000000000000001a800000000000000d8800000000000000000000000000000000000000000000000002800000000000000028000000000000000000000000003248a48800000000000000028000000000000000000000000000000000000000000000d91488000000000000000000000000003248ac8800000000000000000000000000000000000000000000648ad880000000003648ada800000000000000000000003620000000000000000000000002800000000000000028000000000000000000c92292a0000000000000000000648ad8800000000000000c88000000000000000000d92296a0000000000000000000000002800000000000000000000000000000000000000000a00000000000000000000000000000000000000001880000000003248a4880000000a000000000000000000000000000000000000000002800000000000000000000003620001925b400000000000000000000000000000000000000000000000000000000000 c136 = true := by decide +kernel

private theorem glue136 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (136 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 136 8 8 255 63 84 83 leftAuts rightAuts specs 0x5000000000000400000000000000500000000000000c00000000000000003000000000000400000000000000100000000000000000000000000000000000000000000000000000000000000000000a0000000000000200000000000000000100000000028000000000000a800000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000 0x7c00000000000000c880000000003648ad88000000000000000000000000a000000000000000000000000000000000003248a488000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000032200000000000000000000000da800000000000000da8000000000000000000000000a0000000000000000000000000000000000000000ca80000000000000000000000000000000000000000000000001a800000000000000d8800000000000000000000000000000000000000000000000002800000000000000028000000000000000000000000003248a48800000000000000028000000000000000000000000000000000000000000000d91488000000000000000000000000003248ac8800000000000000000000000000000000000000000000648ad880000000003648ada800000000000000000000003620000000000000000000000002800000000000000028000000000000000000c92292a0000000000000000000648ad8800000000000000c88000000000000000000d92296a0000000000000000000000002800000000000000000000000000000000000000000a00000000000000000000000000000000000000001880000000003248a4880000000a000000000000000000000000000000000000000002800000000000000000000003620001925b400000000000000000000000000000000000000000000000000000000000 c136 autL_ok autG_ok specs_ok checked136 r hm hw

private def c144 : List Nat := [
0x470011d2091a3d1c0050c8946a30023243224723800ab90a8544a100232432246a3000ab902a9560091c8142a10048e408c46002472155aac01222914ca60028c84a45200484a251,
0x1eb31e4f184000a32290c80a6ab7abd1d6ed7731d8c2615a7962fd4eac1f8af1d098012290c80d282342044c7f470011c5155a4d26004714d4692470011c5351a451c00471455690,
0x90486449337a60f46e4b9ed2c7c4a9f0005191486472040204568241bf508fc44200005351aad0a862221d1088002ae445129c86408e63bd5d6c67a3b5dc2640428ff09194219af3,
0xd80243203e489125129a8d56465eaf198ce6790860181e8e8420d050309038058e0012090aae44ec7a061d6f6193dc300090c8244515194cda8b86168d88a8596d125c8411d1200,
0x2b1501c02009197acc5e3399e691206c710e3cc34f10b150f42a240048e45213e480bc5d071a5046840904fe690014d472228c8640892295cac54120e0f27f3c200541b8085a0021,
0x8ba0cd0e38c20489193faf2351b5f4717f1d6047982c261b10d2941f0763ec5821b935033826604711b088e60f390cc880091c84f92007178825d3480246a39122641212894c8a57,
0x6c369b2bb0024d47223e14d565190c808cbd5e3319ccf4a15cac5418108ee183b0f4742a0c940464f1e801465328a4cf921912ae41234411576ba5c95cac542c9adcd1542160d4e5,
0x71c5476bb0024d57235194ca32190488f8455dae972572b1508846122f598e34a2f19ce567b41ce3d3cba9a27874b4854e8699f938236a1f536607cc3daa992fbe220d62ec45ae35,
0x90325907e3e9389a9e4e9e4f0435da9d4ca42f1742608160140c2e18840241f0f80126371404c260090484a6a355c89f7127d44c8714218012723902501c930028ca32090aedc916,
0x830fe0b07001464523499f243208b455f8fe7fb91c6f1793cc86bb53a9948794f1e13a2a1a138fcc9269f5901f11980be5d0981c1009088b0347501810e8294f00242933e2ae4523,
0x783bdbcdf53a9948e48b3c5f8e38abc9fcf37fa786077711d9c22a702813e9d1a32564c859ad16b071b8204e4a5c1256e235b274007c498dc5e171b8024521902ede0ef2641c284b,
0x57af0b26b8aaa198b02c1aa2ebe589a230bf16904d319601ddc5042ec6d827670c0cbf1c6138204618eb0c411e62370c51f62b6c44630799066a300146449390a8e40ab9190d76dd,
0x912b95c0065aed760051c854aad5680197206532c00a5902914a0051c8158a30028e42cb65801472152a94007c9114ca32155c8e40a34990d76a7783754cef52379be9d1c8f152cd,
0xe8949e50280014a933e2b8aa4091c805c1e080780040901248000204849440002ed5c7c49a948040002ee40655d80177212a99976002ac80a855002ee44675d80177212a95400ad,
0xe2ba412307ab800503e24d5ca5162b80050202b8aa7c0e07000500f014a00020154f8bb5748a4121]

set_option maxRecDepth 2000000 in
private theorem checked144 : checkColumn 8 59186376 144 9 9 511 63 64 76 leftAuts rightAuts specs 0x2d000000000000005000000000000000000000000000800000000000000c000000000008000000000000000000000000000000008000000000000004100000000000001000000000000000000000000004100000000000004000000000a80000000000002800000000000000045000000000e80000000000000004100000002088000000000000000410001000002800001000000020000000400000680000100000008000000000000000010000000000000000000000000000000000000000000000000000000400000000000001000000000000000c08000000000001000000000000000000000000000000000000000000000000100000000000000003500400000000000000008000000000008000000000000000000001000000000000000a4000000018000000000040001000000000000000003 0x3c000000000064954a80000000000000018800000000000000000000000620000000000000006a0000001880000000000000000000000062000000000000000620000000000000000a0000001a800000000000000028000000000000000000000000a0000000000000006a0000001880000000000000002800000000000000000000000000000000000000006a0000315a800000000000031488000000000000000000000000a000000000000000001b64915a800000000000000028000000000000000000000000a0000000000000000a0064914a800000000000000188000000000000000000000c5620000000000000000000000018800000000000000188000000000000000000000000000000002800000000000000028000000000000001a80000000000000000000000000000000188000000000000001a8000000000000001a8000000000000000000000000a03649148800000000000000000000000000000000000000000000000000000000000000000000000000620001b15a800000000000000028000000000000000000000006200000000000000000000000028000000000000000280000000a0000000000000152a0000000000000000a0000001a800000000000000188000000000000000000000c56a00000000000000062000000028000000000000001a8000000000000000000000000000000003400000000000000028000000000000000280000000a0000000000000000a c144 = true := by decide +kernel

private theorem glue144 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (144 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 144 9 9 511 63 64 76 leftAuts rightAuts specs 0x2d000000000000005000000000000000000000000000800000000000000c000000000008000000000000000000000000000000008000000000000004100000000000001000000000000000000000000004100000000000004000000000a80000000000002800000000000000045000000000e80000000000000004100000002088000000000000000410001000002800001000000020000000400000680000100000008000000000000000010000000000000000000000000000000000000000000000000000000400000000000001000000000000000c08000000000001000000000000000000000000000000000000000000000000100000000000000003500400000000000000008000000000008000000000000000000001000000000000000a4000000018000000000040001000000000000000003 0x3c000000000064954a80000000000000018800000000000000000000000620000000000000006a0000001880000000000000000000000062000000000000000620000000000000000a0000001a800000000000000028000000000000000000000000a0000000000000006a0000001880000000000000002800000000000000000000000000000000000000006a0000315a800000000000031488000000000000000000000000a000000000000000001b64915a800000000000000028000000000000000000000000a0000000000000000a0064914a800000000000000188000000000000000000000c5620000000000000000000000018800000000000000188000000000000000000000000000000002800000000000000028000000000000001a80000000000000000000000000000000188000000000000001a8000000000000001a8000000000000000000000000a03649148800000000000000000000000000000000000000000000000000000000000000000000000000620001b15a800000000000000028000000000000000000000006200000000000000000000000028000000000000000280000000a0000000000000152a0000000000000000a0000001a800000000000000188000000000000000000000c56a00000000000000062000000028000000000000001a8000000000000000000000000000000003400000000000000028000000000000000280000000a0000000000000000a c144 autL_ok autG_ok specs_ok checked144 r hm hw

private def c160 : List Nat := [
0x8b001474fa80e83e994d22800892628d14890021ea48644a240087a92191086005490c8743801464c422190c004253ea28542001474f5128c0151a7a110800a8d4146a300540984c,
0xf92d87292530a502c93c8e4d2525802a151a7a1d4753a90f635194523e30683ba38d4788bc598679610b0f47d3d9f0fa00a854a9ea32654d0f5111c58dcea8aba6286d891b0866b,
0x453ba6aa776cd150ec992a5d6aa7490ddc00a928ea350a7932a6874d266532861b08d2f0999a1df3293bb64cec92bae46e921ccc015343d49474fa8d407b1a8c9f4d333239a26449,
0x81c6c7b1c8c801474fa821ea752a8d3994c9a6cae952aa5906994e001310f521b8b42c1600542a289a7a3d1c482380d161900a2400a3a8d4aa14f2654d0e9a61cdd4899614d94d33,
0x3fbd9eaf4403cd02f14110506830053ea04ca9a1ea2f26dbc5ba446f37800a3a8a1ea752a853e330a84c1d58ab67c199d0566c0d984165b261400a7d42a75251d4558ab8f4760919,
0x2423e306823a3a2e6a544594ea453460004c43d4ea550a8d3d473b9d381bede222fd7cbd5e2ed7470378d85857992d672569a2d2701f47cd51d3641002a35051d3d0f52a9a45207e,
0x14802a14f2654dfd447ed0c666000542a34f51d4aa6e09d972745d6fb7a31042f40cbe3d30184c20043932a75251d469f509dce9c0df6f2fd7c70379117abc5dae904aaa250c44a9,
0x5820362f0101da60f0d09c62d20f02856120b8d42e00a853ea6a35aba968e9123a8004ca9d494751a853cc304818f506608c8cc52574f9b96a564f1b5689d36270d69b35264d03a,
0x210f8281400186a350a7d4ea4a39d4f2572aa7246113d4841e7d069fc1681031ea40015130d4e9ea3a85489887a1506572aa742896ee7907de248810948f016ac4dfad4893fe0016,
0xa8d3d4752a9c4c78c2621b8da2568b41c6e43610caec8359598e6a3407d8c0e6287526e54939870e7743940150a7a1ea50c85b45a0d589b52242a89800c24c43d4ea490a74289617,
0x53bf1b8db0712c450a7e0009950a8d3d4752a98809cf926be870fb7e3f00151a7d4aa6a32654226251e018b6d413169ace5a235cb3432c0d1b0566cb683e0e0e88022e5001310f50,
0x6129188a50021ea750a7d49475130c4dca9a61a9266996129880aaa250d52a853bf0c090850e9f80051d46a55343d3c995030c3216f77c396669a4cc4d86c22051286a4532a952a8,
0x6a29c78a6521b80150a8d3d4687a954d4a48239a0d4fca744d94c914c90d723360b0da6e37000995330a8d0f52a8d3ea0fc65325074e898a542a01115d91242b31e463a630b14ac5,
0x18139312026c7c7c9733acd2c6659254ca244a19134a499a48c699532a0c4a71c190006e0a050004c43d46a75251d429f137e32a9cc914a94908f6d11d1cd9370d9b0aa6baa5aca8,
0xa8d429e87a9d48ae56994d2492347c0a6a8e80cda01377fce1fb39204c8015130d429e14a9d4946b1582be09038cb895ce156b7d56de1eb88004c43d48dd53a828e9f51553f952fd,
0x600f8a476a1144eb41281d09e73269c87071298010f53a91b94751a853d90572b31e64c69248c5c403b5096ac2751d682b46214d26c162a498074291cca272281c49e382690000a3,
0x5cc9246b899101aab76a2d968531d876624646c466045464425f0f9743a5b0d9642c84530021ea66ea928ea350a7901aad45cc9246b85bad96943a2d1a8f48a4cc8ae5629a4d8292,
0xa8130a614110880104a7c0e06006ad3da8d4000d9c4e2000da3319000daa1048200087506ab5400644393028531b0d8006443d4c98532190c005332190015251d46a14f37132a687,
0xc00430009153e4322001569e542a0004350914880021a8154aa0081d4c28e2265408622190841e210023e9e8e47800914f2391c00228c98512890008aa08f4780045502412000e2,
0x370f9c40014389c4002a185c5191110c4352a9a1e44130c0fc200f1cb8800366a14cc88710c0ea46e2654c8642048b46e05020345031038a0015010850c25323a3d134f270309a1c,
0x38002b52a9a1e443f1f8001b53261ba9e3106800c821168542a00320841a0d003890e4c3214c6e640038aa487323505a2d0050a9f41a7801c43604b8800e2a850a84007154aa687,
0x1f8348607]

set_option maxRecDepth 2000000 in
private theorem checked160 : checkColumn 8 59186376 160 9 9 511 63 83 51 leftAuts rightAuts specs 0xd00000000000000f00000000000000d000000000000000000000000000000000000000000000000000000000000000008420000000000000000000d0000000000000cb00000000000009000000000000d100000000000048000000000001c1000000000000400000000000000000000000000000000000000000490000000000004900000000000000010000000000000300000000000001000000020000000000000000000000604060000000000008200000000000000000000000000000020000000000000000000000000000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000000000000000002004000000000001980000000000041000000000000018000000000000000000000000000000000010000000000000000000000000081 0xdc000018a20000322a80000000000000002800000000000000000000000000000000000000c8aa0000362a80000000000003228800000000000000000000000000000000000000000a0000322a80000000a0000000280000000000000000000000000000000000000018aa0000322a8000000000000322a800000000000000000000000000000000000000d8aa0000062a8000000000000322880000000000000000000000000000000000000018aa0000362a80000000000003228800000000000000000000000000000000000000d8aa0000322a80000000a00000002800000000000000000000000000000000000000c8aa0000322a80000000000000002800000000000000000000000000000000000000c8a20000062a80000000000000002800000000000000000000000000000000000000c8aa0000322a80000000000000000000000000000000000000000000000000280000000a0000322a8000000000000322a800000000000000000000000000000000000000000a000000028000000000000000280000000000000000000000000000192c480000c8a20000362880000000000003228800000000000000000000000000000000000000000a0000322a80000000000003228800000000000000000000000000000000000000c8a20000062a80000000a0000322a8000000000000000000000000000000000400000000000000aa8000000000000000280000000000000000000000000 c160 = true := by decide +kernel

private theorem glue160 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (160 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 160 9 9 511 63 83 51 leftAuts rightAuts specs 0xd00000000000000f00000000000000d000000000000000000000000000000000000000000000000000000000000000008420000000000000000000d0000000000000cb00000000000009000000000000d100000000000048000000000001c1000000000000400000000000000000000000000000000000000000490000000000004900000000000000010000000000000300000000000001000000020000000000000000000000604060000000000008200000000000000000000000000000020000000000000000000000000000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000000000000000002004000000000001980000000000041000000000000018000000000000000000000000000000000010000000000000000000000000081 0xdc000018a20000322a80000000000000002800000000000000000000000000000000000000c8aa0000362a80000000000003228800000000000000000000000000000000000000000a0000322a80000000a0000000280000000000000000000000000000000000000018aa0000322a8000000000000322a800000000000000000000000000000000000000d8aa0000062a8000000000000322880000000000000000000000000000000000000018aa0000362a80000000000003228800000000000000000000000000000000000000d8aa0000322a80000000a00000002800000000000000000000000000000000000000c8aa0000322a80000000000000002800000000000000000000000000000000000000c8a20000062a80000000000000002800000000000000000000000000000000000000c8aa0000322a80000000000000000000000000000000000000000000000000280000000a0000322a8000000000000322a800000000000000000000000000000000000000000a000000028000000000000000280000000000000000000000000000192c480000c8a20000362880000000000003228800000000000000000000000000000000000000000a0000322a80000000000003228800000000000000000000000000000000000000c8a20000062a80000000a0000322a8000000000000000000000000000000000400000000000000aa8000000000000000280000000000000000000000000 c160 autL_ok autG_ok specs_ok checked160 r hm hw

private def c192 : List Nat := [
0x6dd8a0018aa318362d8b00188a35856298a00187a39886258800187a3986621880028e6198761c006168d6118661800a35846158500183a3182611840028c6098360c006068aa2d8260800a2e8a60581,
0x6100061587a3531438ae6100060d87a393a460c56180061587a368e6f92f6fdc0624006168ea35880e51d400a6620006168ea3523418ab6200061587a3a8aa368ba30896d52c425ba771d96d9b976dda,
0x785e089ddf8a4f38aa5e00187a368ca2a8b78e596125b9690c789df781840028aa2e596125a97d840028ea328d9725d9795b97e5f00183a3a8ca2e8a61587a356d43282a067f9fa7d619841312c424a9,
0x1244a4ed0e2e83209c2f3ca1d8721a6550464c41649036443138d100387d390ef2f03200185a368ea328b60d87a29844bd6d4b1097702f9f1d976d0e7684e9ed179e4c69e1389dd2c0028ba2a8ca3626,
0xa01e09fde29f9e497000a358561e8ea328ba05679fe7e9700060d87a3a8aa328ba3537425de9de7c764ba9e9da9e5db9e1dd1f400a358561e8ea328b9ed669e6782e80060d87a328ea368aa2d5c65a19,
0x95a1a95653949435c4695c1485bcd10641a3ecf50f8c20c121434b3131644f4503080061583a2a8ba368c520ce00ccc344d92180e26d57564f51c8d10018361e8ea2a8ca2e8d1f68277c324e5e59f65c,
0x4cc90028da328aa2c9068cd6695ca690e3725c7721a5001836168ba328da39438fa409064254a4390c00a2e8aa3185a3a8d60d873ce6f5819a6659865e6e9ae6c8657257262986608260a8320d3ca1b,
0x893a3f04c0fd6358c00a2a8da328b60d856e23d90df98fe3e7e1f77d9b76a5725c5705bda80781f699b527cf569db651954694c9320d603854390ef520bc32400a2a8b00c04024ca3540e04005380c9,
0x189343a87e18800a2ce9044163a0ee2e0e80028ba2a8da30f23cd9a6659865c7f05018540f509430389500018561e8ea30980896a3f03f54000a2e8a60e8c61e8ea35f98f63f8f9f87ddf655d502e46a,
0x699a7390ef3280335854520a12f0f529400a368ca2d836168a72e3d90d728fe3e5c5705bcf25302e0bcb73d5463a01405d5473e4873a4773245910623b8123bce12941b520ce26c03364170018361c65,
0x28ba2a8da326d0566c38cc809c033d4d33649b05400a2a8b60d85a368c6a5a8699a7518710548538d4809ca13d4a10028aa328da2da96a1a669d542940e38cc81c4710028ba29836168da31466a5a8,
0x99e681c5cd7d58d731f4639f37ca5f968150e0be4613411dcc00187a3a8ca29123e23a07001348150028d6168e40d202b4ad0028ea2a8d60d85a328b6a5a8699a79c4a19ac9f1a6705201553a6e9b1a9,
0x3c8df280cf53c03048ca53c00a368ca2cf237d566b0126aca537c000280b3780b00185a368ca2a8ba398361cf29a99464d926466972d5c98a619820982a0c835466418f9662f8c2328d2368de388e543,
0x24ce360902a8002a883394aa0018560e8aa2e8ca3a8d51a7753c949e0f29e67c9ea7b9ec0060d8561e8ea368ca2e8a779aa5196677574651db5cdda5c5d95c0f264d6f649916954f53c00a328da2a8b,
0x76d7376971765703c96f27cf3349a9280f055811918006168e1705648d1d0e6460028ca2e8a9f6469167e91282a0800a3a8d61e8c9fe8058281a0a820018560e8ca35463cd43250f216d52209542a8dd,
0xa3530434af50800a328ba2a8da398760d8579a824bde879d67795e4789e077c564a847121304345c2ed244f0c319d424bc0060d8561e8ea2a8da328b1a5481a1dea095c5e25e5dd765d4db9196677574,
0x5b5ec7b00061587a3a8aa368ba311f3e95f6e9b56e5b66dca00028ca3985261240f11f3e894260006168ea305b2611f3fc3c26000a3a8ca2a8b77de03f5bd6edbc19c0060d87a3937454bf7a00061587,
0x6f9e119e268aa2989e5f96a59230af0f5153e8892bc006168ea3523418af2bc0061e8ea31193fc8c23000a3a8da2e8c3f62b89e297b000a328ba29e68c63079e2f7b1e70028e6158760e8da31e97a9eb,
0x5cddb4b971768505c1d94b56f174d649dca7c5ed1e4e3725f071dee721ef728006168ea35074911f408ac2b000a358561e8e711c55a1c671800a39877b22c8b54e8b94e00185a368ba2987a3a8c79d68,
0x174504b5ca00185a3587a2e8ea328a999c1719c370a6598d61986600f03f47d026ea5295a5594db945db723db63f1b56e80060d8561e8ea368aa2e8c585242b05b178545d1f60ec7a50dde7e5dd7e1f7,
0x7025940a5a0f5bf1d9bd6edbc408006168ea351f408a94080061e8ea31183f88e1d8006168ea352441cae2b800a3a8a60e8da328b615872b03b7d924586827285b17854551431d9f9359f81d5f749d2e,
0x74dd5751e10028c785e479000a398561d83a368c789e37916c795e40028ba2a8c60d876168da3a282b92289de0899e25b1e479476001876168ea368ca2a8b999c1719c370a6598d61986606e9224165f,
0xa328b0080189a0389e048a6058aa2b81a073d22c8201d08ccb3c4d0048e63307334000535532914d00185a3987a35e4a2e8a59d0c781df43000a325b97e5b0018561e8ea368aa328b11c4c4a90844dd6,
0x75dd4756740028ca2e8d75a7375674752759d40060e8ea2a8d61587a328b79d681384a42d37454b09de7a4ba799e19e0028ca2e8a675d27459e741a274000a3a8d61e8c67da068561689a20028aa3a8d,
0xa328ba358361587a39e79926398660702826fc67580989d1083c447856184e90d85e169cc3c4910116cb250d69302170028ea30fa280889cc0060e8a61587a3a8da2e8c0ae7674d0d11d34762729d565,
0xa328ba29d986e1a76a1977a1b0028e6158760e8da31db771dd5adde778006168ea328aa2d1f2825594a5347c006168aa3a8ba368c47cfa282529625395e5585400a39836143c2fd2450c5c858007928a,
0x60e8ea368ca0a59969395721785c00a328e614ee48c39474f824c9300185a3a8c16099474fe0e4ee0028b0b4e6048ee394b62d800a2a8ba3187a3a8d86e565726498cfa47db5981b6985b7455b845400,
0x969397121770e66705d0409c29966398660490ae2b05b17854415747da1b50dca7e5f87dd2e5cc501dd714292d5c16f35c04368613b847421342a0be594a80018361587a393a5a4c03b800a2a8b96d87,
0x3cd5277c0b7811285001020d23749544800a2a8b96d8361587a368ea32829665a4d0a879d398be308ca338d23598a619816650e1b2f8f273112278f30f0f907cbe0025ba328ba2a8d60d8561e8ea0a59,
0x96a824d1d82f91257ca9421d32996575dd4754a90018596d83a368c7928b61e8ea28be1685b2a1e7a0a59969398be308ca338d23598a619820982a0c83a108461284d949ea1b64e793ca78648949dd91,
0x28d61587a39625a4b292800a2e8aa3187a3a8d92a849268658687a1c00a328aa2e5b60d8561e8ea365996a824e9392a2629866016d48478c758969460ab0f15f4480096d83a298561e8ea368ba3259,
0x50e6050a611304b47142001857928ca368aa2e8e60d8779dc670dc2705159926359de077d6c57e15981429844c4653b30cc30028ea35872e95f9f27c0028b62e8a0318c32c0162c0062d8c529512754a,
0x994c10028ca2a8da2e8e60d87719c3991c298dc14555f9859e4dd194ecc13040060d85a3a8da2a8ca2d4648a0680e058104c001e4a368ca398760d85a2a8b59cc30f16c2fc3b951e799263781df94e52,
0x74c2c7550a7505045138310c400187a3585a3a8ca2a8b79dc670dc270515992632a1421304a982612bd193f43c0fcfa412582c2574865594a532bc00a284c980c130400a368ca3a8b3047d5726199a63,
0x8be308ca348d6368de388e4a98e801a099a781df3cd996627b65d6b2a95416c5a02c5a001e46168aa328da2e8e60d87991e7719c32a263709c1454af3055f5b1672fde07a1df986608593011d2a421d6,
0x61e8ea368ca2a8b310f2572624e6619820982a0c83a0f8be308ca348d6368de388e56c701bf6418f581bd6f0712b5bb6343a6381505400a39e4a368ca2e8a60d87614c4572621f6619820982a0c83a0f,
0x3cd50669636659865d54024d6338905500061d83a39e4a368ca2e8a3115c98939986608f60982a0c83a0f8be308ca348d6437e63f8f9f87ddf65c9715c16f3c815669e077cf366598325973240061583,
0xd13242c434c800a368c444260a03543cf421c1a3d8280018560d87a3a8da328ba2a3d6e1723115c826625b1398be6182a30982328323483a3583e437e63f8f9717e1707dd6f7d9b7325b66d41753160,
0x8ce324c96c4e4a88be304c800791836168ba2a8ea3187a34c499a658ce32a0967431e08bddf8c26340a6141e602b12486cbf859434c05311c4f239e14a9086d1d674db3755d46c5136c0516bcf90a0b1,
0x784515ac28158b136cdc01c8e0028aa2e8ca3a8da0e4ba1287a1686a25e7a2289000581545f4a0550018361e8da3185a396544c5851cc72f5235a55d0f03f228fc4989a2f400a368c6158361e8aa2cc4,
0xc00a280200800a280100400a39e460d876168da328ba29e077d7a5b1792fd775d975144472388e0018561e8d4c10d2c8510028ea328ba358361d85a290874d2a759d5751b46cdb16c1af3e51313c8e,
0xa328e3e0f80028ca34f53d400a328d3d0f40028ca34f33cc00a328d3c8f20028ca34f13c400a2c1204800a2c1004000a2c0f03c00a2c0e03800a2c0d03400a2c0c03000a280701c00a280601800a2803,
0x61d0d43400a3587425090028d61d0842000a368e41d070028da390641800a368e415050028da390340c00a368e401000028ca38ff3fc00a328e3f8fe0028ca38fc3f000a328e3ecfb0028ca38f93e400,
0x48d230028e6152248800a3985481200028e6151e47800a39854751d0028e61d1b46c00a39874691a0028e61d1846000a398745d170028e61d1645800a3987451140028e61d1344c00a35874390e0028d,
0x4e80061d834e5390018760d384e00061d834d9360018760d354d40061d854c53100187615304c00061d854b92e001876152d4b40061d854ad2b001876152a4a800a3985495250028e6152449000a3985,
0xa328da395a5680061583525490018560d48520006158351d470018560d465180061583515450018560d44510006158350d430018560d415040061d834f53d0018760d3c4f00061d834ed3b0018760d3a,
0x615685a000a39876156759c00a39876156659800a39876156559400a368e61d6258800a368e61d6158400a368e61d6058000a368e61d5f57c00a368e61d5e57800a328da395c57000a328da395b56c00,
0x5d800a29755d400a39745d000a35735cc00a31715c400a2d705c000a296f5bc006158760d6e5b8006158760d6d5b4006158760d6c5b0006158760d6b5ac00a39876156a5a800a3987615695a400a3987,
0x65c00a399665800a359565400a319364c00a2d9264800a299164400a398060000a357f5fc00a357e5f800a317d5f400a2d7c5f000a297b5ec00a397a5e800a35795e400a35785e000a31775dc00a2d76,
0x6d400a39b46d000a35b36cc00a35b26c800a31b16c400a2db06c000a29af6bc00a35ae6b800a31ad6b400a2dab6ac00a29aa6a800a399c67000a359b66c00a359a66800a319966400a2d9866000a2997,
0x75800a31d575400a2dd475000a29d374c00a31c370c00a2dc270800a29c170400a39c070000a35bf6fc00a35be6f800a31bd6f400a2dbc6f000a29bb6ec00a35b86e000a31b76dc00a2db66d800a29b5,
0x28c816050028b812040028a80e03001837fdff001857f9fe001877f5fd0028e7f1fc0028e7edfb0028d7e9fa0028d7e5f90028c7e1f80028b7ddf70028a7d9f60028b791e078000a29df77c00a35d6,
0x28b86a1a0028a866190018384e130018584a1200187846110028e842100028e83e0f0028d83a0e0028d8360d0028c8320c0028c82e0b0028b82a0a0028a826090028e822080028d81e070028d81a06,
0x28e8b22c0028d8ae2b0028d8aa2a0028c8a6290028c8a2280028b89e270028a89a2600183892240018588e230018788a2200187886210028e882200028e87e1f0028d87a1e0028d8761d0028c8721c,
0x28e946510028d942500028d93e4f0028c93a4e0028b9364d0028a9324c001838e639001858e185001878de370028e8da360028e8d6350028d8d2340028d8ce330028c8ca320028b8c2300028a8be2f,
0xa2e689a000a2a6799c00a3a6699800a366599400a326398c00a2e6198400a2a6098000a2e5b96a5a0028a966590028e962580028d95e570028d95a560028c956550028c952540028b94e530028a94a52,
0x8aa2b8b14a004d032c33048e60cc007906779000a367a9e800a3279a3000a2e789e000a2a77a2800a3a76a3800a2a729c800a366f9bc00a326e9b800a2e6c9b000a2a6b9ac00a366a9a800a32699a400,
0x1e75a9364525e5a80079c4e1290986e7c45e8a3193845c0079d3680e048160681c3382114001360e523418b24d800475009324fa39d393a4d44e7513a7245136319360014748cc5314007422689e29,
0xf66b4750056a6c6d24c93e8e74c2a0a42593a4d6ce756c6726c1356bca31cc7b388e70319c0018b394e20487c330e601c731d0db2054b1cc00184b218106100424a4420020397a048160681c3382033,
0x6707d81a058120356c891293b1b0495b4370e4400f4c7475001555a5b859a39d329846525209d46b10672500fc23437001805fd9c79e895f57c5ed174396a4c43366d5b6666f6618a65e6e1092331439,
0x8c20b8ca0c8ce0d551540011d578f86d1af6cdb06c5b40004a79c591614731d234965e0e8bd494000e4c744cc7001e76707d1290e5b6068160480cb2161230e43744c370011d4ac3948d062c8b2001e7,
0x2fe7c2fc0079e0970259a093996a2f829bf8c20b8ca0c8ce0d8385a83d606f4a96f1b211dbb4e9180e4f86c6516bdb09424e9364c4496b598c0944009665aa09e761139a25390025996a8279e098be0a,
0x5e99a7817977d77664f35d9985d59762cbf50ca657cf20f01f3d5d611e3a8ed301463c15d1e6680059de077d2a421d6249d3754f9751d600167781df2ac474a908298a600167781df4c10d2acab0028a,
0x86cf28260a82e0c83543945466ba348d60e83e368dd858e59a5e1775d9756b65e3cdaa07dab3d58b8f057594b20e44e48d381706c520b200057249230e43d3e4570023a8ec018f0db474568f00051967,
0xe9234585c135484e06c57c00475b415a3a36c01258008260a82e0c8354379e518be308ca338d23583a0f8da3761639669be979bd86cf22c9bc6ec960e51d3e0922480048cfe25896001e78be308ca33,
0x8360e8d54683e108da118de12616138e59a9795fa2a469f00186e3a850f26d09f8e8008260a82e518320d519e78be308ca338d23583a0f8da3761639669785dd765d5be979bd50c9257d886f1bb25839,
0x7e4e38840f8894d88c02892256700079e09836898320a4319c626268a2276f5bc6ed1743931944f80e4fe9288a928006d0f8220f8001e79463a4307da259c4b2510025179e098be0a8c20b8ca0c8ce34,
0x7413250c4a82e0a4ed0e3acf2000eb038e43b4bc3ac003ace32d0eb0019c4ca266fa2889dbd24dbc6ee2800251865e78260da260c8290c45d9c4382f09e4a3c95a742547da1a94df787252879f887e20,
0x469101110300251670f256a5895e5594e526599564d92645e78254382e0a43049128894ed0e3add0978f33e0270e43a3f9032283146910110eb00251865e7826547da1a94df7872528761e7e0f287df9,
0x9a4eb99e689625795653949e78265c82a0b831468386927e0f3cda909d5738c0e328e41d2580019c945e74325c224f397000670f256a5179e35742348ca308bd0c12489978f33e0270e43a3f90322831,
0x780f83f83908000945e78cd328c84a8c10e8bc93000eb670f256a5179d03962334ca328984a226308bd6d4ee2824c691aa2751e29264588acf45062c2d89e3c45800103670f256a6a945966559364991,
0x6ddb66d5e7670933d4b73cc223f0413ee569565394a091288b43a0a82d4650c692893d3f0009442086e56956539499c79e0977de059c4a43a0a82d4650cb72dc006725179cf25685824cf507c203cddf,
0x671e78262f82a3082e328314650e338d20e2e63583cc212a5e41839475009324f2d64e4d64d95800082516e21b6ddb66d59c79e0924cb73f10c5b22f82a3082e328323483a3583cc23f0000821b945b8,
0x79c000dd9c95a5179d0c1293b5b4203f0300bd060e51d4024c4964f9364e4180079e56430203f0300be5181837814468116280c39475009324f9364e0dc00080fc0c02f945b886db76d9b595a5594e52,
0x510037f85d329ff49c1004a001d4ec0048432c1200251719c370c00945c671800945e74e55494400945e7670203f02f0c2564316d8984a4ec3741a5e89dd08a62a8acf48b01d264f151c291c0e53bc12,
0x6fca8a25df791c1409c21d9e4002512a2895a25996a82580129d10811d0d4e8bb04800946192a2895a17e5f57c5ed5c741022b1247da1b8683b16c5e151f7871f88761e7e5fa87d457edfc1906f359fd,
0x17a74420474353a2ee8200251790129665a580a8a25685f97d5f17ba095c409072b1245d03b16c5e151735ad714b97010c505bd2d3585d00d2736436180b146cee1484f4450f0985e001c3945c09665a,
0x13c455ac5c51c631b53f4fc0070e51a08c4a25685f97d5f17b709c1488a00f0ff4917a4556c5e4bf5dd6b5d92f170975d4db4c00601c473712a420a726c2c34cd43dc213500094659a08a896a895a1e4,
0xf0ff491745cc5c1809c5ad71370f45c00301c2b5bcd6348f12441c3385c00251a0a895a17e5f57c5ec4f2013fa2a7811d4755461181333707855400946895a04f11c4518c661b53e11c0094682a2568,
0x5fa7a0f17da31243fd7c5ecd489a0489e058a60681e2a8ae0853a2c5545c51d69198bb301413d16b1582436cd301cd3001c3946823128948a03352048160681e0889a278a62a5a17e5f57c5edc2704a0,
0x59e1986400a0a5134ddf78167488c1a256700251a08d3571619997e99663986605f5075ed7c3053234c009468257102586669966398660490ac41d052384c0cd07001c394682311c2a25c14896828203,
0x1c39451545400a26515a16800289a0a5148922001c3705c3000c4a2689000ac70dc270c002b0c431000a0a5159d5c586664097e9966398660488ac5f5e0951f677e537dd07949f85edf95f1432b000,
0x7e1f80025494a540021a4561c868000f28994524a24007d9677ddf70025459e53950008561986a1a002154883c0f000855f67d8008565495000781df77c00455c3a26518561500122781e00012280e03,
0x20000401001fe48a0080601001fe48a00800007f9157fdfe0021e875fe7f8007f21e7f61e001f87edfc7f0007e1fb7ec0087a1f878007e1f97e9f8001f87e5f90021a8761e8780086a1d874007de54,
0x434ac0ad0d0010d2b0c42ecbb00282a2461a240059d2277d0d4340059d22a0930a08004896877e820f167785670020380522a09df0060089a0480a278140c0362981a078aa2b8222c335220020000a00,
0x6e489672ed3c1b8004896812122001fb3106e1b800435df4890848800a25fb802547e5587ec00]

set_option maxRecDepth 2000000 in
private theorem checked192 : checkColumn 8 59186376 192 10 10 1023 63 492 60 leftAuts rightAuts specs 0x1e00000000000005f0000000000000df00000000000001e000000000040000000001000000000000989400000800000909500000800000000000003fb00040a00000bef002000000801fb100002200007fb80000000000bbf100000200801f9000000000001fb000000000001fb004000000041c983101004020000ab1000041000000200002000000001000000000000a390001c000000c3110014000000071008040000002000aec8200000021002498a040000a100a6dd20000000100169820001002100a4d860440000000ae48200080001000618800000000002080200400020002008000400000808000000000000000008000400001000001004400020f66346000200a03663c208040060bb638204100020ba6382040000e01673c0484400203661401c0000000260000805ef000060000804df 0x7c00001b52000006c4800001b12000006448000000000000000000000000000000000000000000000006d480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b52000006d4800001b52000006c48000000000000000000000000000000000000000052000000d4800001b5200000000000000000000000000000000000000000000b925b52000036d480192db52000000c48000000000000000000000000000000000001925b52000006c480b925b12000000000000000000000000000000000000000000000000000000000c4800000000000000000000000000000064480000000000000000000001b52000006d4800001b12000006c48000000000000000000000000000000000000000052000000d480000000000000000000000000000000c480000000000000000000001b12000006c4800001b12000006c48000000000000000000000000000000000000000000000000d4800000312000000000000000000000001480000000000000000000001b12000006c4800001b12000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000000006496d4800001b12000006c4800001b12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c192 = true := by decide +kernel

private theorem glue192 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (192 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 192 10 10 1023 63 492 60 leftAuts rightAuts specs 0x1e00000000000005f0000000000000df00000000000001e000000000040000000001000000000000989400000800000909500000800000000000003fb00040a00000bef002000000801fb100002200007fb80000000000bbf100000200801f9000000000001fb000000000001fb004000000041c983101004020000ab1000041000000200002000000001000000000000a390001c000000c3110014000000071008040000002000aec8200000021002498a040000a100a6dd20000000100169820001002100a4d860440000000ae48200080001000618800000000002080200400020002008000400000808000000000000000008000400001000001004400020f66346000200a03663c208040060bb638204100020ba6382040000e01673c0484400203661401c0000000260000805ef000060000804df 0x7c00001b52000006c4800001b12000006448000000000000000000000000000000000000000000000006d480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b52000006d4800001b52000006c48000000000000000000000000000000000000000052000000d4800001b5200000000000000000000000000000000000000000000b925b52000036d480192db52000000c48000000000000000000000000000000000001925b52000006c480b925b12000000000000000000000000000000000000000000000000000000000c4800000000000000000000000000000064480000000000000000000001b52000006d4800001b12000006c48000000000000000000000000000000000000000052000000d480000000000000000000000000000000c480000000000000000000001b12000006c4800001b12000006c48000000000000000000000000000000000000000000000000d4800000312000000000000000000000001480000000000000000000001b12000006c4800001b12000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000000006496d4800001b12000006c4800001b12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c192 autL_ok autG_ok specs_ok checked192 r hm hw

end RamseyColumnCert

namespace RamseyHeavyCert

open OMA.R45

private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private def c218 : List Nat := [
0x2cbae6b9002d04dd37002cb08822002c1350d4002d02a4a9002c1abeaf002c102008002d0b06c1002cba8ea3002cb3e4f9002cb09826002cbadab6002cbaceb3002cba0a82002cf8f23c002cb4290a,
0xafabe002d02b4ad002ce22088002cda8aa3a8c00b3280a0000b3ac1a8aa2002c19fa7e002c101c07002cca328c002cb09c27002c1348d2002cca5695002c100c03002d02acab002c1a4e93002cfa9ea7,
0x2cca2689002c1b38e338c00b2ed041d07002cb09425002cb9fe7f002cd18862002d0b2d0d43400b3acb3e8fa002ceb2cf53d400b2c2308c00b40aa2a800b2eb0ac000b06ce388e2002cca1a86002c1,
0x35cd7002c102409002cba5294002ce22c8b002cb9f27c002cbb0ec3002cd1a469002c1a6699002cca0e83002cd19465002c19ee7b002cda8ecba92a4002ccadeb7002c100802002cba5e97002c1a4290,
0x2ce2288a002cca4a92002cd1a068002c1a1284002cd1a86a002c1ae2b8002cba6a9a002c1a2a8a002c1a7e9f002cb08020002c101405002cd19c67002cd18c63002c1b0ac2002d0b2d0842000b36c1,
0xb3ac1398e6002d02c0b0002cdb41324c800b36c1354d5002a5aa2a8002a5b46a7a9400a96a6a9400b3ac1a92a5a9400b2e85a1400b3acb3dcf7002d0b2d0942400b2ebfafc00b329ea7800b46cfa9aa6,
0x2c1b36d0aa2cbb3a1d38cf52188560c01628ae2bd3542a24564f82242538a111946a6a2a6002cd198676b4e2000e2aa2a8002d0b3acda9d332ae2e2188b7f9ff19aa70022660ce3a9c00b2e8ea3800,
0x2ceb42a8874e32b8852be243998400a5495cc78f8bd8823d5294a002a8999cb2346d80a66001b66bc65a8c00aa0691a207b3c000158e5e8c30458ba9000b06d0b34d3845358be30308c462d8d044c4,
0x4cdff22c898bd352d0ba8862e2549a82e001c6a2002a8881df474d0000c73425231c00b42a8b390a09827080f738a2f7f88695000b42cdb388621535b3e2f22573002a838cbd8808c781299257314129,
0x6b468a8e113ead7002cdb41094d1aa70543b5800b36ceb2c8a3e465190f822dad84468b5400b42cd4253409827080f769c64195ad84468b500015c4b916d3002a8b3a077fc85b4800b3acdb42a82ac66,
0x22ce66a22f085072b8afb718902003566dd002c100402582dc0006919dafb6c00b34661a1afb6800aa0f79ce754550576a1a45ad9002cdb41094d1bfb58366a5c050ad8002cdb42ce425343e48a6ac3c,
0x396242bcaa62adf002cbb36ceb06d0aa2deb7425091a8389361a868355fe2148638e115408939402644af2a22438800b36a8b3acb088f5421fe8746619d077fdad3e2de002ceb2ed0952dab6ed23e089,
0xb0403020d68bd3508425092111c1b30a82b0bd5a6f81506c71595906c818371636e433370000098a2d8b56498607c1b5715a0c192002a89da7845a76002cdb3ac1aa2d0199361a8687f885218e384489,
0x4fcb564d3f001bc8507ab8000b3acdb06d0aa0af398ae6240360cd639c7f1fa088009c26a22a9cb52e986614159e000b3acdb06a800d83020d639ede1c072815b0270308855c2d01761472002cbb42cd,
0x729c94c6499764a14531002ccb3acdb42a8b2ce2086545948b2262f4d4af41edeb7425a84248818f054143655c4fc8c886084a47fa8211a7d3f002a822edf7fa1d1c600268fc6e2e01fe0827205888de,
0x14c5492d31002ceb2ea8215fe87664a7c71a820034097b8400b3acdb42ccaa2c1b2ce20865400402b7add090e65680b5742f596c70ac8b2262f4d5b09ee7c9f4af41c2599d3f2ea2e6409802a22b16c6,
0x1e0827fa11806122147e2308e88602888bd4f98f854133ed646e02985400b2eceb42ccb06cdaa0e29ee7c9f48b2262f4d4e641edeb7425a8424951b0b8531358677fa119947f1fa02232202ea2e26a68,
0xa8205272217811fb8800b36d0b2ea84d6e2a7c70a82054a48d886e2002ccb06a8844848488e8168f37c7d59602a348ca39e1b8800b2ed0b06cdb3aa88bd35952deb74306c8af38907b7c210942435867,
0xb42ceb32deb76a1389072248b8bd359ee7c9f6e10080139adf08424951310c0316c95d6cee2b8c00b3acbaa085b85fe8766482e9fa80d0256217811fb8400b3acbaa08b226de99ed3b89fe87664a7c70,
0x77d93002c1b36d0b3accb2ea8b7adda84e241c8922e2f4d67b9f27db8402004afb7c2109254b8ce37fa1d9929fa80d0a898f036e427205888702d4b66cd930bc0f59470002a8885e047ee4002cbb06cd,
0x2ccb36ceb06d0aa065191333488521aaf5ceb0ac59381c664da113958a2bca889193002ceb42c1b32cbaa1733d486214f8224e691a2f844ae2a10aa7d84a98019ed599167ca845d9f6a078267232d3,
0x8088c80473766d37d27645d188e67745a39002ceb42cdaa1382aca938c862348e884c431000b3aa8216cf1a4869b049b9605234987c6e60006e1bdd6b9400b36c1aa2cca04d3096826b6839f2659f6e3,
0xb8c0243538805e11cc52a39b596a46a342913d659326037a60002cbb42cdb3accb06a82193834e111a485312052ace32c0052a5849ec68b3cf8b8cf5abe7d9f1a7adeb0adab1ad64591844176e61486e,
0x1a2cf3e0c4814de8e6609966723055152d3886084f8c21dc818d9d82512b7986900027081ad37800aa2218213e4f800b42cbb32cdb3aa8b04f538c851a667b4cd399605a3cab2c0052a5849ec68b3cf8,
0x8148d23a217cd2b4ac00b42cbb3acdb06a834c86a0682a0e6c12446091372bce33d485014791f21424a202f98d0455b0c55d0318260460111d460800b06d0b36ceb2ea84e0a938cf52188534e114d469,
0x8bd0a002cb0a024a8c69002cdb06ce2388d38cf52180534e6c118497cc60142455dc4802d7960800b06d0b3acdaa0e33d48621405a04d32a4ab4e10d2c1841a4893de24b3d37a8e07a0a839966c12582,
0x7c26c35d805fcec60000b3acd190f5b6c867ce6d180829b1b21fc306c26d002ceaa2cdb06cb34e81a0a8399425808f51a4e32180691448175f31266c35c6a1fda86c0210c0319359f18461002d0428f7,
0x5f5a6121020ada4819a8479284f58e5f400b3aa899573218851fc768466c804892485025a2e7c4bf46a242fc001e08274c82002ceaa2cdb04d3a04643d6dba0a839948d8088e218061866d1144e1444f,
0x8b9ef3fc4b685ef00059111a469000aa07a4e6068b89b40800b3acdb06a834e81190864ad0a3d6dba0a8399425215378e1731a4e30140691a4bb4c4f209b20c15a6c0125742f2fe02232017bdee36446,
0x8867b3058930400b3acdb06a8b2d7da04642192b428f5b6e82a0c2534d731a4e3014061e1b20c15a6c0121d95d8082f231ef9b1ee35c6a12e4d6a0217bc00aa22d9950a11849181d6691d41e93940a06,
0xb06cc34e659f4f55cc8642869230c17c5a82486a844c1002ceb36c1b32a834e81190864ad0a3d6dba0a839967d215378e1731a5ef8048c808bf6c0306c8c16a06a1ee11840927bc00b06a80140641e7c,
0x30400b06d0014062b8af6264d002ceb06cdaa2cb34cf54ad732190a1a4e321681018644dedb8e025a0a839957d7be4512044174c1804786c830568120457a17e6c7b8d71aad36a24d085ee002ceaa2cd,
0x495d0bc3b699a5175a4751ef000430edb90ec00b36c1008d33d5af0946938c050455b0c031100356c95d6e4da0400c58d650e5ef002c1b3aa8b36d038c8621405019079f27b9362f226074d989610aa,
0x1681196b01b86f846b12264591a071685d1e5d4a0e82a8db7084436a95c10011568c1002ceb36c1aa2cc34cf54ad732190a1a4e3016816bc25a0a839967d305506a06a1f0799b1ae118497bd5c0c15a,
0x6da8ba0a839966c755bc0b5ae1b60124a2679d1a7d400b3aa89944922889b3c6e1bee5809d51805817896285f575400b2da408823559b6091a500069541a4002cdb06ccb3aa8b2cd33d46938eaf21885,
0x3f22a662723a541652313be72000054024c6980c3ed8e8a8b240000014434015c7f4113ed5b40000aa1fe196659b11a79df1142e5002ceb42cdb2ea87f933874a889c8a226cf3dd0719464a302208e8a,
0xb06ceb42a8874a889c92898b1008f7394892a4059c95b6303443cb25718e8b0100319865013101014464898ce138400b06ceb42a8874a889c92898b1258f7394892a405048116395d6355c2c901448bb,
0x875071b681a0e826a4a889cf722889b3ea380469018053486569402192074da67154549ca5c56c3f97000b06ceaa2d0874a889c92898963dc8a3948946846125001805f7e0e115500001ab6b03792000,
0xb06cdaa0d37f8644ce1d2a22722a053dc89b3e817d469018053486541da581d363946d8049225a268507bb9683a0aa36a6489711a401f715454b4df9385d7404521359e7dc00b3ac1b42cdaa0d37f933,
0xb42cdb06a834dfe4ce1d2a2273dc8a226cfa05f51a406014d21950769402192074d8e52a6057de02274968b22d804b2630120455d6355c2ecbe4422e654ec02998449ab6ec420fd636e8d910800b3ad0,
0xb42cdb06a834c06015fe348654ce1d41ca889cf722889b3da50086481d36394a9a05f51a4421b86f808962862d8062c2c98c0458d570bb2f9106540a6f6a3a0a839b1d56f4000fc436f563365bd002ce,
0xb79afa0a83995fe38c69015a86906a609ee815ef1f2018088c6a000b36c1b3aa81948a226cf3de8134dbd874fa8a9b680a821b6838066524a26469e77c450131d279c00b38892849f8b22a2ca2a002ce,
0x919ef002ceaa067808e321a659b0497ce6d142469b400b3a278bc8689c00b06ceb34d321a11351734ad2b002cdb3ac1b32a834dfe216dea04019ed2b5ce546bda8a0a7ca0e7d996de002cdb06a834e81,
0x38c8641d2614df8156d33c118798ea571720c015568f0001f93c15d0a9b01d880760f0002459185a14df815516461f93c17a5d41345800aa16a798ea45800aa20719e7645d189d27a45918001084a91f,
0x2ace241edf422dd09424086542a8893948ab3e077fd9135867218e30080935d92889872348e884b48818524aa78426d7bd163c24b13e6f20c7a6cdbb0bc83002ceb2ea895024b3e077fc8d23a6d19e02,
0x2a891646494527866f002a8420d077e454947a002c1b3acc41ce7b85899f67b9f2e1002a8b39ff8908545800b36d04ccab38907b7cf02b8838bc83002ceaa08622dff3c000b2ed0b06cdb3aa82b933,
0x3ad6b47800b3accb06d0b36a8b2caa4ccab38907b7c83458e662403020d6422dda84893c22f4d6e195221820b461417570306c07f8469fa8168b9118002a838d082a8ab2348c88a2d1ea6f4791d7866f,
0xa82b0bd5a6c2781c5b28009aa9ee02ea20614fc365b89e000b3accb06d0b36cbaa0aa4ccab38907b7c83458e662403020d6422dda84893c22f4d6e10925499ed34609c9be227fa642d69f47986a81e1,
0xa82d34a5df8848c4a400b2eccb36ceb42a8b7caf2ba24398894d6a1090300c55c6c9b357615b8ae2000d71f948515b295c303215a6741c95c00b2ed0b36c1aa003020d64d507b7cf009424085fe1c9b3,
0x62a0734c06a04054d9a579c86abcf5306b01a605ac48d23a4591a081685d1b60124a2e7e1f12c6d315454a0c528c666a928275c0b031a91195b631740d10f5719404e31002ceb2ea838cf521467a7e67,
0x42cb05cd0a89daf224e509682b4a837b88d2398080a6d91a4b1fc4fb4db0208306ca6d002d0b3ac12a0a941e27224e5228f7b3e31389a88c400b06cdb42ceb32a82a4a889c8a226cf3dce541cd219065,
0x3d4862166da9983b7eca08420004029eedcb258a9f2a1b20ae2bd359f5164a4898453852ae2569b04c40b1fd4832202232013654567531002cdb2ed0b3ac1aa231874e33d48634c06a0405b7a4d61136,
0x249f87c6d31545414a66a91d702e76631173d0c38eaa6002c1b42cdb32a8b393119631874e32188564ea660d0d2c020004029eedc62a7ca84af4d67d8912922611a9800b2ec1b32ceb36d0aa231874e3,
0x224e509682b4a837b88d239808864692def13df37b800aa2d0b36c1b3acc8c61d21486abcf538d31192b7196b0adab1ad6a634c054ac89394f7b3e07914693053691a05612241685d234af886081b601,
0xb32d0b36c1aa2a64ccaa7b883b7d1639989358ab38908b76a1224f08bd35b8654886082d07f615b005c3057180002cdb2ed0b3ac1aa2a64ccab951082a8d301a81016de7fa4d6248638d738bd3642daf,
0xb02bf47824084300c55c6c9b3574130787e2101c37d9a5950fa3563a38299ac457ec4676e1845d199e6bf0021986104860007edf4495fb0004a1144968c45002cdb41359ac441212568d7c1266b002ce,
0x596870628858dca72510330ce6719d334cf8fd2d4b249afc00b2ea8b32ceb42cdb06a64cdeeb7cf02a883458892ae2f4d61135d0838add952a139ae1626786008c8b4ba6409c888b5618d68168f2dabe,
0x495800017b7c9257c800b32ceb42cdaa2c1b2deea9933420ab38add950aa20edf458f02262fa84e64d6e1626784782509021844d76009c232228b601a24b52e986642bf569b0070151f95d95db20ac2f,
0x22f2f4ba618dc2f400b32ceb2ed0b36a8a99084ccab951ee38adfb74242a883458f02262f4d4e6626bf1c9b30a95a0bc2ba869fa82e19e11e084d7601652708c88a2d2d4ba61990054187c8499297c,
0xb3accb42c1b36cbaa2a64ccaa2adee38908b76a120edf45889398f08bd35b8425090219511e624d69e2bfa7c72a81b30a82b0bd806ecbd8808c4fa2223898b81f397df0112bf00049119a69b9f3175f3,
0x8654afc029ee7c9f6e26c13f7fa119bc7f80ae2002ceb32d0b36cba99332ad087badd090aa20edf458e6afe5438821a84893c22f4d6e100a7b9f27db895a02d5d0bc2b6c067a7d294fea0a887a4fc00,
0xa8483b7d16224e63c22f4d6e1b280338d897fa7bb2467a7e7cb2070a827d772e43409ca889588a0b2d5448fa3d32e3e002cbb3ad0b36ccaa2a64ccaa2adee38908b76a120edf45889398f08bd35b8424,
0x6bc2019c00b346619ed2b4800aa2cdb06d0a99332ad089508341ce234c05b79fe38d73692a6002d0b36c1a98aa4cdeeb7c83458e68fae20040862483002ceb42cdb06cbb32a8a99332a8ab7b8e2422dd,
0x22087b3ce43dad2389a7088233d5ff4d86a3561e6d8a809ade5580800d8a38800b42c12a4a800402646de002ceb2ea821ed2222cf3d821081b66bc6a3d5ff38800b2eceb36d022087b3cf64cd08b49a7,
0x7b0ec241e97b45b7a400b42cdaa2ceb06cba98f639087222cf19ce23486419607199363558a41da562800aa2c1b4184890012bd8a62800b40a8b798a53c08089a55582669400b2ec1b3acdaa2d0a9867,
0x628ad2b0872222441d0953cf5088642a0672e4b88b18d23c17815521b82c6b85b002c1b3acdb42a86293422087b3d09195b63dc6481cad2b22441ca92a0673907c1b6056a48f0ca2c57cb72c91c66229,
0x628ad2b0872222441ca8b3c67391094d14f088233d68a6da8b098f75585b8a4912422c6951c7b1ed14c5f9794f002c1b3ad0aa18a2b4ac21c88891073910996e437785469400b42cdb3ac1aa008390d2,
0x2222441c6742534244908b0b26300b93a5b965de1524e002a8b36cbb3ad0628ac21c678b28ca2a8b4d088b3d09194236d822190ad891077a51c6b9ec7b44117e4e93800b06ceaa2d0b36cb19464a30d2,
0xd82d6a55e3681704d66654df7391b4697473800b3acdb42a86293422087b3d09195b6190ad2b22441dae1065b7765915454985ce181ce002ceb42cdb06cbaa28ca2a8b0894f00801190d2628ad2b087,
0x4be52714c6314c970c360c9aa561e950c0a71e5310d43002ceb42cdb06cbaa14f0080119464a30d2628ad2b0872222441ca92a2cf19ce44253408823a29b6a2cf793a292e4b863a2c6340b23e051b9ae,
0x41ca92a0674d07c1b6056ada923c360ca2c560b72c8b3029988a58c3b09002e348ad5d2ec3e65162055e9002c1b36ceaa2d0628ad2b08722224a194fa128541dce3490939001566d809c260093491a44,
0x469c85f8c74ba5890000aa2d0b3ac1b34d2629093914f005ce56427098642b4ac21c88891073e9e96b8411015d56c0b7a400b42ceb06cdaa0d2629093914f005ce564f709c260088821c6481cad2b224,
0x440c771dc7002c1b36ceb42a850de9628ad2b08722224a194fa128541dce3490939001566d83dc2709802190a92a0674d2086b8410d95d6a55e02d5b631132e4b846e2c8ad8d538f25341305e4065542,
0xb3ad0aa1e9628ad2b08722224a194fa128541dce3490939001566d83dc270980219207194a819d341f06d815bc6a48f52c360ca2c560b72c8b302a29630905300b8ae419095d330ce3243e588156519d,
0x3153070e679c0360c846181586880a1119b5d97805046002cdb06ceb42a8628ad2b08722224a194fa12850046434907391094d1ce5642609ed871dae900410da5b96530155c54bddd6804b96400b06cd,
0x8a58c242008ac7b6e4323f9a98513b3a15e36ce954d628cc013bd9836c00b42cdb06ceb32a8628ad2b0872222441e8639109348641954f00684a165921aaf3d6b0566b109827b62469112f14e52714c6,
0xb42a86293422087b3d092b4ac8910769c233d5ff1a9b63dc781da0082c903bc00b36d0aa2ceb044621d8a2b4ac2222441d094d1a73d5ff6a87cb3c231a9b63dc222a4a819ce4815ab23c2e8b0b72c8b3,
0x6293422087b3d092b4ac89107119a708cf57fc6a6d8f7098222a067391aa1f0db35956004023bda90c9646d40a1ee002420b8a4b92e14063a2c6340b04ced59c3443dac6502e2c5628d4f28d400b3acd,
0x21c88891074d2cf119a708cf57fc6a6da350d9a90b4f709822a18a92a067390d61e1568000100a842415e59a8582e29b1d3a2e4b88b18d23c133a9952c63328e32b16c6711c2519c4002ceb42cdb06a8,
0xb4088708ad2b08789107426c78ccb1b18025595405ec7002c1b3aa8b40ad2b087222242a4e44255e04c17656c6002c1b3888390933aa14578e8b1c0028c9b851c2002ceb42cdaa2ccb06cb629092b4ac,
0x2a4a819e350d82d6a5c46ac7c1e608b1cb88a4912409f2562c802142dcb34ee388cc998e000b36ceaa2d02b4ac21c88891074d1096d826558f72a22b63490b1e0b8a53ab1c00b04010215655800b3aa8,
0x2cdb3ad0aa18a2b4ac21c888910742534119a73d6389fa7fa0264b3c237fc6a6d8f79a44811091241ec801ed1ec5373c91002ceb36d0aa18a4d08821ecf424ad2b22441c4669c233d5ff1a9b63dc22,
0xaa2d0628ad2b0872222441d094d04669cf52a2cf08dff1a9b63dc67246292e22b8e27e9fe80992691111b7a09b24deb82c4800c04089b573dd10c8ff14c806a5aa1d53a1042d6b233598b137ec693deb,
0xb42c1aa18a2b4ac21c88891072a4a8b3c67391094d04669c233d5ff1a9b63de38010039fa7fa02649a4442460b8a4b92e11b8b22b7a08f24c9b7ac79816033bd3a6aa330d8b157995360e4002c1b36ce,
0xaec00b3ac139ce7002a881e07002a8779de002cb0a028002cdb04d334c00b32bdaf400aa22188400b40ae2b800b32c4b1000b42ceb36a8629092b4ac4d0872222441ce435607191a77fcf539000b36ce,
0x3d800aa2689a000aa1ff7fc00b2e8ba2c00b36d04d535002d02a0a8002a881204002a888a22002cdb41344d000b06ce394e5002a881a06002cb08421002c1a5a96002cb09024002c1b34d134400b06bb,
0x88000b388721c00b388521400b2e91a4400b2ea0a8000b42cd4cd33002d0b35364d800aa21e87800aa20180400b32baae800b06b2ac800b040601800b2ece3e0f8002c100401002a8799e6002cbb38f6,
0x89625002d0b2d0bb4000aa1e579400b069ca7000b327d9f400b3ac13a0e8002a899665002cbaf2bc002d0b2d0c43000aa1e178400b388621800b40ac2b000b388922400b329ba6c00b2e9da7400aa220,
0x4dd37002cd350d4002a8771dc002cca86a1002ccad2b4002a887e1f002cd19866002cca6298002ce3e6ce002a899e67002a878de3002d18f2d1002ccac6b1002c1a0681002a88761d002c101004002a8,
0x45800aa22489000aa2adab400aa20581400aa22388c00aa1e078000aa1df77c00aa1dd77400a96a8aa6a5002a880a02002a87f9fe002cd19064002a8791e4002a89ce73002cd348d2002a8789e2002cd,
0x44198650180e00062909098284d0656d8d458133348e62b0380e965570100458e630b20e000629092b00702405354e64593319207216ce879076b4280996039800398d5629092b4ac4d1167fd073d5a7,
0x2b1340481163a5e48d1c9957900065348e6629094d17a5e45317e5e978006290919207b39ad098284d0656d8d45808a39c852a4a84ccd2398ac0e1646d473811a925e2b2e229630e9048116395c2dcb3,
0x228e721533348e62b0120418c554b80f22b6a8971de04590006293419207b39ad0a109194266d8d4228852a133a30d2398ac58038a2a8b5e58c2e4b863a2b04097596040f0776a83800133348e63918a,
0x3918a4d12347265470000e0026293419207b39ad0a109194266d88a39c852a133a30d2398e42b164638b28a58c0457906e8b55e8ab5d511b83a809b525473811640018a4d06481ece6b42842465099b6,
0xb39ad0a065099b6351645668aa2c38008e8228e7214a92a133398e42b4ac2dcb22ce378a58c06c1a54d8d0f02c6ad556a5521b8733a6026d6102803a3b0998ccbb4ed964511c979ec37e639c45f4ec00,
0x8b0a23c4b88ad8d25c1a07e04584731dc2e0ee026a9ab554a040c6f37e171d66311e5b90c5537c001284811d8111c00194d29866317c5c5de6300133348e6628ac8a58c3c4f10028c3498a4253419207,
0x6293496e6513d30485fd7152f4bc003918a4d263995dd485ea169747a0ed1680046dea111747a0ed98c002a06519133a30d2398e4629092b13481c85b38e7229ad0a0266d8d40e00259159a2a8b4ed8e,
0x68410159a16c4b0dbfb59810018a2b0e634933630b9638b837c68a18a819464a30e44d02609cf755a11634868aca327a121bc5aa2e8a5428403285b62bdaf2bb9ce754bd1b455811384976981000e4,
0x6a6940ca936d6d91ee5b995cd1504100065190d23998a426c24d1b60a02354001a100b56685576c4046c3571bf10ed66dc3d1bdab0dda9701420a00037c68a1865348e662909b0934605b60a0235415b,
0x2c8b3471988a65e2789f052025787c1b4324155f6d61a374a681a3b3b0a78721a000653918a4d0680a0f7844fa3a0e609827558644ccd2424ac5428402e856395db60b7106bd661aaaf2951f06daedbc,
0xd82d419a96ac6d1e61baf40062934392bdaf2bb9cc683de75290a5196113e827425aa1b5496a5c60c8ca6d6d151dc60018a4d0e49cc683de7529065844fa5e4863a0a92a133348e6424ac02cf3638b7,
0xa0f7844faa30a82a441a2a8b5e4e83982609d564ccd2424acaf65002d8e4725e0515e0b2d670656954cd09800a30a82a6861068aa2ce61a02809827558f7190e4629094d2bdaf2bb9ce752921a945c6,
0x27225809411dc7f762016d0503f1e6504003918a42534ae5fe214863d6cf6bed4b3c0062933ae507aeab9000ad2b21e89085ae400a18df60426aea85ae684ae2a5abaabab6acae800194e4629341a286,
0x69ce62b0ad41d59019899ee7c9f667b4e652708c889e1482b90018a4d0e47f8853d509b3c8bb52db69ce62b0ad41ce36bcd4564066267b9f27d99e6515454b4eda084f8048116395d5717a2dc2a889b1,
0x3918a424ad2b1347f8853d4e369ed4085076bedab6cd4564066267b9f27d99e6515055ae62580877206016cc2a569b1048115047f5717a47db43f1e6ae40062934391fe3d4e3b3c8bb51096bcd4216db,
0x4d4644ce6799454999cb12c57778948a5ea486660018a4d0e4996b91bacf22c89196111dc68731cb149cb0018a4d0e4996b91bacf22c89196111dc643e068378d4348f5b4e667305299800b3c8b3e0e6,
0x2b4772046e8061627098896669f67c6b5a9088375655c0458c56cb92e0c22f0fb63a340301011d9830194a48ea04e9187e90abc8e609d8ac121126b17f17411049000e462934b3c8b226b9196111de01,
0x6340c9ec02190f81a0de4267d9f1ad6a8225655b04035101a9594736d6100e49a58e1f04eafac2b191a451105d5d1d448444002b94cd8a2b0e6349849ec02192cf3e08b391342246584468378d44d509,
0x610498089c88a052dd8e02d8c2e18d11267994544852078c9a850734f2018d08c2550d30a287eadc6d0f215c063f4fc659cc3745d988c2002b934acf22ce46293422465844d44d5332b0e66100b630b8,
0xb59c00d4375695c045bf00107ae464b3cf822ce46293422465844686b422426c2348d437959b12c3a18e654284a15bf6a5c0509c0002b9192cf3e08b3918a4d089196111a0de351354ccd2399092b4ac,
0x196111a0de42421b708535135a70120458e634b948d228a65ea769e570336d4738049725602799cb13123002b9192cf3e08b3918a4d089196111a0de350d239909b0a8641dad0895056684b1285b0dbf,
0xb3ad50867cb727d9960187cb84898c77a6804923a75b4a7875575be0a8c2001bf30acf22ce462934226b91961126897842011ce010018a4d0e4ae5332b0e6349bf6127bb3cc2b567c9f665190f822c89,
0x8020002aaa6e9b002aa08421002a530aaaaa800346a5a9400309324c8003086318c0030a99a64003086218800308d134400629342b109390e6b3cf82248bae69c349331906584468379bf610c29ec85,
0x6ca0f1e1b90a41fa0e82a0591618040259206d5c574da58c1943d9736800a65323d909875dc3401f0000907d6358c000441a6441100063080214c8626d9093d88522a1d8293322800a6e99a6a99002aa,
0x2acaa2d224884ae2362264a81a0a83341df741cf159cf000204c90964592648003086208463aa8d14c820229b6424253d824875332acaa4220a8248939492892204d8ae2d2212860e1b1b0830300c49f,
0x424f6090da218f538e11840893949283dcf60e8101682612834da6c77ed3790607808d7885949dd48886d1d9376c2160c47d6cc9200063080214ca99189b6424f6368868461024a203948938cf522933,
0x3da217812a141695f800188213446308132a65b63d909874e360c05610b0a0682a0e4d01886844e5224f52488a8820f77cbe4e6d3636238b9e4788113b45962d7e4913900021346994c86208063229b6,
0x2d2212a93322825090d007ddf74168234570180588a4b7898949e4b00021188d118c20a6532229b6424f6874863d4e384583224e5a0405a0984a0e6c5f896235dfb4de478927889395f8004c8d1a6509,
0xa0e82a04742188d84622224e564a242b88d000214c8c218c62081b63d9095fa202d221420aa2ad332488a82889394a1891362ba0e6446c3a1b083c301d1b21d00018c2008462a64d14c9b63d9095fa20,
0x82993448d231b63d8921ad7e2a88a426212d62223a1321a11226242b9362d0e5420ab09185644097bde079454798943aa17571720c0e056c8e0002008463189325f9082a8ab229b6424f6880b48864b,
0x13218c2018821a65b63d9092357e4cc8e82896884aa2288989024a0405a09efa0de0014000802118c624ca992357e2a88a6d9093d8242188c846212262423a81016827be837808e000c218c6208532,
0x4ccab2a805010e382889396242b991a0682a0c1f77096b908900063084624c820a64d15f9082a8ab4cc8a6d9093d8242348e8288939496892212b8b401585644097bde079454798ea571720c01556c05,
0x6662063c0ea06a0a856039407624ae8bc8b7992a47ddd2d400a64d15c454799723a9e6001344ca99875dcb928100089a7e9f0008919866000894d1340008934cd3000210806318932a65b63d9092297e,
0x20084d14c8c22246618aaa4d0d32d4e3875082a8ab348030116039407626d02ba2f22c9f8306c1c5b383a0d0ad0328e302d9990380f588b60029f34c20084d14c934a64e3874aa2ac03012212d4b4,
0x9a85749d6f2d800225344c8d33469909487220aa892b2aceb438d865b12a47ddd2d800a7c6230866085344ca9934cd138cd200c04875082d4b6092a1096a007ddc2589582c6c6cc2f5980e6196c47c25,
0x2c0ae91d6039488348039a66a15c5617d6f77927241998a50c2f90f49188685f6438ed641f600021080894d13234c6219a9934425acab3ad0043d9603948821ce3348032aa242d80e035876156b47669,
0xacab3ad0043d96001ce534a7e00c0e035855796b7da8012e7f5c16f165276650c2fa1f2420b8a47143d246c9a10cd24000200848918866a64d14c93434c25acab3ad00d5ac043d95e6140e21ce32da1e,
0x4200060caa2a80060cab2ac0060d334cc004913434cd14c98360c00224214d13234cd1a640438c253dab221eb3ad2472da1e491865b12a141dd490004d02134e9934532224620802521ce32da1e2c0ae,
0x420204c934a64d122533189862d1855a91f5b296a8297a86985662039408799712545482d721c4ea835e60029f224d3420204c934490d1a65855a296a8297a86985662001d6914d6a778ea5a80060d08,
0x2aa9f3aea0a85593940801c16075895bad02b85214d5d8bd6d0a8e83b9b0579e3784713f1b278400344d3a65df5aceb3ac003452434d080829f4c9347998505959a84f6a8220a04eba040060e9f490d3,
0x1c160762f624e822c9fb415e82d5d1b071839b240c370cda2198004910808089344d3a65e65b8f6ac959acc16ad16b5b80060d324d2812d1e6885e15b80042133080622269934c21aa8d12ad3449132,
0x34d08080b4895867851d97568496a08bea1395594cc001988621800198852140060e99a7d342acaa34532084d3490c222466188204cd0879a812d16e4765d5a05815d2515a96a8297a86985662139408,
0x4d1324929934cd160cf6ac959acc16ad1865a16c47d1f0011d4c93434cd161585001344c90808089490d134e9960cb4619333dab2566b305ab45a16b4751d001322a88560d3318a993469f4d0862ad24,
0xa65834c91f4d2e44d000a85243469934d6834c00a869fa82a1000aba86a1000ab0810834d24564ab00134218ab47caa345323940801e2f624ae2ac0088066230660011f475344ca20880004202022585,
0x2a134c66]

set_option maxRecDepth 2000000 in
private theorem checked218 : checkColumn 8 59186376 218 10 10 1023 63 485 77 leftAuts rightAuts specs 0x40000004000200040000006001200554000016186b0071100000408720008000000419000001000000010120055d0020041902000300010081800000000000000020800000800020001563eafb79f00000001000000000000012200020009120eaf37ff000a5f5bfbdfbf0008449d60b96000003080000ef900075226af279b000a1d40180000000000e00000000009562eaf239b000b03407feeff0005422eaf36df0000000000019820000040102141220004000470a600007f00020000060860008440920d9a71800010000006006004000480a600007f00040000800010060000c4e400007e00000000100010040008e4e400007f40004c4e600007f1b00063431000080c47ac70e95ff01000000006200c4ef7bc70e01fce4ed7bc70e15ff3d21ac78fffe00c47f7bc70e95ffa4e85b870e95ff 0x3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000000000000001480000000000000000000000052000000000000000000000000040000000000000000000000000000000000000000000000001480000000000000000000000000000000000000000000000000000000005200000000000000052000000000000000000000000000000000000000000000000000000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000014800000000192d912480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000014800000052000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000014800000000000000148000000000000000000000000000000000000000000000000148000000000000000000000000000000014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014800000000000000000000000000000000000000005200000000000000000000000000000000000000000000000005200000014800000052 c218 = true := by decide +kernel

private theorem glue218 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (218 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 218 10 10 1023 63 485 77 leftAuts rightAuts specs 0x40000004000200040000006001200554000016186b0071100000408720008000000419000001000000010120055d0020041902000300010081800000000000000020800000800020001563eafb79f00000001000000000000012200020009120eaf37ff000a5f5bfbdfbf0008449d60b96000003080000ef900075226af279b000a1d40180000000000e00000000009562eaf239b000b03407feeff0005422eaf36df0000000000019820000040102141220004000470a600007f00020000060860008440920d9a71800010000006006004000480a600007f00040000800010060000c4e400007e00000000100010040008e4e400007f40004c4e600007f1b00063431000080c47ac70e95ff01000000006200c4ef7bc70e01fce4ed7bc70e15ff3d21ac78fffe00c47f7bc70e95ffa4e85b870e95ff 0x3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000000000000001480000000000000000000000052000000000000000000000000040000000000000000000000000000000000000000000000001480000000000000000000000000000000000000000000000000000000005200000000000000052000000000000000000000000000000000000000000000000000000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000014800000000192d912480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000014800000052000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000014800000000000000148000000000000000000000000000000000000000000000000148000000000000000000000000000000014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014800000000000000000000000000000000000000005200000000000000000000000000000000000000000000000005200000014800000052 c218 autL_ok autG_ok specs_ok checked218 r hm hw

private def c234 : List Nat := [
0x9a9d87600099c09024009b50741c009b50a428009b480200009a9db76c009aa62988009ba6a96a5a0026e81a060026d1f87e0026d20481002670040100267310c40026d99e670026e816050026a75dd7,
0x419060026d3b0ec0026d210840026d3b4ed0026d4250900267018060026d218860026d208820026731cc70026d415050026d421080026d1fc7f0026d3b8ee0026e9aa5795c009b485214009a9d976400,
0x320009a26d3bcef0026b9a0db36c009ac6318c009b26e8126e0026c9a9d6758009a6559540099c0701c0099cc6318009aa6c769da00267956550026d20c830026700c0300267010040026a99a660026d,
0x79c767f4957c978331fd0008427170960009a6670dc360140689256002699a26707c200dc36014068925a0025996a59002569ae6d96659002569b66b962560025695e560025599e6995a560026b99cc8,
0x8320cc01564c6018de17863711cc0d0df89e5500267004025cd6c206570025999e699a0060de5b0083389e5608c9d002679b6599a66b9a05f1790696cc4410c69340600402274ed25e565e8ee34e4e,
0x9ae5b31104208837a26f0026d966679ae689a65b008320cc01564c631104810df079cc188dc86d05789e320a6a0025999e6b9a26996c020c833005593180688422372277103481000966679a6689ae5b,
0x1003b585d072d5e330d6002679a023015456a4110c5466a40099e6d9a6599ac6296cc44124d1d905008fb1e0d67f171249f21c06e781fc002699a1063b0220865795a710026b318db50e700026d9a659,
0x1d8009b6689ae5999e6996c020c8330055931a6a17dcc370da884315181186c3441423954629bc06014c4411617401019d4779430962245b50826d703ec00966679ae690d25b008320cc01564c601a55,
0x21091361e87c8561b96374040360009a66c0dc3610c42916461585a7664a6f055759bb3fc560026999e5996c01008330c83d1003b585d073d60331600026b310d834a4e360001404f7684f0006819dcd,
0x37c370d80c3601710c4215a45918d230a4d890d508143918009a4320dc3658d640ec1957817002679a26d9a66b31106410019c4020ca2107a7086d057885e02d440b1463bc2337c370301305e575c485,
0x9165a274102f9a53b97b6885914452925d4188667a1e525c590026b9a6689c5060dc36004c495d4321484081e8890c89140099e6d9a66b9a0c44190400671008328841e9c21b415e21780b5102c51823,
0x9a66b9a2714183702c01310020c9048841c37c2307a7086d444142d7885e918bb1641330d4392820699a716cc3002679b6699a26b2ecc44190400671008328841e9c21b415e21780b5102d3bc2337c1c,
0x4180c02c0100944871059c006958105916210c420fc4070e250bd8c8854c41c2a7cdeb5b59b1fc66111e4660f066c009a01c0b58c6300099e699a271418370d80100a5750d07082216281c9c00099e6d,
0x72575210736e1b3a8da788c3002699ae679a0370d80230d9b378c989c1c08d8a66c009a66b9a26d30d060dc36311c23746066cea074da629e23a59b002679a26b9a4370d8c3311c232060188dd19271,
0xe835004c416dbe660da0e61c5580516c009a6689ac3a0d460321bd870da16c009a66b9a0c40d83766c330d598374c830e1c0759b0026b709be17998002679a66d9a26b9c5060dc36004c40098a958e9,
0x40262a2406c1c04e57520eb04c009ae679a0de3258a89c1c1640099e699a26b004c400823084dd07e21878390e00670a27378bb002689ae69004c40d43a16c21375be660da0e61b16c009a26b9a667,
0x19062731a7002679ae689a45b2ec0c02c0131002165c219062180c87310704c1d080228714550d05018105b5645883f101c08942f51a46110456314c64c2a630006fd5b198cb7adef23a46002679a26d,
0x73c69729e6430be002679a66b9a0013100216d8c0e434564c66f45f369cc86cdc630009a6679a05b2ec0b004026303856405018105884b6981c079450b58662c206300099e680040288627089a60026b,
0x50c9d0403058623101440026d99e6b9a6680300b004c40098c0c9040ce559a95917cda0140631810731a7584dc9be2186c233bd050d0d658cbe890ee7a17b210975b5e5199ca7910c25c009a5081216e,
0x428009a6689ad4425e710dc36004c49c03586d98074dd30e70002679a6685109766e710dc360300100a21070230798a9c1840c01088d6110270002679a66825d9b9c40c02c01008320ce2107a1b51028,
0x5127041e57018c64281308cdd89dc2378130026b9a667008970dd069c10795c10018c40d9443190a5880530c4066c0c04e250c013002699ae680dc3631198374c38701d30c009a66b0d50a66064189f3,
0x798a3b42107d4885c09419675b07e024009666842a5b55009512199c01d9c0009a26b9a4d9071c2660de0d627510009666896d3f864209c0009666796c05019544280099e699a26b008c425c360dd06,
0x96d51414380e8e906c1c599943ac09002599ae689b66996d0a4fcdd32218548e94156659c824fc00966679ae6842a5b9c0c9708d90253f0801f6293f002679666b9b6689a65b9c0c9708d90210a3a81d,
0x26d9a2679a53f4200901406500e959d6a20009002599a6679a009018054fc360e03a96e1907420089406502350000966699a26d99d3f0da5b5450502617080eb865660207e5b009002599a6689b436,
0xdd560243316d56002699ac37424010e434558c63126a6f556002699ae680dd09004390d1563185f369cc86cdc02400966679a66d9a26b96c090e4344243754405018c6549085a8e9858da711bd17109,
0x6a80040903952540026c931d676c771dc0091e484ba48002679a43855909004021204057a2302952002679a6689acda17d0916cbb00402024385661b370c6730090026b5590931198870c8024009a509,
0x17806371a63687e4150804c055c0885b41151831549d019dc30f9bf1a5cb124680b16f224ef071a72ed477e86a329f7574f224911135757d59f670eb391850a6484a8b92e9a86a5aa152544add516877,
0x9ac3817d0916c0100959319cc371a7558066990804c09414055c0da178c41f8882256d045460c5527406819dc30f9bf6a9fb32890575f5445aa0026999e6b9a26d4245b004020e1593185f730c402556,
0x31947699a77301c371aa7a0ee241c112d5262c310b94651411240009ae679a508424130250516c0100838564055c0c4178c669daa7a09e240855586819dc37943e26d116fd6d7ed5d32890002679a668,
0x591100b80099e6b9a1564245b2ec9004cda3105e708c851daa181a70245f0083f101c0199ca112250295e560065600009830629aa0026999e6b9a0093685f1790916cbb55813004c4008384215901406,
0x2689b5090065750ceb12c009a01b0898a0b8009a6679ae6802556424c41785b17d587406770c3e04c02241c2181a71395d41cc8414da2ec01890ee080227a42e055460a59261c1c05400559090056d,
0x8901d51daa181a7561bd0f8447015e1c40a70625100900026b9a6689b50916cbb55813004c41785f368094149070862180c869d07561d019dc30f82e12c06890151fce97cd87208295c14623c115b558,
0x415077aceb241438781e2400099e6b9a6684245b558c4008bb165c2181a741c01561bd414627acc804c825c08f5b5ed0b80604624075460a4906fe1f328900026899e6b5590916cbb04cc400859708c8,
0x518313ad9520c63549d05856f7b8892ed473bc1c6fd851b0691a8ca0a4f170dcb7dd5d6217512511390cd922544a92b93101402529500099e6b9a66d9a1584245b2ed56004c4008590b9c2188606f5a7,
0x421003fe51944004bd2b91d2f0026c74dd5930523a1d83a0002e0c090cc0001f75e0cc920009b6679a6689ac900e10916c010095931956019a637dcc3701e31108561bd415a778c7e04c055c0885b411,
0x37cc673063370c4561bd07908415a778c7e04c055c0885b41151831549d05842c5bc892ed473bc1c3ac839503e701861b0730ad9c116484bd30249f61bdcb3a2514c0009acc64c12a6ea472f53000269,
0x5183154961741303a1880ac276183e6fd851b0ca3c55d5d511335f516c009a5084010194a52002679ae6818cc4008ee08029921852483e7c5c01b0e8002679a66b9a26d5590916c900e00100959019a6,
0x7943f0f8fb72995080270a224675454203c441e85c15d278ca7edfb002679a66b9a15642413004c40085b2ed58240384215901406319a66f5a7070df078ef415e3731475c07e224dc18c887b96d0456f,
0x7edd042413368010083256405019a608d47319cc3721b0802889145548110c546548009b6679ae689a45b9a85f42401368320cc02564c6730dc86cd64141301556019a608d47955a79bd043106819c76,
0x3b40099e68369564240295a2708e56002679ae689a556424130040216c320ce6a5645f36805018c6731a63702386d47414d6549950c03189146420115c14f5b8f73680099e6b9a6685585b0ce6a17e55,
0x2679a10936a710040250d4807943002679a50936a710045f50ced0150530e1b0c8ed002679a156424020741e89c5f002679a26b424da9c413004c450c05958de3b8300bd47518ed374115c1e85f088,
0x97cd434c538099e1d0e494c940026b99e689b0ef37e4f77a501f5e197e60769d74c65f002679a269350fe808747fe5398ce6991df994782fc4f691a36885314c009b1db758bf2fc00424135c17c3de6a,
0x7a0940026d9a2679a66b50c06424023bc0a5e0c436906318360142387105411e20ca6604d4737c1c9c55600545592620b042985469a884250955b5f35e9f93dc621a067795fd24cfa344f97c5771a4cb,
0x789e519867791c1244405e22302a1c0026899e699b66b3683650c0617c0508e1c414ef37e563b8de3b4c6426714195604c01310020c904581e288c0a57978250115182965d0b7c466796585bdf325462,
0x189057cdeb21a6a045465bc2927df41a1d01022565c0a1115e018004241351d459aa6a002679a26b9a54301a563b8de3b45f31805424da9c5060d95604c013100237c233be1c41494708627cc7e41e58,
0x4300099e689a66c999053e8d0801fe35c7598cfc80e647807b99474691d7765d815cd7000c12e1a46900099e689ae69424da9c5060d956004c4009430140631a5617ced378ee871a60c907708c3190dd,
0x4183655813004c4008060801f36e5a95c7e2148441e21070df078ef62a1b415e2179e891560188c8961475c1e50a06619d45681e4741f910c912656b7c80a1c2235d031059465750c35e4d938fe7f1dc,
0x1008e569ed5f0ce430009a2693b10787509000043166b004c45cc7e211e278c605580036a6b99cc5314003680300c0036804010009ae69424c4558da0d90c0cc3530d98320da002679a2699ad0936a71,
0xd4013bd563ad06874390e02307032628de3210920c82310df525aa431570355a7407170de913a2602d645f11030c000fc405695a0026b9a4c500c350e4323206018883418820f844701cb1c470705ef,
0x62983378355e149430c30c5aa6fd570355a741621c64870c8713a2602d645f088239107bccb9c63b8f0b62d4a6839aa0013c8ba402c271000da00c0403c0a5897b57978439780026d9ae689a40436803,
0xd03556438708596a8009ae68010c59a4ef5590600462181aa08957565c40d5aa002689a423070320e438629570026d9a26b9a4da010c500cc818062004ef558eb4190920c823102337c1c874320e438,
0x8ae2a4622b002148361529a140025900cc596d54321c22107e55569271f0195d17e9105a400964049a26996cef0710755d730810685d570026b9a0c59b669010ef08c1c31001558eb209066a9e341183,
0x1f8847085c5a40e035535ed415a041100915c8190a61a53442744657c0998ad35979f74d0a43c2206841a0a95d6c5144557f4ce4a92e4916099000048520c845152917f2cd338ba494c8a40025996e1a,
0x26800c070042007d4226400964039a668070236aa5b6c49901e185083608217860009a4350e9846c400966699a26b36803314046a95796e5c974ef08cdf071590d837419540b984628595ccc83b820,
0x41a04879b1218009acc5311567ac7f2186078c860026b9a26d314c43acdb559e21fc650025900e690126801e5b864390de175641f6c5aa002680102008948264009666900c0101e5b266170d83755007,
0x1a8003166b966689b618218e93641b5225b51060321e26a9480026d9ae680100331669364e978d08511be0d14400003208835a9aa0000400465521480026b9a2693140486007265aa195483b0dc08486,
0x41c8278c62374643ac6a7bc8e5f218741621ba48218962580099cc59ae689a438364c6072046f4350143f101c08946b091ca64c448600099e6b3180572df71109272975328860026b190701a9cb72844,
0x9ae6800c04072273783841cdd190d9015d058871041c313a2809a2543c8628ca28fc860026b9a0dd8c23a4f0a1904860026999e6d9ae683140400cd9318e978883015aa07106811bd0d0355e227379a6,
0x381070de9139108a15c59026094cb8948643e0845d168c23a8d93c4e11a0ae41824b1604b891d2c4b6444b400314da2e0b974a442f0b80020881d3c820003166b188646f43f439c07e0710840099e69,
0x6c0e0400f91a718a63b8c53e2ae406dd1c8a40099e6d9a66b9a0c53680400c1c364c63a5e241a046f4340d627378056a9a60e107209e3188dd1900120d78259ed2388f7bc7072df7111ca085d058871,
0x8f0a62d9b58a400012679b4c59ae689a4da00cd93181c3a5e241a046f435209e3190056a8346987072c44728eb6488389cde4b5071886a7b49a7a4e11c5c11003f658240c08f79d0e7b0292383837401,
0x12679b4c59ae689a403365483181c3a5e241a046f435209e3190056a8346987072c44728eb6488389cde4b5071886a7b49a7a4e11c5c11003f659e706c018a54c3d03043829238383757902a469c63b,
0x2679b66900e6b9a0c5368045212d070d9318e978906811bd0d03589cde015aa6983841c8278c62190833ac701a9cb7b4442688f729927a471385c179c3f1010e659ec0c0248a40d33d5b52c0a56c00,
0x14e93641c788eb2090620daa78e046f464188340d5a689d070e0de56def239ed5f012861c30f84e7295c32a18000c59a66b9a00400c1c364c6811bd0d03589cde698dd190711adc172a181100a57a18,
0x2b8b76e6133d0ae0026d9a26901106208eb64c2a8cd2048a2e8b5b92b9930023d8ce33000048ce352ce33000b12da3a8a40099e6b9a4120e0c60143e139ca570ca56c0099e6d012699a26b31403520c6,
0x3140400c3419062319eb419cc0e10a004dd1658a0b883208eb015ed5f0120455b701861c46b395c1728401115e02a250c02f898ae7e1e71fc2f000042088d64cef2ba3d8fe352ccae00004481228ba38,
0x8ee295880099e689acc500c04189ef1c0c67ac83208dd01412046260c225129890ace47b10f2ba298ee3e4f0b48d02b0023d9053c2b8001fc9a7a49a0026d9a269418eb70186384e1002679b6689ae69,
0x69c2b002679b6689ae69314043680318948319eb20d06208eb37464860056c583730340e10a0b98a164010bc8e23def1c1cb111ca61c293843f139d0588710380f2682b041f75915c440cb7a6712b887,
0x3166b1f8852116a78cc42140099c039acc59a26d9a548318055887e214843b1075a8c4788eb4198d69c3558800316689b66b9a4623746486148319eb3ad060adb160d62730343103842962002690c833,
0x457e8f63f4911b2ce0e2a23a9093624d108de20050f68b2360a88f0026b00cc74ee298ea3b28d245f97e002679ae59316689b6695200558885860c63105c1765b7aceb419830d035429cc0e1a700003,
0xf961741ca920ca249766a80099e599b6689a66b314da00c040d10a0e035418c63ae5b86422650df730c7378056a87f20c822148e23df01cdc30fc3e585d0729850381003e481a42921dcb1259e888e4,
0xe5b69d6286148318053ac824188360c340d50a8648f7b97c0461a0f955700ce23c009666b9a2690e022650df7325b729851a42972e1a1261a002699acc5010030d5cc31c347c23d8fc732cdc39043f,
0x315eb7ac0000d555540099c0501400012218840000d64590009b6683aceb002690e83a000c56f5bd000c57a9ea000c5775dd000045dd77000045755d002690d8360000460180002679ae599a26d9a4c5,
0xd7b5ec009a01d074009b6694110400268080200026d9a0e93a400315c87200000d6a5a8009a26d3a8ea002690c8320026b9a0d9364009b20581400012388e00000e2f8bc009b1d775c009a4390e400,
0x26b9a0dd37400011715c400315e378c0000d81604009ae6837cdf000da03c0f000038ee3b000da0340d0026b1705c0026b310c40000460982000c5711c40026b190640026b18461000da0380e00004,
0x9b1d8760009a01f07c0000d4f53c009ac60180009a50741c0000d5f57c00368bc2f000315c57140000e1986400315f07c0009b206818009a4330cc00011735cc009ae68378de000c5725c9000c5719c6,
0x11725c8009a02308c009ac62188009a4340d000315be6f800315d374c009acc731c0001159564009a4370dc009a5054140000e328c8000116158400315ee7b8009a508420009a0ee3b8009b1d976400,
0x2689acdc9a00000c0489e270026b1745d000045314c000030115e578009a01c070009a506418009a022088009a0ec3b0000123f8fc0000d42508000117a5e8009665b964000121e878009a01e07800,
0x7c0887b97c33955000030124800c0000da66980001059164003160431400315e278800010038fa3e00003892240000355154002690e0380026b31a6b000c571dc7000035f17c000048b62d002690d435,
0x966186f43442a190e1083b820650df08d550fc3e585d0729858680e03c1000c6c1a4290448772d7c12488679f0390725fa317d63f2d0b346c93441b65d6202a0143da2c8d82a23c00965bd0d15570073,
0x9482c3da6e4ee388e8a32dca86b4a3001088f63f2d0b346e056c2061e8a09ba6e001c216459000330d5bd8680069d489ae59429bd23c3523c000d8374290a00148015622166b23deb18e6831da77887f,
0x9ac697a8871b005221f01c9f5948935d4ca82e3d8fcb446e058187a3f5dd24c009a08f00548015622153b8e23a2a1b382ca982c009a0ef69d62421e30e08f00548014858626b5f4887c0727d51058e20,
0x406c1a5ea72c87124a3046220c42c88c937b8ca5295d5d4293c60b444fd8e136601294a24282c0086148015f58be30298a26b0fd000b42ce407d40058948015f082e3d8fe412ce0b001a75890878d48,
0x3bc0128d611004888d5e02840001cc1b1ca18e680d00f88c40740933b80342dcb578cc28c006218b38c930016269d489ae1a23cbb6f43416438698df730639a0ef421e3004052143f0f961741ca0380f,
0x16269de31cdf0221ee520052257d33811048319a0ef23c01216185e94d260f50a9993b9b27d63c8c63b2d9b20008f0054801562216388f93a4de29909b2299b20018b6642d664000e034698df73268,
0x11e48daf8d4a1284000e08f00548421a7589e3220052257d0462204a188f11e7d5233e22e6be352862e00218520058be3c298a26b23c00063420ee0c1f9260b67d5238e2404e8980023c8c63b2d8b6,
0x869bd0d1622ec590e1a68620b700ef37dcc1b1f110031421e31cdf0221ee225ca9a00101485121cb5780a5f412044ce88845435b23309862d990aa2e8e13a284f890a4048cb58be2e000a18be318a4a1,
0x760b91e9d742c0072d5e330cc0016269d489ae1a23cbb6f43416438698df730639a0ef421e3006180160b7006c1cdca7c5f022089100318b9617400f24d7d0801161a220b4e31159c1000023d489ada7,
0x330498883100c0e049ee225783ae180f9ca614ca0a55d5d511248fd8e23e4da29600920006c38dca6183e38c00869bd0d0bb1643869831120df73188300296154a0f90b329c094473765d3754bc14a43,
0x475828ee2981879814af4e939849390007a1f079804790023b604b48ec008f9828a5820011d46e304740023d489ada7869bd0d1622ec590e1a64204020c0578c885f01137dcc9a001214ef2357a18df9,
0x730636f4057b97c045aa6a80023d489ada7869bd0d1622ec590e1a63bc4020d783acdf730639a10878c0101485860882352f225ee5f17a7e4120440e00ccc126220c595249c028c6c38df67286f9450b,
0xc878393b8e23a2dca22a1ad6ac2c2a5b36cc00421e337cef0e26b869cc18c836f4347c07370c3f585d000c871c8cc0400e9a0058f63f490b36a88e9060e044a89091058e209482c3da6e838009ae1a,
0x69c00520059ad62215a76cc360dd06789eb4106370948001a7589489adb34125578a6f6cc005226b69e1a23c0101562216186f4bb0d0590e108699e337cef7326818c403ac835e1397c07370c3f585d0,
0x4811038032ca318d4b32a8ad8e23e2c0ac2d5b783cf322a4283c00964330dc326981c0054820513465ab6b8b229e382c8002043641437662590cc32698df410807a0847cc3d0edc973c731a5e57908a,
0x81964330dc32698df7cc01201784143d0f04171963584185c8915c5f13296300036521050dd98964330c9a608cdf0048120178411e8211737cc059689d9a1a788c310c190644421058e591617402d,
0x5cc000d94841437662590cc326982337c01204805e10483cde18c9d891f3210ec58d91724e6109c86406d0c42c79a235388a2443b02de55c9f239c183897b6688c119745740d18c0052105639c6398e6,
0x414070e838175bd9acdb8798307183001484145c174d97318336c5d00148415be365836101f01c00521050d8375ccc43665942a1901d84264235cc000dc365210520081661049640118e6b185737a084,
0x794120448a22df15e9f91a40e03c031c9cb2543b88dcd0c5906d2323e2388be399053b1a400494b38be2f002388fd3b8e00052081484b48e1362c2106d0a56d0008d23249632000a7484b46d0b400148,
0x8d59420840166b7126863420890690f43c639c70b19011dca1b0e07961f22cca5e96503dca0017360d04964c452080955e8420c508c330c801564054166b71268634208908437c81645c90a07363d4f,
0x415840709931107088de639c65902504991105c11c5c379511229777c4ca2280060cc818062521050adc46f4390e0c45502b001ca419839566f60c0052105200815cd830c9040ce59954c5310017a0df,
0x890de41c010898407221131c3109c81c1f21c5c179d0e714e7640290995f02a238d91f49a2d8f8b12b23f6e0f570400320dd8c2364f636001833214820462180640ad067cc842007e5a8010d8dd0de24,
0x1902b419f34150722842720707c8910d8dd32037890de2007e2116a310010898407221131c31c5e710d917040e0354c5d8f553000521050ac3660cdd22843644373208118860191067cc842007e5a8c4,
0x73c6e1c1e77208b109e5639c6590e63942c1acce045e473a364351249e406b53d29a0a73c0060cc852081188601902b419f3210801f96a0d8dd4158422843644260954c02c0c54184001482058318860,
0x7ccde1f88441d6a310016103373d910f04171964585d002c031c491795f1270ca5dc3c0014820583188601902b419f341cc8210801f96a0dd840cda607178004c40d8dd89022080de41430526230f43b,
0x1d316243105c5095407c3985dc49ad540003c074c50d8378921989cdd310356fa240003c07433316270dcc50003c0783c0003c0741d0003c3a8ea001482048041583190dd188603202b0d83741a24,
0xd8376fa193103700154321540015401405001bd5515400227314ea3a4d9510606f5e2419bd0003c89e245503a0e05c9acdb87954000c589dc46f45c170000f01d0d03589e27000c5891546f9bd18154,
0x3103c0e83c000ea0dc3c0161e0f00031227315546f8c400217014ea194ea00217310c40001d314056f437866170e4db172170015489c1d315bd]

set_option maxRecDepth 2000000 in
private theorem checked234 : checkColumn 8 59186376 234 10 10 1023 63 441 82 leftAuts rightAuts specs 0xc10000054002200000004000000000141000000004200420008000000800f7f000200000000fbb00400000420037f100046187300e11103263060000000000000003889100104104000d422eafb6db000881010040200000000000000053c0080020c0000005028aafa69b00000880000100000010111bc917000a0100000617000ebd6eaf2fdb00000c90000400000d46eaaf321b000f4eeaa02683000ec8260f220b000406c03108000180000000000000600000000c01981080f0e84df018678004000408a600007fc00000a020a61804000ccc2400007f4000000000000004000ca44400007f0280000118818804000440a400003f0220004a1085980ff61042c75e800d4df22e70e95ff1588049010200004157b400e11ff1e81140822900004c733470e95ffe0e850050095ff008133a70e95ff 0x3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658944800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c234 = true := by decide +kernel

private theorem glue234 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (234 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 234 10 10 1023 63 441 82 leftAuts rightAuts specs 0xc10000054002200000004000000000141000000004200420008000000800f7f000200000000fbb00400000420037f100046187300e11103263060000000000000003889100104104000d422eafb6db000881010040200000000000000053c0080020c0000005028aafa69b00000880000100000010111bc917000a0100000617000ebd6eaf2fdb00000c90000400000d46eaaf321b000f4eeaa02683000ec8260f220b000406c03108000180000000000000600000000c01981080f0e84df018678004000408a600007fc00000a020a61804000ccc2400007f4000000000000004000ca44400007f0280000118818804000440a400003f0220004a1085980ff61042c75e800d4df22e70e95ff1588049010200004157b400e11ff1e81140822900004c733470e95ffe0e850050095ff008133a70e95ff 0x3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000658944800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c234 autL_ok autG_ok specs_ok checked234 r hm hw

private def c236 : List Nat := [
0xe01c004490941280044789648c9180089d0f62700089112ca314600112014028001120a394700111c04008001139bf37e00111c9b93700111c92124001139bfb7f00111c9112200111c0100200111c9312600111c90921,
0xa21440044b12624c00449898628c500089711c939270011322393927200225c4724a4940044a8851080044b890514a28008982e45c8008982dc5b800893130c4989001122261622c40022644726c4d80044909813000447,
0x600c0044909e13c0044909a1340044c1762ec00449898618c300089623c4780089009012000899124c598b001120130260011201502a0011305d0ba00111c030060011322415f2be0022444b2945280044700a01400449,
0x8991209b9882bce06298004a8954b3452001120120260561282605145f1440008b10ebca280008991222595e28ef7e27800899120120264a2b64af43d00111e2613526a002260b8170002258901200022444b29052000447,
0x26ee6c0004d0c01914345900112c9194730c4d5c0c580001582ba888ae0022444b2c452d8dbdf11f158002dc0491516ec4f19113c00448896588a594789ec6c47c4f00112225962296c618d8c48aa0016e2dd8a515000449,
0x4e91580044989912225962296e6cc43ef8ac2ec5d02404c94439c540dcb88452dd190c612a8742bef7c1580500c76cf09053be0e8a7aca130b203e0824e8b80b4c5a00112224c4b8991441214b7361255392411e521efb88,
0x12226decc5b000cd19a9cb736000d01a137889d138005c0960b4c5a00112225c4989911c120262c452d28b9b311159efbef27057c5d0bb0e81cd2ac545ba1b8642e263022a2d1e520a774a7aca130b203e0824d4b8024169,
0x2c476c029da28eb258c8988c4002260b417abce3080089112cb114b3766f2184600001a035bdc14c28967c5f001122248240561242804f46b17800448048098159db3c200e2e80088f1262615f3124e0c393670d1700044b,
0xf4ecd81bf50ec3483ead3634a285218e6101f40044989911cb118c2764e0c495f71f1900044b88f132248928c518d648987dcc649c1892be4ecc638f8c4002259452425189114724676a3180089112ca292128c4884902b,
0x122ab02912228c2f05ab952c2c34a49db75d191f73d47602742302e55e1603e8850d41e1313e27661b83aab75aa26c51b0e6403483e80089112e23c49898630b113b71e020273957601185e0b52c2c34a484d52c165d7879,
0x1782d4c6162276e3c0409254e139ca96161a5241400775d191f70b728c4883e86c0e82396dada4c435c68875074c71902e913ab54ab0a33d0adc8510d3d61f40044889711e24c4c3184ecb138f010004492a709a138039fa,
0x50c34a49db70e1f4548a755e1602bc657a8ec02302c05c7aa333e20d4a582cbaf0f2ecd8190c1a47b18481325a26d03b0831c1f40007a0f6b55d98758cc002260b716a2f03607411cae96d0758ca00223c4989912225891,
0x7a4ec1e988e8d6002238010107ea3500089111c1502500c7e9080010227a6348008900a81402554e8e026468000a795884a8ce00223c4989912e244647dc5885a98c1784eca3091244249d738f54e0040400709c135ca961,
0x4ae182638f2c4c6c1212126a61d82c68294044091e93d41182103a4641555009b156c622aa9e190c642c057152e4d280598d71b0811030d01ad3b8875e2ee43c95a7b91b40044889624ca4bdf73aef43cc6c00112c4b895,
0x112224c4c8966204992509a138031fa2424d4a4b9204a8bcc3b05244165de82a2951a82d09712a5898db19313155e9c6d1361acf3aa07b81082b3b853c8d0aac6e0011262444c89625c4993712a494031fa0051a8a4b92,
0x7b87a4aa83a4851bc004488931322585924a134270063f4485de9497240a8a502526a00a3505a31024c4b89545e61c2630555848a3738f31216d8da320747a4089e70708dc2b29e41c8d04e8106387a86b955800f7035c6e,
0x640346000680d6fd43fa8c51622e383b876e56a3780008c0e921c7000112224c4c8966204992509a138031fa2424d44b8956362dd829223180902cbbd292e481514a04a00a3505a53c8384e8106387a86b82d8007a035811,
0x9c1363505929201a371fa72408ca282400409637b8f098e1d4d9228de0022444c89312c2cc6e28aef42714909a494033922945841295c0b46204989712a6258d98c16eab18285b2451bdc38570aca804d8ab556c2c57991,
0x8931322444b09a094a492570e4884a9881264d988c6412e584a53261561691e0470061385a3052427e8252ac0a4e4d880c428a77c2c8ba0501ad41105210999368870eaf657ac60826694e033269e6723700089312225925,
0x540944b8957a4ec1d00748e200223c498991222584d04a52492b872446204993612a165518a962013801b11168c14909fa09425ca52ac2700102d23c08e149c980f4186441523b8e0179c7c551460ea373d27601b14d800,
0x5448e44c8424a61ad622bf152a6c0044789313225c4804a24c4a8978d0134a4ba1106495c392226c621f2879054011889380061385a3052427e82538f2945842d059536a0951a3b5b62203c0a9084fd52f16753600225c48,
0x28a484ef1e30231cc0044989912c9b12231104e0b9a682e0022444b28a4849294929a4a4efc720011262644889711c1509312a25e3404d04a52492b87008488c41366224e00184e168c14909fa094e3ca2be57421e441a9b,
0x89711d4d82a1262544bc6809a094a492570e0109118826cc449c00309c2d1829213f4129c7c642940a0b0aa24728404c8420868ee393188aa32239b192620388389815229d8ea0c80cc98ca8d00fe1c9e3b1731f1d00044b,
0x88e0a84989512f1a026825292495c38042446209b31127000c270b460a484fd04a71e514a50285371d02d059478a8d1d8471520e9882ac3bf1546205220a28e383930bc03c8420c764998c88750f31b96f47400112626448,
0x871ca39b188aa4c46431980c26054c607a8c760b9998e200224c4c89112e23c7405424c4a8978d01341294924ae1c021223104d9889380061385a3052427e82538f294118214714741482caac5462a6388008931322444b,
0xd823929ba000112e244710980944b8957a4f503607411c94e3a00089112623c4c89624c4a8978d0134c404e0545281416104a494a4b870084889b0036224e05a46460a484fd04a71f1d1e93a00e81ce38a3b0b2a891ca10,
0x22035ae38ee0022589312efbd1cc7600112e24c4c0ac15c2c04c31024c4b8740e6f745231855663e0b9a13406f19f41700112c498977ca8e5d046e58894c35c750001dc3ca988dc0003d87a588a6c003d87b41ed1c800,
0xac81d0700f8ea0022644889312c9289312a25e3404d09c090a48253105898d8b48e261d829213b600d0804c2940a0b089815229d588580ae159590998e91d63b0740e705dee8a4262c62398c808694023c77770ecc45417,
0x5301aa3c80089313225897126256341886362e85a471098138a53ef7b0f483d86e5a21a041adf8f0002238030088395880f01ce463995408692a3980088f126259251262544bc6809a13801a100091c4262b2252291ee855,
0x82eab029310189154129db0068409c02a0505843a0738eb1cc2b19164c2adec86e8c104e3cc7a8acb783ac7a00112224c4c89625c498958d06218d8ba1691c4c394a2c21a94b083590700e0b4f8606da3d0008982e85a2df,
0x8911262644b12a24c4bc683105898d8b48e261d8284d048494a49217061382614a82eab0294756203123d4788f40004d0995651d4004478931322444b1262544bc6809a090929493105898d8b48e261d829217061382614a,
0x55814a3ac7a7cb1cdd046e4c494c3586857f1b80044789112e264491271c4c389512f1a0c447a7ca5898d8b460a13412125292485c184e09852a0baac0a51d58845504a76c01a102700a8143d88eca6c2c0a38e6aca39800,
0x621155f282a2c4c6c9c46e0b2e401214924a0945a30524276c1406a8e6ebd6026021610ca69de3be0363d0000d61a15fc730011262644889624c4a8978d013412125292620b131b1691c4c3b05242e0c2604e05452812c17,
0x89112ca482504905c353a01262544bc688dc1642d1882c4c6c5a47130ec145d04c09a138a51618f4260548a7562c982bc740d6fadee0d0114c1130bb32dd1e8002524a622a0b80089111e24c4c896254498978d062238987,
0x2b4f6c54b101886457ac7b00112224c4c89624c4a8978d11b82c85a3105898d8b48e261d828240981342714a04a525d04170d51e84d0995ac1ac342be14eac42b8568f022c453dd76e990ad47a000ec9d98478f000224c4c,
0x8ec1ec3d07f13426529a645181a023855520149c980f4191edd92ec1a91f63f430432d607e47a00112c498953a2704e633c8fc000da99d36ed2e3e800893130c441334a690e0b3242e6723e00089625c498956361d443bb7,
0x89625c49bef294131ec07b0f4ee023a8c0ab1d8c392529215dc9c780351ed04c7b00111e24c4c89112c4989512f1a2370590b4090a492504a620b131b1691c4c3b0524276c0180409ae0c5d138098138a51617cb1e9ec3d2,
0x7701d84406b8ee9657025b2d29640004c05452823c7f0ae159dcbdd2b5200002b14985563f80089312e23c4c05425c498958d06218d9387211c42604d09c529f7bd87a51d8370720f61e9dc47b562930aac7b00112226449,
0x112c260970a415d562b114f20c004488931322592112e24c4ac683105898d8ba1691c42684e0540a0b089a133202413af5ac2164000089112ca4c8104824d2c86b8ad208003b377022a408004b22283d2e27661ad2c800,
0x2660022444989711e2602a12e24c4ac683105898d9387205282747109a0909294970720c129db0060105d0b40980a0b0bd490411dd939311403c0d20c412159dbbdd086100559f064c050c89df63253c54b187b83223b81a,
0x156f64374600f713e09bf03483520c1d2370d564100089112625c4789806815097126256341882c4c6c9c39029413a3884d048494a4b83906094ed8041742d0260282c320823bb272622807933418f702b191110f65930ab,
0x12f1a02747109a090929493105898d8b430ec1490b83906094ed803008130151618dc1682cc7a8f61d039c80034261882ac266ebdd808a08eece412b14985509980089312e2607312e24cc40952c4c6c5a18709c158c8b26,
0x12a5898d8b41101ae3bc561901d83c3185a62922b0008931322444b0b21682682424a524c409312e254b131b168c1490b8309c29c55b10558f75ecac88aa2684407a8ecf715fc601471f24100088f1322444b89252849895,
0x12a5898d8b460ac644c47b83704e300e55d1074a246e00112e24c4c31024c4b8956362d182b19130139f7bd85f85123dc1d83704c72c7a000694e09a468f1ec0044b12625c450797df200004767b82280d0008971304b893,
0x31024c4b8952c4c6c5a305242090ef84e63226054bdd8ac0684c95a7291ea372e54cc416370008931322444b2c425d93125292620498956362d18292104877c3ac6e5f6b4c6a1690d4ba12b1058dc00225c4989862049897,
0x2711c426024292494128b430ec14909db0085282704d70720c9984672603d0603a3be109284700aa00c150282c2ec1d908310f2099346e8aa645562092511b8004498991222580329249426b9301eec841887904ee42c85a,
0x152f6e2b01a5d02646a0d05f71fa3dc3082707472c820011262644b2c425d93093310f944ab1b168c14272ac412a3c4c0a92501fc4429b8fd15565ae81330c06847b3a70764100089112625c4789825c498958d0620b131b,
0x12e254b131b168c1490b8309d15841c829040022644b24225c498956362e85a1255b41b036bd88ecbb04d0991a91fa3ea196b085c7a4560011262644b2c425d93093310f942c85a12ac6c5a30524213a400759046458c898,
0x4a5898d8b460a484ed94a09c135c1c83266119c9c6e210f949c04c00803d060424a01642d03a3bf1c02a8030540a0b0b268f42a635c5690421e4100089624c4bb105586463d00089112e24c4c126621f285a09a09092949,
0x116948840008931322598830ec1490c7c342681b53531c86719db443831f0004488991262589312a25e340590b452827471906130c398805458635c5610f201edc6b00111e2444b89912449c7130e2544bc68310090a4925,
0x3d04293026110f2080044889313225c4712e24c4ac683105898d8b42700923884c30e1342714a04a494a4b0524276dc180400720c99c7008c1082ab934a003d0646e210f96410a7156c415647a8aa312358a38f8f61ec86c,
0xfe4293048200111e2444989912c4b89312b1a0c41626365841214924a094841223b6484a50b4156c386a0a76323104e8280544e0f28ba8e21323e3d28e8f503a0429049763a00010022443af78f800225c4805409492949,
0x2924941290824476c9094a1682ad870d414ec646245509d1c4262ac13a0a0151383ca2e8c38570ac6463a45b7ba234460725d9208363d25f01fe4100089912225824292494ed92112e24c4a9626362d1efa530ea1096f1e8,
0x126254b131b168c386a0ba8d6b697606d8d60022644b12e24c4a9626362d1870d46323100302424b20041ad05902343fc7e5dabe2184107407386d0422ce8b92f10a8d600223c4889313225897126256341882c4c6cb0824,
0x24a094841223b6484a50b4156c386a09d594b403daed19a138262ac3240a0151383ca0080348241c040f545509a4ccf4a4c8fe0442021076e168cc3dc7fc28c9980008459d2f1330011305d0b45b4bb035c6e00113225897,
0x8d0620b131b2c2090a492504a420911db2425285a0ab61c35053b191882741402a270796389878d6b2a37480106b403d87f5f04cc3510a4a679c2113300111e2444b8931304989512f1a0c416214ec663898763658412149,
0x4a017a2b00089311e26448896524929082440941402a12e24c4ac683105898d9383ca13a3884c04876c01006904838081ea14ec662a84d2947a4089e742010c2d05976f1fc2f3dc4104aa3580088f12224c4c89625c49895,
0x89112c90925292e4dd91030e4f8a4200089311e264488964cca49252104881282805425c498958d0620b131b27079427471098090ed80200d209070103d411c4e8ab14e134a5480106b416407b0e51ac211e88db20deec70,
0x86f0dc0044988f1322444b2924948412204a0a015097126256341882c4c6c9c1e509d1c4260243b60080348241c040f504729429d560ab2422d02696126715a420528daa81ce9e74201783586808416945ad08d620636800,
0x89009412800893116228008962544a8008982f05e0008930e21c00088e0240480088e00400800893130c618c0011222244400111e2613b276002240230460022589412800224440880002248490920022444c2b857000448,
0x1682d00044c16c2d8004498831040044b242484004478984e22380089112ca494900111c0200400111e2613a274002264482c05800044786d0d80044788710c0044b8750e8004480560ac00448898578af00088f0fe1f800,
0x11321dc3b0011309b93700112a1cc39001122261612c2002240290520022592424800226b7f6fe002259222440022484e09c0022444c2ba5740044b1242480044804e09c0044c16a2d40044b24c4980044909612c0044c,
0x528bb4c944a0012112eaec0f7210000740dd2117b1939080022544688c0022644930f1300044b28f12c00449898620c4000896244488008921402800089b0f21e00089adf9bf0008962584b00089625c4b80089112ca594b,
0xa45351946d0002563884c12f1b5e914924a420910250500a849c683105898dc473ca138121db00401a4120e0207a8239612425285a0ab61c35053b19188ab04e8ba898136424808941d1d82ca0c64254a44a0009748487b,
0x8db1f23a3d20a41cc4308b540baa422973311b40014924a420910250500a84b89312b1a0c416263711cf284e8e2130121db00401a4120e0207a8238a7633154a52ac13a4845a04d2c31b5e944a7c516c3606a0aaec13aad6,
0x2c4c6c5a3e20d41b236ab10ae1602682a760a58240470b2e52409049080001214924a094841223b60089082805425c498958d0620b131b88e794030ba1691c42644c09a138a516114e2ad8caac61c3106a48241c040f5047,
0x4212080047112e5282609312b1a02746d5621582b85804852492825210488ed9213105898d8b409a585f13d80d9210358688f021e2db188aa3217dc8400024c4a8978d0138a5471098f60b08242924941290824476c90988,
0x18028f5209322c6454c4a8f11f04385977294021987000484499490e440c473df5749483ac4a0005263c087900ee63a47c000f71ed95a8e80001282805425c4998812a5898dc473ca0182684e24a524240473d320408859,
0x562584498956362d0a492504a76c90b0b0040a0154473ca019c980c0147a9049910b8c6454c7c0e440d5d2520eb1f00008812e528272b10b05844998812a5898d8b4048524928253b6485858020500aa239e500c13641393,
0x168090a492504a76c90b0b0040a0154473ca01826b9376002a252091526458cc4a00025ca504e5621601282805424cc40952c4c6e239e500c090269251101fcc3bef5181ea3e04808e7a5dc0110b28423e0000f42204b94a,
0x420ebc2cc7c0011c42609312a25e3404d310138a502524a524b10246362d0841223b648636ab10b015c2b4848f8f4a25047904e503d9047bf128000958e21304b8938d04209146d294139588570ad2123e3d22c2620b131b,
0x540109138f62311e4200008e11a3884c055129d744c1262544bc6809a6202714a050584129252927aa3e00188f1a8edb1b622fb8c348328a0b03e87a4c41d1ea09d616ac42c191493208003ae09a139c79e53d20180911e,
0x8da00623c6a3b6c6d88bee30d20ca287d0f4ec0392eb1aec704eb0b563194c88a9559208004710980aa253ae90824c4a8978d01342714a0500949294971e794010063f520dd83932411b40044a8e21322609312a25e34188,
0x8920004b89312ac6c9d991196ab104b1c25a61c000971262558d8b5178c443906c11cf7d6d2db0ea35c68b1c13ac2d58c6556e2a451aac6406448400090912a3884c89824c4a8978d0134c404e054528b082524a525d7482,
0x61cc71ee8d21ae15907140038b84f544905a704e02506f0694a000012e24cc40956362d43f84e616ac4c3947574adc548a3136fdd900d27ee0004b8933102558d8b5892704d234a8206d8a380012e24c4ab1b16b0320d1b5,
0x8d520c040b59041fc4444c050584843b210e228419404d69981c03a4a01682cbb808092c2b474152ab1f6ac83222ad85940000134a484e3111302607f28a421d908311421c92b9312e24c4ab1b16a2f09db110eafdc5589d,
0x1266204ab1b16b1220641a892674ce1cc6dc3460cbe31524e0000b53826963dc1015e6718736e1a51200009312eb1532bdf0d099d6394c89a0024214924a0941544a8e21304b89312b1a0c431b276e3c009db28a5282704d,
0x28a50226c5614e2ac4eaac61c34a35c7e820671a23431f83d87235f8d6000263b210e1d5ee8550aca263580029249426b9328a13a3500812e24cc40956362d49d888616ac4c385876cf6816a50270825481118ac0003d097,
0x24a135c98023b65143f8883101384b9200e49bc169e84a04282d2618ec20c3aa904d855585ab13225ad7e16b0012083fc848951c42644c1262544bc6809a6202702a2940a0b082524a5258db112762f05ab8f0031a8edc83,
0x8fc002389491262544bc6809a5282712504a0a01548488e7940344a098e3c011fa906e4c111e98e0155dc988169130ed94560b190b082d0809412585a0b31d054b19558310c8b1864c26c4ebdd28000137a6c08115800149,
0x3ca01a2504c71e008fd483726088f4c700aa0e8c40b489876ca2b058c92083f8882c21e8b5bb210e1d5dcc562807a8080124201682ca0d8fcc2c998a9034ae9ed8af8f70320d9b62d600049897632ab0c89330002ac4ebdd,
0xab2140004d0b4165db4818d60024107f90912a3884c1262544bc6809a6202702a2940a0129252931ae23c6471e794010063f520dc98223d20e8b5bef4cc480b58008e25244989512f1a02694a09c4941282805521235c47,
0x3d41fe2604d3101384989712a840058123b67e8f295c28a0b241c4760a7918d90822204c9da5f0e72142c05676720524c7e0b8c2d039877eef7df686a25af45652c6148fdc0008a0eafddfb8000984944ba0e8ce0723f207,
0x7a0a3508073264048f201390a1602b4818b617155c850000941402a908f462547109824c4a8978d01342714a2c2494a4c821105ac230473d51ad083f7016048ed9e5058791389117ee000040063caf440014909822235925,
0x12b11d8d93b907131889ea0500a9e886890ae4dd901c10e8382b47e61661d7daf91a52140016124a13826c6a30c528a482500276ca2be20d07a88c84c12ef603506c1266204ac476364ee41c4c6220a0153d108c0b235a5f,
0x12f1a02714a8e2131fbbd890912a2604d3100a8b082524a52400c478d476d8db1130d20ca2be20d81aa4287d760f514b02c13a16924b0b5626443e80009c528260977b05849284d8d4618a482500276ca2be20d41b049988,
0x2951c4263f77b00941402a908f462544c09a620b09252927a83eb8f3ca4ec0101263676cfd1e74202d0a2c830b4c15f106c0d51f035c6b76611a380870ab16decbb963055cc73fd8f80001502804b1f1d80468f800049895,
0x5a11f0000977b0f883647e7731d185ab115261dfa9870011f02389312a25e3404e2951c4263f77b00941402a908f462504d3105849294971f1b49d80263676cfd0b428b20df106c0d6ec843c802805000009312a25e3404e,
0x8e82ac54ab17eab3cc88a464d1549db8f7ee0004992529225c4a8252c20a0a502a8d0138c404d8e3130264847a2fddec47c08e50000c478d476d8898690651416b937c49403605a0b2ec1d906b0d021c451870ad19c538ab,
0x7fc3351540c6a05e5c680012625cdb19c8368a8bd22a00025ddcc741531f958b2626661c00125292484a29db8e20009d96271f2100009712a24c262a7292135280590b412e3e1257244980413a3109c01b2430aaf6547bb9,
0x4815925b8d000130259498f84944b895126a9c26b92011211d908a0d4e4c100033d2f441a3f74a01642d1e80651c4109262746222618660a61c2a85648682126c6771a0da2e8a71562740ca5e004ab18cb0e78f180cc129,
0x6018c438d04657c229db636ee40100a2c41542b24349a0d4191ec71a000259498f84944b8951261315384d72400e3886a7642283588310ee4c101260104e8c444c7a27a41a0324a01682cbf70ff2118db8d168c151a987,
0x188c60a005a0b28a8a000012e12ca4c7c24a2544984c54e135c912656202127a0b29a4bd59140001190af84b2931f09289712a24c262a709ae4893008310e400d14e4540004b8951261315384d292ec84392572612e3e392,
0x4ccc6051abe8946da0dc303821f40018812625e36c1b4226f225000382691aac6d00025c4a893098a9cc4146898c445a30528a4841304b2931f09284d724020afb8f8c8e4c1000624c1542b24349aac41795514e7798c81e,
0x146b215f44a36d06e181c10fa0004b8951261315398871a51a26311168c1490c642be0983504d292ec84506b10621c25c7c24ae49c982000601893008274501dc83005e11125a434a01602cc747202a5fbaac6324cc3f98d,
0x8e21682cb0530f1580006b12e2544984c54e134a4bb210621c25c7c24ae49c9820006018930082746222608a0d4e34a30266222d0afc6460a4843e8340649412585a0b2159c83b97ee0be3a243152ab18c93331ac998c0ab,
0x12625df78758ace3417bb90aa15944b8d00025c4998812ac6caf8b409a525d94800064989d04c89812e38bd160a0d12805a0b2a30c385571a0002694976425cc40937de1d44ab1b1692002644c09690c2abb98ac11013250,
0x7720282a8564869341a8323d81f40009712a24c262a709a525d908724ae4c25c7c72400c031260106222606b0faf603fb8d27658a3248462208c229463b6ee4050550ace91268350647b1c680009a525d900324c4e8c404c,
0x10e1f58d95f900e344184b8f8495c93930404982b2b114e2ad8cad01882218c45604c501268328ac000018088e27a55e14e8ac000a492512e2544984c54e135c984b8f8e48018060106222613b2c519242311046114a31db,
0x7b2b203f8754ad158000971262558d8b47c4c144418730e0004b89312a1315398809a525d90870fac6c5a48071a12e3e12572400c9313a899159dc82f0711c5283e260a1682c88830e0e000097126254262a7310134a4bb2,
0x274622263b210ee343eb1b9002d01c2430aaee4220404a01682c98724251638c5d28c9362b09815229deec742b42223bc768b43206a076630f945214039a725a4b466903d4c38008310c8de14000020c4389312e4cd930ab,
0x965263e12512e2544984c54e135c912672661c8e3d87624803608707008c22a5a30e000259498f84944b8951261315384d72400c930082746224238f6360985a4717c40e00004b2931f09289712a24c262a709ae4801926,
0x10c985fb80024a00ca31493d076c9309312ef604407f236edc439cd6122ac4dacb0e094d309023920005d0c81a8bdce68000e81b20bc1700012ca492572400c9304c89824c2bc8346a08cae145048c1526946064f45c6800,
0x2d7154400877ee7363b3092b5154004558e82a62a800292495c9480236ec4b580028c25c4989563652556133632c98c6c551571fa2db0e82e1fc6a2f88aa0009313a1101adf1485000518a49c97eeeddda91b3920003988b,
0x34a160c318812625df7c761331ece08a7684ab09999c8da72400097126254262a731012ca4c7c24a135c9008908c6dc698705c8d4c30410064989d44c60a519e89db068009279e871e1682c80b0907a5260140ac820e4c85,
0x24c4e843bb122293e3a8448ec47c1a1de23e0004b8933102558d88910021ce684d0b0a2ca3186099130258148ec7244d09983704cd09761c8cf20e3523982acceb47222000438801741cc4346e5b4ba8b886c31cbd80a000,
0x24a4862e9886360f81ba473bf209ee05c5564adee89863264a04c081a84b4001562b2aca410005302143525b4ae0dc8880012e2544984c54f1f0c404d71a61c2084b24b15490c5d49a160a4b92010e3c01c719080b91a806,
0x24c4ea2624f8ea0d0224763bced40f0880fe83c1011c223200969f34b7219593dd1482ad633268f42a54dc8783704cde1f30004989d1c0382d5e181b690e0004b89825e4cd934860002563a84b29225c4984c54e1363e24f,
0x156f743a06c5b515a2b00009812ca4c7c24a25c4a89354e135c9008908621c80172d677ddb82f90c0008fc7c12e2544984c54e62026b8d30e104259258aa4862ea4d0ac160a4b92010e3c01c7128d2118d8ba05c8d4c3006,
0x5e4b49680012e260ac9337b6c9855c8800025c498956360b82092d2b4f65ed8880fe2a58cc56188be06a17163a4b4000971262558d82e0831da2b0a98e822035c774b03503b08462efc4b792d00025c498956362e899b26,
0x91495d6ea560eb2280018812625c342f18f706e099b61c8d4a450000fe220a30971266204ab1b30c525f79c94d906e098752ec390e6a57678d48daa6c00025c498956360b820933633159930c4156be06a17163b22400146,
0x8f42a5ee0994d904e459767d5074b7c89000690d2b4768c731360000fe2202c85828c25c4998812ac6cc302e083224548a77b8c984c9914d92286a1cd106ba2459a434ad1da31cc9140004989783704cde48b0001fcc4149,
0x71c4a30971266204ab1b05c8d4c338d24c4ea2648825aed44407f91523244c763922660dc133425d87241d6785c4e62f868e320ceb529140004b89312ac6c538ab632f6c6214e631230000880b2160a318812625c4ab26,
0x1261315384d8f8524c438d30e0b91a986082495c900324c0209d48463715490c718ba9342b11f3e61664303e48f22a403b11101fc3d1cd7e0b745586864cbc4c8c8a00049490c5d09812c1f2470b2105268560b052426b92,
0x24a135c913a30c4998585990a1604b8933102558d96207c91cc89f30f44e1ed3dc28e2a4acb1c1aeb906911f819064ce138000618d29c1820db8ce11f000620498957be1a224a687da690bc8a9692cbcda9f300012c4b895,
0x196ab12431c2a40540044c12a24cafb1128d1c5efc490d025d8d9621784ec22af15ca3486793f02b1353408a06abdcf593d27e0002b14924a0b8ed84c89825c1a17a3d002c98815410f74adbda44ed75afb5e1e405400149,
0x6b8db8dda290006a0ce22965e3a914800096130c414924a135c91262be114208971262558d96249a1589d02e46a61801c4c62251a38b0b02a1643fc850b0e340313876e46c4607a730f7e249a54d84fc9f80012625c4a991,
0x24c4ea242575be0d4c724723e0d40005812e24cc40956361a0a3bda521122240000fe1342c087516254c409362251a38897636588c3125292f7c344495cafb4d21a54d81cc54bda58b1354815815e5e8f430e0164a469229,
0x9ae481723530c00e2609531024cafb1128d1c64284109825d8d96249a1582c1db1781149313a6160549f8875168a41ac0c835124ce9cc1b0b7db718e06a0003f84d292495c923530d2142c28b12e24cc40952bec6cb10bc,
0x62251a3884505c8d4c31262740d4538ab558c38692293486949fc1084467211000126704e63df6e4d7834015376b949f80024c4ea11373323088000971262558d8bc30d0320d19d3387319d33b6f03f1148000fe12ca4925,
0x6a704e63df89a1a03510853021e3f30b69205454bed06a000c3097820368ce34a55829c1a80012e24c4ab1b1786189fc106f06706c0ea5582a453b494520002084c09625c4998812a57d8d96249a158a492509ae4801c4c,
0x28d1c49313a12e3a114c101b4d29a18a78900003f94924ae4801895126c44a347112ec6cb1126274704e63df89a1a03510853021e3f30b69205454bed4520003f94924ae4801895126c44a347112ec6cb118624c4e9148e8,
0x1a4c245589b616c200a9643d64f10782101482914c106948746d2290003ad14a2900061801926275041a519c43adc07221d00052492b9200625449b1128d1c4c31262740d62413f6e6db80a83500052492b9200625449b11,
0x10d690d815014c2d078a715602da22201f80d4000938182560d0d80ac1322604b12ed0c53b0b694054d0b5a43a0002594912e2544984c54e1363e24f0ac16092b92007130c431128d1c58d962276618031260104e8d2035,
0x72400c1744c622518edc7108a8d4c3126275089278344530320d1843983610e8da06a390b230b02ad99b70d243a000538ab6885900047c12e2544984c54e6202594924a135c913a24c00e2631128d1c50ec0c8343602b006,
0x104e8c405676af642204515693e423260b24cde98a99140023e09712a24c262a7310135c684b29261c20c8a2be1158d96249a1590ebb176a21d0e8008f825c4a893098a9cc404d71a61c2084b91457d8d96249a158a4925,
0x7601f4afb1b0fa0004a84c12e875e947c126a9cc404d71a12ca4925724499d888b115229588a7156f6568055104ead4a04008216521a4f5220dc1686a4b72280009509825d0ebd20965263e09354e135d888a116495c9126,
0x310135c684b292495c93930fa47045bb20fa0004b84b2931f0928951261315384d72449958a1d7a4621c6803898105268268ba1223882e82e4d582bd413a61c0048a43b1f04b8951261315398809ae342594924ae49c991c,
0x30d2290ebd2310e3492b928981cc458862c851988abd2be2e96d0350d80d40007a09af514c15b0b2a6cacbaf06a0004308b0e600c4994912e255fb8347a257d8dbee5d22f03d96e5d85900048a12a1304ba1d7a51f049aa7,
0xdd22dea1c11310c099b10894310db2de5be1d6250000f424d8292112ac46320ba2be4989d12529225d610a95584cd88326188c6051ac00d4b696d8753249d16f48c21e77cb200009625c4a893098a9c26c7c2921f417235,
0x713188b052be48638c4a57a1d0373d42b6261880c45deb70b88cd0d4c5d4b1590b321a2500012e2544984c54e6202584d8f85243e82e46a61a26305242c46320ba06a61c2b041914875e938d24ae480180624c4e8b2074,
0x7a835c392eb62e000259498f84944b8951261315384d72400c3e82e894518ed80243a018041882bf190f2b8f068121279e90b25add7abd0000d42589712a24c262a709b1f0a487d05c8d4c31870ad2290ebd2310e3492b92,
0x9812ca4c7c24a25c4a89354e135c9008310af58dc8408b2290ebee0f45880187d05c518ed8028e20d5e938d00c565e9ad58ca1643aa4f2220d01b90f3d6c5c0048a43a24c4a897098a9cc42bd7dc1e98dc7c09ae362631c,
0x16a58a32484622fb81194646b1c4ed9ea90608405a0f8d61ec823e257a000259498f84944b8951261315384d724020c438d43af4a4507d05c61c2b0358945195eb1b7dd2103d04562f05ddba5b0b21a94b3170011298b89d,
0x724499d888b114ebc2c83589415c31ab155829c1a80075e12c26bb109809818a4b4e81602b08276aa3c1785c4880d40000324c4ea38a627c41d0352968940018b84b2931f09289712a24c262a709ae48019260104e8c444c,
0x23a83dd980b115175c781d22e7a54b1460e4b08c380009812c4b8570c6ac5560a70fa0004b89312a1315398857ac6caf84b2931f09284d724021d7b902d712800097126254262a7310af58d95f168f498b84b2931f09284d,
0x627a8f482103a83d0e8000965244b8951261315384d8f893de931724ae4804394488084a6a0f79c02c8bc5d71f2280004b2931f09289712a24c262a709ae489344a0fa164c42bd63657de9317006020548a7562161ca021,
0x71e794199e84c045d5e80062e12ca4c7c24a25c4a893098a9c26b920064980418857ac6caf8358941643e987558c642e0c46312282c21d04d174f500b04283c1a80062e12ca4c7c24a25c4a893098a9c26b9200602125b8f,
0xc4a89362251a389262741b1f110821e42000035090254260977a412ca4c7c24a24d5384d724498c444c562934189547a82383a2bd2bec6d8e2eb1ae87400035090254260977a412ca4c7c24a24d5384d72400c03008,
0x4880dcc3800766ec48ec8a000ec5ec88b210000259498f84944b8951261315384d724c5d0e8587280841a8487a400c030083111301195f46ac6d88bee30c4eca31db0167a10783306e164f59087a8274acbd38cc229d8c66,
0x6306608b9297fcff80047c06a1202604b07c91c4a8977a4c5ca4925126a9c26b9224c0209d1888988742c05672919a4231b1692284588a30ef4c54959266f51930740d82ad5ead928c0c582945210590b200009a1642e24f,
0x28a09182b8f28c794199e84ea45cb200012a1304bbd20965263e125126a9c26b92006018930082746201a84807c91cb2057906ac526a3514e2ac18954046570a29e557b211c7b0e5400cc3a31b6320086405549e7a0c99f7,
0x3d520c10b9306a0002584c12e5263e12512a24d5384d724499588a7558f48c444c636c645a0ba2c82383a06c5b6b696c9920eaa50b20002be2d1ff09509825de904b2931f09289354e135c900300c49804188898ec241a35,
0x12a24c262a709ae48933fe06a0e02b87d2c91281c00012e24c4a84c54e621ff03563657de904b2931f09284d724e4dd811c2401b01c038000c5c259498f84944b8951261315384d72400c930083111323248462208ca3235,
0x7b659000097126254262a7310c6caf8b4070c5c259498f849426b920060189300889815e4187d5628d4538ab28a0918cc8560aa81c78c428c154013183d4794fb81741ae409803349e16a452444541f40004b2931f092897,
0x62e12ca4c7c24a25c4a893098a9c26b92006498c444c06ac6c5a0ba0fae4c109ea728518130580b4c1526ab149e5163a83014e2adff087107201682c81104715fad177322c2ac8748696c1b835000ec9d891c7fc00043c80,
0x8fc1c93225f07c8a80003810621c4b89312a1315398863657c3e83562e12ca4c7c24a135c900300c498040550acac4538ab632b4062088631128f51e504281c0b9e906693c2d0594888351513041a0001303149b12800038,
0x3a1d00f9173f71f938326266644549640342bd3640c836670de35a2660004b89312a1315398863657c259498f849426b9200c020019e50421f527a0f06602cf4c5d03ae3d5e80000649849897563128538ab8e2b4242b05,
0x6204989712ac6c5a14660a0982c088912eda4480012e2544984c54e1358b94924b1f025c4c310e481c0350fac6c5a08710720106a2a0b0e50af80300c4980413a8e279642b0557a165dc04807c0cdc7bb648e97cf4002,
0x62e505d15f01093e463d8210ed5384661560bc351f064d1592c2e328264454916190ba00d48b132690d2b4768c3b0771cb6d89c00018812625c4ab1b16851982c8828a0c413058111225db0a791915a460007b09c08bc66,
0x4c0f92398728cc14a283124c4ea463d8210ed45595764c6457d8c81a85b5fe86a4b01d5f2c8b348695a3b468283b0771bc6da5b40018829249426b922744984989712ac6c5a14660a21c41c804541601303e48e61e44145,
0x6362d22613328cc14a29212be12ca4c7c24a135c900804ce3d8b83806a1f44388390083515058728084031262740f9239879109c01996d41eaca4101f2c8778abc88000524c412509ae484b89312ac6c5a08710720115058,
0x54e6218d95f1681f41a83862e12ca4c7c24a135c912601113043883900835150587280849994604cc15c792128b2224305949e83e3a81f03b1d8f182f4881715628f152260442b258855c3a3dd90c0004b89512613153988,
0x31c4e17cbe20d4c5c0014924a135c913a24cc2cc89881262549c1574d90320d19c33a731b7138000f6dee95957a0001a83862e12ca4c7c24a25c4a893098a9c26b92007219d88887661602d44a3d4af64300012e24c4a84c,
0x76e21e3f0008f824c9294912e25425c4c098a9cc404d7244e804126006c5c1c03590c2d4b1464908c441194646a76e389ea90602e428213d083c2d0598d7229db03e06e21c4188a4be91d220740ab1f91530b322af44db08,
0x15229d5885872922955c7690063c45c082ae78cef0338ec0004b895126a9c26b1724a5263e392006621c39462bac445a3052427d0a2c642be4980405a0b2e52452a33fe086400a902eab18c9df0a431017a07630178a73af,
0x8f8e4801b8728c575888b460a5149082601057dc780649e7f81a04403c778ff00012e25449aa73101358b94924b1f1c900370e518aeb11168c14a292104c020afb8f8c80189347e49ea88ff4721320780eb183fe32062319,
0x310135c900824c00dc395d28cc445a15f8c8c14909453e91d8ff05a0b2801519ff0422a40b96b558c64ef85218910817b9340ec6220c4a0bd0fca74408f4ebddb889028a097a8704000023b09712a24d5398809ac5ca4925,
0x5331f00020009e12449925292e1cfa146242a658b800126494a489712ac5d0004e54ea842892228ce1d0000062f1f049925292800250518d48d5c90232b85140300370c7f0ae946310c150000062f1f04992529225c4aaa7,
0xac79d192b141c8d0538ab13a040aaaac61cc71042ab1a44a8a6c6f8d8c8085910326fba2686b11423a3c46f00080027989126494a48958f8e1d8b95d28c62188c7c000800279890a01244992512a4889b0036227e8c4121,
0x747a4089e78d31bc224690004950004909e140fd47c0985244b85f0b6a81048ab014ac5c985789a0002c85a4006244ac7c89824cc431128c140a484f24ae48140498d40a8f29618e22444bb1b2c42d49d84c3d28dc0885f,
0x126621889460a0524279257240a024c6a054794fd47112ec6cb10b5276130f5010024031072100aee4c2346b218411ef90c000800c48958f9130499886225182814909e495c90280931a8151e58e22444bb1b27611e26a32,
0x800c48958f91304998862251a3889112ec6cb10b52761309285009e126351497245841402a3ca43023c6989a0b4f40113d20ea3838c0aeac5210a7156274aaaac61ca818e0d20cc64d55b20252430002003122563e44c,
0x2751c4488976365885a93b0984963538d05c0b4193934a07a1269f2042081ff0190b4158f4a0a54016c5589b48682185b08556644b293c2b42bd900a971821ddabb92385940020031224c4ac007dc1e5c60000500a9e8c69,
0x12ec6c5a93b0991a82bab114e2ac4eaac61ca818e05b1a4198c9a44640080f383329a7a555817260819c68008f81310004f0924944b80b2647dd559290400010018912b1f226093310c44a310c0a013c249498d28d411bd1,
0x46a08de89653d4085c6b9305891c2da0702e7a419a4f3d01682c80b03f229221fb0acac4fc89d260c71558d729ce3242bb67b8228fd8002924950018912b1f226093310c44a31653d44302804f0931a51a8237a24ea38891,
0x481982f8567a32292202054a7dd58a4d2bc05c538ab636c44f4b0e13a5386931c64035c65b8c90aed8453e38925dcbcc2b6ac6d4fb8008f813226125400140278498d46244994912e254c431b6222d4b109128d1c486469,
0x40dc0047c0984950005009e126351497247e81402a0047950701003e00092a000a013c24c6a2931a40ba353d208c10000292494f54713f71f02644c400140278498d46244989712a02c0f8123f476cfb13a24d1a41195c,
0x931a8f295e6222444bb1b2765241439246b17a389fb09817c2da9d40491c5582c56215dc98210327a8f90320320010004f0a0124a48230548d41000024a524fb9e83d47ee3e04c40013c248660ac9101b81f00c080faa01,
0x9e494033922c22d4438835a0b2085be3892700e0a2e8203a0dac2b892002389fb0411f02644c24a8002804f0931a8c489312e254f295e050c462f091032a944daa00ac0dd268320320010018912b1f2260930404942804f,
0x54a8f44d83a540c38f48660ac34808ab103e7a05389d4100b4a6aac640c70951931ae42dc6449216000a492540013dc9849764e748190b00025c49a003122549bb1b8f91318889109814024aa00acac44eb1c1ae29c08949,
0x1265244b8958e20649b806636c45c91fa2765881410b3d40400f80c3e415c2b39353a0f04da3e54a16c1e000400140a484f24a06403392050584c48958f9130499376222444bb1b2c42d49d8493f51c4fd8200991a823c4d,
0x58ac42bc6a0407b9ff485106ba17e14035f0aa0a9bc216001000490a052427925078095c900604d1f0261fb3122562609328cc44af38900425c930ab562158fb2a53ea4acfb0003f60823e04c8984950005009e12635189,
0x56215c2b23e058904abc6a0407b9ff3ff7d02283a3bd4ea1a93a800400140278492920f012a352b851a3e44c28a1304b925724498fb05b5582a5838263f66244a893622578033892764e855b0b182309898af148c7c62a3e,
0x5588f85482c60e7b8613fe6262bc5231f31e9d64290b7b4f70452750007d90005009e124a483c04a8d4ae1468f9130a284c12e495c91260b6ab054b0704c7ecc4895126c44af0067124ec9d0ab6163046131315e2918f98f,
0x54ac383346a041128f70217280b52799862628d8399249a555ed3dc11c214452772160001e0268f8130fda003122562609328cc44af05029213c92825724019c493b24c4e824a3528a5701046a12e2ad58b0b0ae304fb05b,
0x5631280b8a73dcab1908217280b52799862628d838cd3247e49790b90affdf44010e87e4002000a11f02609729213c9283c04ae489304946a5153aaa00acac453aac04c7ecc489589824ca33112bc019c493b274c84ae05f,
0xa000cfd121292e48a50208d425cf744d01ea9500a3041c0342b38a53a53cf70000411f02644c24a8002804f0931a8c489329225c4a9fb078094a302646ae498895c28a4e8930062bce249d8024eaa81870660be159529f5,
0x3f200cfd00c244254c4c7c898fa04b80409824d889882bc4ddc49627fe4d4909497245285c8ab562c2c2b8561828140680e268805139408170546e1340007e40247c098800c489589824c913113105789bb890484942484f,
0x12a800c4c7c898fa04b80409824d889882bc4ddc49627fe140a484f24a00dc91ee08e118249fa26a484a50b972802d08134540c382f856330a9500ab141cc4c828a720c28d563214f2c1c821929028040012540012427850,
0x12effdf42010cca7455ab161615c609340b68095600a1528158380d01c30913b13817054578dc280804001f90091f02620031225626093244c44c415e26ee2412049462494278500067e890a9d12ea951814f268000fc922,
0x562159188430411a82b9340b68080520501cab054b07184c4c989f02d22bc068c140258812bf78eefaca022735f054d78003f20123e04c4006244ac4c126489889882bc4ddc496224a124278500067e89a921292e48a50b9,
0x26a48426097292e48a50ab5621589a05b5582a5838c26262bc5cb0b182804021882bc4ddc49627b101c44106000800c48958f9130499f9244c445c92509213c280033f44d4a4b9229448455b0b008130c415e26ee2412097,
0x3105789bb89048588249fa26a484a502517208235097156ac5858570ac3051893408616d012ac0142a502b0701c309898af1484c58f9f031e5a4833f735f1de40a02000255001898f9130fc922126c449284909e140019fa,
0x12b13049922622620af137712090230a75585885cb2126a17d52b0e08e199ca00b420661898a360e6491a1544605350082517105dfba5959480400201400140a484f24a7e401b923dc11c230048f8130c489589824c91311,
0x7aa529d880012a25ca49251268002485031213e3e44c0987e402122006c45c91fa310528909ee08e809500660ace5158a0e260805e0a3912e000f7097400140a484f24a7e401b922951f0260493f4485012a00acac402189,
0x7241240493954ee55831882c48044cb1b0f4c515a2900d020d6f9cd18cb910080012e2502905c568f6cc70a6630ad00014a128259da02b2c48062f2a709aec441875520be94ab013231780014b2c4f05f79884020004bbb1,
0x5ea3506831d5680004bc4c7b44984b0911285285945e0fea302aa0240258015b0672a4844c93b708c5024aa7310fbd8d87a568a40340835be734632e44020004a09609a13d53a0200025c3fa8c7b42c8a509412225893235,
0x88e2d0c48bb71ea9dd730d6500100104d0b4164a2bda76ca315a18e0eabe16f9cd2dc1a18ea901a05c593155496185eb3910e40888e115720780f803d04a978f290a3e000015829277211ca8081640004bb1b176ca0c72f8,
0x8c6c704980012e1c8ddc0182c2744980012e7305b8b53181e82698809c35e003005d61d43906e377059a709d1b0f596635a14464d561f900025ce09a485b0c4750f86ea7b80041a838d447782200025c1382b052581f7b1b,
0xf1a9caa0e0920941524b3b403c072263bc38ca9c3144c0004b8b561a23c5b87b0f4620498f81e4d4a0e4311b827a319cc7d01c8371bb6662a2008d7800c005107559a7e40009716ac344808f16e622169cc3f224df409d,
0x2c04dca8493bc7b11102a4960fc2017d8d71ac002b11c439471a246aa0206ca0e6868889647c00025c5ab0d31023e0d463318138482b113c48e258b76b6514909622761358a89f566ca02d0d27aef69a908b5c86d912008,
0x292000e61c17dc2540002804e1242804f46a198001623184ecc415e7128000009785b0c47c17d00025c5ab0d12023ca292116e588c613b09a6202741a6b712c91c638f8da06bb1544c27c708e41c0acdbaa2444202003c6a,
0x1f43e09313a2bd1905bb11120514332a709a1381409d138c704abd57b0524458d24b4ca03606a132b2a178751a0bf84980012f1905bb1113ac706b8f885a3e8e60957dc1e849aeb1a06edb089500025c9313a7aaf620308b,
0x1121013c691a4f55ec1081162289289d6389643ac5a0d4bf8659945f2a48340595284940025a8b5168000b716ab283a06c5b29640009709cf6026bd5116420a2ab10b06502b3f94781d4410455909684c06c59449400097,
0x6b6892318e41cada06b8d05dac558b1bb13e26a16b286963ec690da6b28d00009724c4e8e09c085a8d00009724c4e8e61cb85a29c002915281648400012ec6cc60b76224885a8911784e98694500c518909da0cca9c2684e,
0x42c544fab3650168693976a4114ceb4b1342a98b2ac2e267135b4210e6edf434200025c5a9261784e986c6311e0190046416e35c65b155e227c6932820c0004b8bc14e2205a926274c3447806400022320b72761e91a41a,
0x61a5142682946a1263208f16f18e0a890400fa1e90723766f179c2d1ae3a8733486ea2786831635e0004b93b3185880344b712138041ed0542d4930bc274c34a284d0528d63208f16f18e0a890400890720e56d08946b91c,
0x61a514909da8c823c5bc6382a020f682a2e813427090400c544fab3650168d28d268c279ed06c5e84189a37585a3ac8300009c588c61a42e8934ba0001d4399ba93400025c9d98c2c401a25b8909c020f682a16a4985e13a,
0x276630b1006712138041ed0521341524f16a4985e13a61a5151a849006484ed08f8c8534f5a66253128bb1fd0af0b10792f3fa00172ac418a231778c10006ec71abf8582a01000012e4ecc616200d12dc480316a4985e13a,
0x1784e98689011e5149080640000c0446416e588c613b89718dc49ed3b50542704d054d08d787f11021c41c542e84186b8d16502644fb161821c97a1bb19ed5612b731b469474a2c3fad04b9a66894161522ab3407f400097,
0x14e26ca6a6f4dc22c41ac85942608d80012e2201a0332bd1905b8b53184ecb102872a4985e13a61a23d88946006514909dc2369903900800c199018900feb356308314e2604ec1a558fb558978322691b90a700025c5a926,
0x2f00004b84d1322404407f16e2d4c605a0b2f5ded083114f7051bec5569bc4c2c60e41b16c8a7000ab1f698d4de0004b95e8c82dc5a98c2765881439524c2f09d30d11ec44a309928a484018271101fc1a0333b846d32072,
0x40626c4e84d56216083087106b20ba00012eec5eb88820c0004b93b318588143950100185a9261784e9869450cc80c2695e8c82dc47b1112009df62c52f0b184c09d5621604d2ab4de20dd8bd7110304000b716a1d0362d9,
0x14e93c8d80012e2dc5a8bc1242418334200025c1415e8c85885a98c1784ecd7b952e84e8933ee61a23cba000318138282a7248522421af00025c1415e04f1905b96216a6305e13b72a4e80412600cc34a288f13426033311,
0x12f190af0b53184ecb10286846bdca93a1784998688f7dc2dd888c113646df808728a1995384d292220138a749e0d0a6a6e4dc0004b98c6842d49d9620506bdca93a1784998688f28a1995384d8c8579f70271a44959411b,
0x50e549d00824c00d8692128a23c333117dca9e42146182134ed9741368d58e11b292fc0440874dcacd9405a516ecc2f18e08a0c81a2f75b8935fb8d02e21a1480527acff83947d7329841101b230694d222b6aa7308c000,
0x25c2698c276589a11af11f1905bb112445149091828c768033952c226c488b5178acd9405a1a4fc043bd7516268c72dc0d0b1cbc0865b0b1c0011868458963a674ca5316380012ed08d7c6416e5885a98c1784ec1395e,
0x58e9002484f3f4b1c0009711f1905bb11136245a11af31813563bd57b021c41a595a02616380011f1905bb112445149091828c7680284d6846bc0318c276589cab993b80450809111029d63ac70005881d0464ca998bc399,
0x13a771562b1022180fd21009214e342ab31c9bd9406810629d7146800025da11af4dc8005b8b5178c1586891236000b118c2764e8b0b954dc0009ba0040000047945242461a11af8c82dcb118c622488a31da00a018ed829,
0x16e46c47b11122d08d798c56306a121a47d80005b8b517872cdab4f232000b118c276e5ddc1197700004bc6440046c47bee16ec44a309124451490b4235e9b8b10b53182f09d91858e769f62c500a018bc39558ce644d098,
0x8d02003fbd84b2271588615529b85e40224272ce242d42d0799f8d831a38c6eb5a67c6913780012e802320b723623d888916846bd370bc7dd1a03fc020f86304d09813aab1f6ab132216155a6f7d872ce241e7da00100464,
0x7d872ce226f85acfd0b28f1f2679a02a98ea1793780012e802320b723623d888916846bcc62b14dc2f1f74680ff009ec07c834fb0d20cb1a0d21729ce3790b5b08ec7d80004b84d7da802320b723623d888916846bcc63ee,
0x276589a11af72a0a81446440046c47bee8d01f03f8804dea952005f0b6a3d3780012e802320b723623d8892228a484a318c276589a11af72a0a0ed005054245370bc7dd1a03fc027b01f04004d3f41264210e7dac712c89c,
0x6225184892228a485a11af4dc2d4c60bc7dd1a04007f8041f04e09b4de018ed06654efb58e3ec39671216b3f1f238da0119132b8d940d27dc001a11af318802320b723623d888917dd1a03fbd80f8201682591301f00018c,
0x1a032da11af3182dd888917b09b85e402116fb841afb1a4ca04c87c83470216c2f1d81f00007c3961f00046416ebadea0744de0004ba008c82dc8d88f622245a11af4dc2f2168ee1f2cfdb08e30f80004ba008c82dc8d88f,
0x1381aa032fe1a4fe4000978c88008d88f63835df70b7622245a11af4dc2f201075318f604508b242514911460cc4ed8026f32aabd4a09c0c70195612541283896125000124331da00a018fd04f0cc0004bc6440046c47b1c,
0x4c076c8503d3cc04c89bed835064e38f24506a08980012e70216c2f1d8fb4000690d4495da9572d29cdf6000054ec1d784624a001fc9250f81f0000977dc802320b723623d888916846bd370bc8041d4c63d81162d5fcae0,
0x7dcfb0e00f28330640009785a3b87cb407d80004bb4235e6310046416e46c47b11122ab02e26e179009fc9917ea20c30bee0eaf604508b242514911460cc5885a93b1a465067b287b2fb22d028054494ed38f75e1d002956,
0x1141d5fc87c1342604eaac5626442c0617eaaac4185c5aa44d718690d44954b3950bc021dac8408ae5e0cc1a348695f68d0282c09159428320004bbf94011905b91b11ec4448b4235e6303e09d562261561911349b85e402,
0xe41b96607c00025df74190f61e8c634223623cd792128a802320b7622488a306654e13566bd70fe1b82c2eb55e35c4eb1c2260004b98c68446c479af2425150046416ec44911460cca9df70914dc5885a8bc276f620108b,
0x566ca06b8593cc1d5143d2600a51379953cc0004b9cc3970b51400012f1905b8bc456bac3fbc57e4638f300012e1c8372cc4560004bbee8321ed0046416e46c47b11122d08d7a6e179068e0c2d38044c4d31c1ae4d0682ec,
0x2770643d07c3cc44df6075450700793d239cce84c31c1aec013799555ea5031c5a8d28250712c3cc000b118c48e934a845a00025c3e3ee8321e8c634223623cd792128a802320b7622488a306654e13448a6e1782684cb1c,
0x4011905bb11244518332a709a1f059235226000144693b47e80287c000631a111b11e6bc909454011905bb11244518332af1224ed5645a8d28250712c8b4001a11af236484a2a008c82dc47b11244518333ee1229b8c60bc,
0x3b6830ed01b0300c849c848ea4c02d3971640004bbed7630103dc840000188d88f2428023241a126855118d81260010046416e46c47b112445149094600c769a11af0cc6300448417860c49893000631a111b11e6bc90945,
0x85e3e4498008b444c292008c82dc8d88f622631a11af242514911460ccabc4ebd24de9bc000977ab0103dc8400116889852318d088d88f35e484a2a008c82dd8892228c19957aa709afb848a6e2c42f09db9516493404006,
0x226631a111b11e6bc909454011905bb11244518332a72c44ed57c5a0a42c81402a8d276925a0e02024e3a9550b4e5c4980012e631a111b11e6bc909454011905bb11244518332a709afb848a6e1792103cbed8349bce5c2d,
0x83516d1448400025d0046416e46c47b113cc26cc634235e484a292228c1995384d7dcc68511130f41ee044005da21c393d62260004ba008c82dc8d88f6227984dbee122d08d7a6e3182f1ec40216444c0007911702059000,
0x558c6839075326f59eb89a3dc0006ba008c82dc8d88f6227984d8d019624ccac8463444c4c11300025cc634223623cd792128a802320b7622488a306654e24c2c1e609afb848a6e178348ca32813228e422390f2fb445c00,
0x8344d0e0c2d126001a11af236484a2a008c82dc47b112445183316231892d2682a3f20004bbee226fe43d87a1ae802320b723623d889e6136631a11af242514911460cca9c268914dc2f02c1ee8347e4beb2539828975b00,
0x4510b5eb8f20b066da21f97ac540392db0d06d52fb550645fced1db00a7e4000937dc44dfc87a1ae802320b723623d889e6136245a11af4dc2f0f726f2fa730f700012e44dfc8d77dc802320b723623d888916846bd370bc,
0x1781e83dbd70ea44e0d228800c0051991650c686931a00025ce01c185a44c000974011905b91b11ec44f309b318d08d792128a488a306654e135f70914dc2d45e0d7226fe43d07b1267b86932813228d92c008122744a9cc,
0x16e46c47b111226bcc63ee3f2c704d12128a488a306654e275588584727984da6e178c6a013f911701867c847f20004b98c68446c479af2425150046416ec44911460cca9c489f963827558858130ab04d1e6136135f726e,
0x34081df700012e801a146416e6305e1af4dc46c9094511ec449109128cfb8332a709a7984d9f96382684c09d5621611cbf91a2ca051b1a0f41edeb875226b560d2283cc0004bc020f21d445ad55a020d8d00012ed0900464,
0x442e5516c6a6ea05815049322504ef24b72e1008d80012e2dd004646b67985a8941784ecc616224712dc484e4dcc363184d5481ec47945242c554dbdc1ae344dd9bc0b2da1942243463880400772a8b5080252527691080f,
0x9a139000b5179079a89ce448884040070271a904a223386bc0009716e8023235b1787985a894276630b1123896e242726e61b18d8b07b28a48426b427dc27c51328558afc688d23766f19143185a891a18e01e8020038f3,
0x7121393730d8c6135521130f622847a006851905ba28106d6c8daab3406bd8e32813ec55ee18f8340004b9e616a2505e13b31858891c4b7121393730d8c623c26c6416e344c731556627d8e00012e4ecc61623cc48e25b89,
0x1f02d586921400d09a0a211b83e5ac35142a4f5fc80012e7985a8941784ecc616224712dc484e4dcc363188f8c82ddf404d400d6cde1a044888404007026e56352090921482e1256340004b9e616a2505e13b31858891c4b,
0x1da3bcbeb4419e261804011ae3bc000973cc2d44a0bc276630b1123896e242726e61b18c26aa416ec584508f68519155b1a7d83e0791ce7f23b8beb4419e261804011aec68000971784ecc61623cc48e25b8909c9b84a3ec,
0x61b18c47c6416efa0393162261d4453421de7e47c9bb82c3c8e7345444884941f900025c9d98c2c479891c4b712139370941790b47c0f239cd11112212507e40009716a7984a0bc276630b1123896e242726e61a23e320ee,
0x9c9b98688f6850b6189ce1e8d220d00012e2f09d98c2c479891c4b712139370942261d4450b561b18c47a006851905bc1a7d01c98d1f96b6fb88d9bb37828a16b4338cc68000973cc2d44a0bc276630b1123896e242726e,
0x8d60004b8bc276630b11e624712dc484e4dc250898750f622c450b561a23c26a006851905bb1a1342644f2b3650ac42c8d11a4b903606a814b491435b8346ed76a821a06861241a00025c5a9e61282f09d98c2c448e25b89,
0x8d68a0779f97f2fb0e746b00025cf3094276630b1123896e24273428341615889e16a2f13730d8c61342d2b313ea6c3946416e23d8a8d762c44c3d88b114801adc6b3766f067c314490287000800e26110a106444a4629af,
0x24712dc484e4dcc363188f28b1905ba285ccbcc370d78a8c543509f650b586909a1305f47c9bb82cccc7941a00025c451e616a2505e13b31858891c4b7121393730d8c6135a10b70ea44e0d0580b4ac55989e13ec594d872,
0xb4165ee18500025c9d98c2c479891c4b712139370bc1290b5ca82a3da13403c6a0922d58692128a094ed2b36501682c8d275e8eddc43108e3d135a2d30a10007a4b72615ddc00012e802359781167985a8941784ecc6162,
0x14027d8b3151aebcd7a2ef110615082080b0150cd2b141c92dee80f01c551c99de07eee0000978c87985a8941784ecc616224712dc484e4dcc36318b711e27d8a8a062c5149084d684f70c7aab2527ad0416628677904000,
0x11020c353995ca971320474cc9acb18405de92c6bb1513eacd5f0591308ec2b0577ba974000972c44ecf3123896631c484e72a0a8f684d00f1a8248b51282f13730d242514129da4005e23188f6851905b86e3766f1ccbb8,
0x45020c43a8c520f6a0a85e31c2684f2b14d8185ee88c0e4a08d09a0690d19a88da7700004b9e616a2505e13b31858891c4b7121393730d8c623c26a008c82dc4508b8d65e20d1fd82ae541282a3da01e350497709756c87f,
0x921ba0d07b4d20a4152358340004b8b53cc2505e13b31858891c4b7121393730d11ed09e93da5182782dad452020a0d00012e4ecc61623cc48e25b8909a250272b30b21685e26e6509745ab0d8c623d003428c82dc3f888,
0x1282f09d98c2c448e25b8909c9b986c6316e23e0d09f62a35c5025d400d09e93e80e41b979c010ea8e44c058558a242d85b00025d2e9e616a2505e13b31858891c4b7121393730d8c623ca284d6851905bab30b4ee1e93e8,
0x148acc2d80012e7985a8941784ecc616224712dc484e4dcc363188f6851905ba5d8342804fb1662a35c2d87f1108a0418877b4b3a0aad10b0262163b8226a6e3e07219f029dc0003cd12cb12654ce531dc00012f190f30b5,
0x12e2d4f30941784ecc616224712dc484e4dcc34a29217701fc4405b09a2655985a76c568ef28c0bd192318b711eca068b150b227843b420f41d565bb7256538f5c1a00025c9d98c2c479891c4b71213427094684f696705a,
0x25c5a9e61282f09d98c2c448e25b8909c9b98694509a0a4152354ba0004bbb816a7984a0bc276630b1123896e242726e61a1343f88845020c4385b132acc2d05976ca30ad05e8349a1329fd06ce55db8471189ae0d000,
0xe0223504916a2505e18c7121393730d11e5149084d75e9d02cab342027c98ad53bc54c9880012f1a8248b53cc2505e13b31858891c4b7121393730d11ed0a0d3d28340009d98c2c479891c4b7121342725d3da01e3546a,
0x8d4124f30b51282f09d98c2c448e25b8909c9b986c6311e1350046416efa03925d75e4c42c875566bcc4f8d762b1f00018c276588f3123896e24271ed010e5635049074118f5bb002614904a5d00025cb113b3cc48e259ed,
0x13ca91559a031c6bca180012e6309d9623cc48e25b8909c7b40439508f1905a8941789b98688f8c62de0a8251171a82484d400d0972a5c4cc9acb195a08053d77a4b1ae32c2c375548aacd01af83c3aa3580012f068453b8,
0x114ee235049400d0a35913286da0718e545ad200709e3bcb115f84013e2605124b650fd02c31c5571ac000978c82d4f30941784ecc616224712dc484e4dcc3447c6316f0544504d68435d8aaed13e34159b2857d0902d0a2,
0x3cc2505e13b31858891c4b7121393730d11f18c5bc151c438426a006d035d8aa2613e160d0ab35041649480012f1905a9e61282f09d98c2c448e25b8909c9b98688f8c62de3e22882a20c4407f242514f680872a094ed41a,
0x72a0963504909a800708e21ccda06bb1544c27cd0ab34761651d80012e2f09d98c2c479891c4b712139370948f88a0441ed010e5412c1a11622a3504916ac34a2ba04a6990350478d64a4d21134969ac2046b00025e320b5,
0x5586a0d400012e4ecc61623cc48e25b8909c9b85e09485b1a826a008c82d5049ec3385f1aab931a05f9b417c000798918946844eda1a22258898000978c82d4f30941784ecc616224712dc484e4dcc3447c6316f054f6808,
0x62c54d2585854815cd41131d481dba8d71a2bd177b286e4820d2a10476000680cf5e881c0009716e2f0f30b51284ecc616224712dc484e4dcc363188f684d204f3162425140439504a7691680f00e1351317c0264b110a07,
0x3cc48e25b8909c9b84a0bc85a8b4e746b00025e320b53cc2505e13b31858891c4b7121393730d11f18c5bc7c4510544407f242514f680872a094ed00783422c453b88d412426a006851ac391bb3790b51da2d6900384f1de,
0x12e2d4f30941784ecc616224712dc484e4dcc34909453da021ca8253b48ec2346a0747ac09a090a401c269ec07ae4c07c7c0fe801cc9138c823e318b74510544188883422a359bb1c6da06b9435b61a90400012e4ecc6162,
0x8c82de0a9fd4481ecde1292520004bc6a3cc2d44a0bc276630b1123896e242726e61b18c479452421350046416e7b40400772a094ed47c0fe8a20aa3b7320e8231133d604c0b2093d81481eb9301e839040e135488dcc800,
0x5482604f4017f032dfc00012e7985a8941784ecc616224712dc484e4dcc363188f8c82ddf40588d4124269a1374a904d09e802f51fc1954100004b98c276588f3123896e2427399054e540441a1142d44a0bc4dcc363188f,
0x927985a8941784ecc616224712dc484e4dcc363188f400d0a320b73484a5143e80e48220b34e1e4738e40dc6b4fe1ea09a130d150400012e4ecc61623cc48e25b890b11a85a8941781393730d8c623c26b428c81482baac,
0x5200ced02f09a9115205783422a3504911ed0a323e80e4f504c2ac0b8f4e4089f2b2ca1c98d1228c00a080012e6309d9623cc48e25b8909ce540446a0922d44a0bc4dcc34a2921684ac526a0c2a64b8ef3f800025e0d46a,
0x7320a9ca8033b40220d3b88c623e320b725c7781802f3d643ca0a2882a7f4ba8752269590aa2436c43c000973184ecb11e624712dc484e7320a9cabb87f01605a8941789b9869452424b8ef04572e0848e8b78c62798b141,
0x7d0ee1cc82a7f08220d3423766f1a514100025ddc399054fe10418c276588f3123896e24273958342d44a0bc4dcc363188f6851905bc153fb091a4234378fa21200012e2d4f30941784ecc616224712dc484e4dcc3490945,
0x1282f09d98c2c448e25b8909c9b986c6311e135a146416f091143e80e45060b0f239cd28770f967c29159b280b2344693d35c8288353335ac268a080012e7985a8941784ecc616224712dc484e4dcc363188f8c82de12228,
0x1303c9a190f00025ddc399054fe0f30b51282f09d98c2c448e25b8909c9b986c6309a160a089e54815e0d46a09223da146416f05a0a8f239c8a1f40727a8261a1b331f309000097770e64153f84110684588a8d4124f30b5,
0x13d090879ce3790b5f41cc11020cfe8200ea44d1a0d7286b843510f00025e123b87320a9fc1e616a2505e13b31858891c4b7121393730d8c61342c14113ca902b90f410e540446a09223da146416e8b1143e80e46edea42d,
0x13d00deb2b184a6561200012e4ecc61623cc48e25b8909c9b85e09485a3f05ab0d8c71905bb160b70c4690cf6e4d546d42400025cf30b51282f09d98c2c448e25b8909c9b986c6311f1905bbb8834229cc82a72afe104141,
0x2c448e25b8909c9b98688f684f484442d1f918c26a008c82de120e66d035d8a89f566ca02d0d27b4d604d0da697090000978d41245a9e61282f09d98c2c448e25b8909c9b98688f684f484446316e43df486e0e41361209a,
0x85b0944c09a0dd1a82488f6843f0729bc7a4222120f20b6d121200012e2f0f30b51284ecc616224712dc484e4dcc36318b721efa4370728d423c26b428c900d663d61ae1498aaac145094000978d41245a9e61282f09d98c,
0x7121345e0b51281393730d8c62ddf48720dd1a9a1425130ab02928a134c59001bb85b091a18f1338d54680cf5ecd618e18d37aca1912071481ed669bd00025c9d98c2c479891c4b712139370bc1282d586c6316e43df49bb,
0x804d09ec0b561b18c47c6416f05a0a9ce1e4d0d998f984a0004b9e616a2505e13b31858891c4b7121393730d8c623d0046416f0944d09862c6f60b4151f03c9998dc1f2d39ac0e619ed54de80012e43c9d98c2c479891c4b,
0x16a9b986c6362c6f6013d81171a90046439c888788f21e6718ce3f5848da0e017840edd5a98c52f0002320d71a0dd61200084a37cf31236844eda28f91d889110a22026888000973cc2509d98c2c448e25b8909c9b85e1bd,
0x128ab0290b71782d53730d8c6c58dec027b022c4504928a48426a0019f019718a40d81a959b2840eb3c2d0591a21d441aa424aa51acb950ac00dda9da2ea5d40009784a38c6f93b318588f3123896e2427342128ab05b8bc,
0x804d09ec08b11423c26c641ae3418a89f566ca02d0591a463971aab0d4b3e2f88260043c000973cc2d44a0bc276630b1123896e242726e61b18c47c6416ec55ac89f1a4ca1ba80012f0963513b318588f3123896e2427342,
0x12e802323683cc2509d98c2c448e25b8909c9b85e1bd804d09ec08b1142d58694524213559b280b4164694065c6da49586c0d47797a45f3061d52e9314ba0004b8b71787985a894276630b1123896e242726e61b18d8b1bd,
0x24712dc484e4dc2f0dec02684f6045c6416aca0522d01062097eae00d44c4000971782d5aa0b73cc2509d98c2c448e25b8909c9b986c6362c6f6013427b022c9084d401191b42147d8974524067b24f4cd2155486892e800,
0x84a4ecc61623cc48e25b8909cd084a2ac16e2f05aa6e61b18d8b1bd804f6045c6a4004c4ce2223786d96cae30ea33d7013100025cbc4251c637c5a8bc6a843d2e8eb1d8d00ba9311a2dd5ab0e12620004b9e61284ecc6162,
0x38072c7a34e6d0890d4054346a90d400012e2dc5e1e616a2509d98c2c448e25b8909c9b986c6362c6f6013427b022e3520055814898c2d39cd0c788f21e6718ce355848b41fa8cf322b8dfc06c054bd0f69c03504c400097,
0x25cf3094276630b1123896e242726e1786f6012008c82dc5a9c0396d39b40e38480004b8b53cc2505e13b31858891c4b7121393730d11e2de31b161a1190988986846f5ec40211633d7186c8028017a46a09b0b5ac1ce,
0x62ac004f8a256616955b1c350700e5b4e35e37dfc00012e2dc5a8bc69f0786f9a800025c5a9e61282f09d98c2c448e25b8909c9b9869311302de31b1637b009a13d811623d004641a033d7186c5e9004d442469f0b871c24,
0x37b009a13d811718c4784d4011905bae30d81a9fc2f41aec544f8a2566ca16b05a556c70d41cb269054d78df7f00004bc242627984a13b31858891c4b712139370bc37b009a13d81142d586c6311e1350046416e1d57f0d1,
0x16a2505e13b31858891c4b7121393730d8c623e320b782b0b071b1c00025c9d98c2c479891c4b712139a109437af605a8bc4dcc363188f8c82ddf44010e86a0000978482d4f30941784ecc616224712dc484e4dcc3498898,
0x31858891c4b712139370bc37b009a13d816b091fc42d6aa7207a2e06b01a8692fe7f00004b8b53cc2505e13b31858891c4b7121393730d262260dec028c623e320b77f03499409f62a35cd431c396d3e170e37f00004b9e6,
0x7b26695205548a5301c9ec3da4b00446b8480004b9e61284ecc616224712dc484e4dc2f0dec0216ac34988988c918c5b88f65027d8a8d735020d8b3427b022c4506a0d6be5468c5324c79ee0a4334f661200012e7984a13b,
0x8c82dd9409f62a35cd4083397056160e21bd092032fb1483158f42400025cf3094684d285e13b31858891c4b712139373287f04c45b8b561b18d8b1bd804f6045c6a28a135000cf6e6676122e00eab662a2553725c1a08a4,
0x37b009a13d839cfe05ab0d26226045c6a8c623c26c6416e344693155c627c5106c0d4acd6b05a33a72d522ab736d2cd00de682fe0000973cc2509d98c2c448e25b8909c9b85e1bd804d09ec1ce7f02d58693113022e3188f,
0x61b18c47c6416e4c44c3f885b0586f8e385ccfc6b8a262afe00009716a7984a0bc276630b1123896e242726e61a4c44c1bd80518c47c6416efe19442413ec546b9a863872dfc00012e7984a13b31858891c4b712139370bc,
0x8c8738e59c86904ec000978c87985a8941784ecc616224712dc484e4dcc36318b711efe04cb281a2c54deb427b1008458d25c61a83609a5ac20d678a285b0586f8e367f190000973cc2d44a0bc276630b1123896e242726e,
0x39c1d0ddc1f5ac31c352e317a2fdb8bf80004ee1534b39c3ec7e0da7ff0143f888106fcc63b5917a2fd7e3f800025c9d8bc3182d4b13423cc252259237121393730d11e6f5ec402116fe04d09913cca0692e30d81a96b2d3,
0x12e13826a9f1a40004b93b8c838c6fb11120265941bd7f031a0f9ce7ff015f987f7f00009dc2c396ffdf44010e86f40009760c570c31358a6c462c04e09aa7d8880012efa6011bb8c80009d8e31befe0e58f21f2ffdf408b,
0x80ab51a5a28178001a9369196d98788f2690d186d1620003f07a33e1e8000af3396847009b8002be62623937310579c415e0004ed8c3ef7ca3106408b0e8bc5648836840004b88f160c18ae1861a51614e29953a15537000,
0x168624afb0d120264af13789648c4f38864c13826ab31e82f05a8c4190588731a567cd2ce71cb5e0b50410f400025c9db2683ec78e70cb80afcd7807f104b505a80012e4ec5a30d1203d19315e0ea700b10c883ed44e70da,
0x83ed047c8ec8542d0623651e671978afb0f66ed6209f650d2c630db1eed65fc00027638e029bb7f06f5ff8bf26efe0000b43124dde93bf098fe0000878ee1fd6713700057cc4bd24d31453480012e4ee320e31be9b9fc447,
0x4edf7bef0004ed8c31800025da634c0004ee0fc1f00025de7bcf00025da6b4d00025d8f31e0004edb1b630004edb2b6500025d8a3140004ed7faff00025d4fa9f00025d6c2d80004ec4b8f462d190718df7f0228459ce,
0x25d86b0d00025d8b31600025e144280004edba37400025debbd70004ed80b010004ed772ee00025d5c2b80004edbb3760004edb3b670004ee0dc1b00025d4d29a00025d96b2d00025deb3d60004edffbff00025de03c0,
0x25d9fb3f0004edb536a0004ed7c2f800025d94b290004edb6b6d0004ee184300004edfd3fa00025e17c2f00025d8530a00025e0f41e0004ee1ac3500025d60ac10004ed90b210004ee1943200025d6bad70004edf9bf3,
0x25d943280004ed782f000025dfe3fc0004ed792f20004ed7aaf50004edb7b6f0004ed8cb190004ed9232400025e01c030004ed91b2300025e0140200025e0b41600025da03400004ed8db1b00025de2bc500025df93f2,
0x25df4be90004ee02c0500025e07c0f00025d59ab300025d54aa900025d552aa0004ee1542a0004ee11c2300025e16c2d00025d522a400025d662cc00025d66acd0004ee03c0700025e1742e00025d9ab350004ed8fb1f,
0x4ee43c870004eca014000025dcdb9b0004ee2845000025deabd50004ed7e2fc00025df0be100025e024040004ed9332600025d9bb3700025d61ac30004edb8b7100025d833060004edfb3f60004ee134260004ed7d2fa,
0x25c479452423d2320df7f057a299f0092128e73d280a1fc442ce7f00018315c30d160690970003d18b4641c637dfc0d41a66f59409f62a334f81ce80affcdd8835caa6dfc0006830a87c9f00004ecf813b0004ed5a2b4,
0x484a2c5326e0005c188092128c32a761a23c7a000682dd0773f800037c71c641e8c59fc3393803b07bb4139d015f79bb310ef9e084c1ee000483062b82d0c313517d14c692996511414e0ae7841547b80012efe0483f8,
0x650c9957acb1861d57e2853222d4000b88a66198688f1e81282495e16af4a151cb16a0005c13761a5709ac538a60004588a8605785c1888b0c3447c2a3963e47734183e2644f32867c318639c85c8b48350b50005722c458,
0xdcb385e00039d0147e0fb16a20c439cb0fe221f9ace13c281932cb0ea7217834618a32c650da65031d7a3591181c8ae18626a2f976c4c2ba4d9c00bc0006205c453092128c30f461a23c5a9ce80af484187f110b384c89e,
0x1e2399b28c4196c78f30001782d602a6910672c3f888854fcd670c413cbc1658754d200202c4b7fe2d0c48ba4d2c35e90750f718c262d477e278372ce4d2002259ce80a2f1ff8b43122e934b0d7a41d43dc63098b51df89e,
0x24712d120043b4870ae8f71ee0005e43024712c5a9cb85511c5a1892be2e986b88242516319e6318d060f8ec188891908041307690e15d1ee6300004d09c3c06fb3613eacdcd85a352aa8c60008542e85a30d13c26993348,
0x1790c091c4b16b0a8f3447168624af8ba61ae223184e09a3de0f8f01becd84fab3668168d4aaa1ee0005e42a1742d186c6328a486238b53cc6313488b860310643211303dc751c01d8bc56eb410d21a86fad666c27c7b800,
0x3e476367178000478f761a2c04f30e64c3393480030d160690f700048e258b51790c13488a1166307b8f81e43e47734183e2785032667c720732d26ca1a8628ca196ca063b695c838c7e95c26a2f9b115d26c768c6000,
0x898570c3135700630000b531823c7bb0d1749a4349ce1f9015b12ce80e1fd79075380bfc670ca1a0da5a93661b21a40007b110bc9b10003189a4478f761a2e85ac30178d06190ee6ce398e03748a0338652075babc434869,
0x30c51a2622f56c001f78ba63623c583f056c338363265942b55b00016a1a45d31b11e7387e4057de1d4e018c161071958ce1bac999e8ad3180005d3621f8c6c47ace80e1fd7f8ce194341b4b661ca3747932a6b6d4891146,
0x68237e193ef116c61f818c0d8bd1038bf64cfe18689c18823d9c3215e22a841ac956a0016e8b430cc6c47bba1a46300006916a580c50ba63623cc64308362f0731c08a0fbd5b4327f0338652075e21d0360837bead57315c,
0x6cc23c6e8981e4cf1950007f106d8daff24823ca40d061ada4ae18626a3946eb2a24451909a117009880884b09879c333ae084ca8000d419ebfdfc00056c1a45abef39d0c20d8e61d43b2192b51a833dfc2b50010c20d8ec,
0x56c2d434b180ea7020d9ce1f9015fc41c18031c643286362653730d244518ae18626ae006929c0aaa755a8001582c165ad40fefe0002b616a1a58c2b50f21d4e041b39c3ec7e4050f6b3a0387f0dcfe1950b4188c35a9321,
0x700ef8000b4174c360109a1328ad952da2bb170600000d81a96c32a0002d434ab6654ad5f788b39d0c20d8e6180fc0560b067cd20770b5000c60600c7190ca18d89915e9b98692228c570c31357003494e0557843000032a,
0x28cb656086a7840019330d194c84c50b50e6b757886a6541a16bbfb79e2a8373c531c1a47d8fc36cd49978e67840021842a83e3b8348007431316cae55cc1a1d080063623c583f061c1ccae18626a3494e29d0aaef891146,
0x2d5e10b88a7008c30f461a2823189a6502bd9522b184b91608857840005a8c077d12c4f0a04d2f08a2c63134ca857add30d1602704d4fae75159604a2fa4aebc20001cc432c115e001930b51eec34b018a194f09d095d,
0x9af14c6aac098a902d3cf53027c33b155465749b06673a0002484a77ca1c2704d558f14c6b9d0001282a05255aef80018817114e2c4020921298688f8c6efc3a22b0dc2616688850e150292ad8b000161be9111131dfbbf,
0xcca623b8537aefc80022b7acec42a04b548fc80006a30c128248ba784c85df0cc50ea582705a558aacc68691f63f0db3590cc0003a4580e6bd23188f28a48491c4b8048ac370987e4b35908881883145eadd0d4e75c084e,
0x98624afaa709a1f11ab8404ef45c000011ef085ac637e4f02013bf77e0007a3186363103300011e580c50ba170c6e31ac378012e263b15cc221e00008c623ca292116af0a2c0740e6e74b0139314e0cc32dd0d4fc84c3be,
0x31cfc80015d8b91700004a092f483332130c3d18d8ba61a2615384d0f6f00602da7ae1b02a3d47e40003332130c3d18d8ba61a2605a91385b06d1a8df1c6cfde000069ed686e8d86788d40014624423ca292126ee018d84b,
0x6426187a31b174c344c31819057e23849094a9c2684e7e4f620108a1161d571afb0d41b041ad6210f504c8580aea909114670cfc8000f46371703332130c2e9868980921295384d09cc603dbc0456fc83facd78a265942b3,
0x6362d05d0c48b8c3590b801301985ac02456fa5e000085b0586f8e367e1980022b7d2fc8001861e81998db21174c344c45c7e4fbde0402456b69f4ae50d81a2313c0000fbd8dc5c63032045b42318bc4360838c4f0000066,
0x2ec5d189214a4948a280f67303f97d39aa440039d8c4579f786c592b28340734b89a40041b1ca3919e8670002ec5d42d69a38e2c0008b85785a092120c15ce8001762e85a09611ec3631000532a6826a99000f0229b18,
0x43e001cec5c2bc2edf7be53786ee1801e000014afbd11682ec5d30d28a4842684e8b857a23a10022078ee1e20741bc852915249f5a7b4e43e3a9a78001682ec5d30d242e74af0673830c10d0e44fa00134a544a29543786f,
0x8b8579f7be57e01cdd580073a5785a41b6a43903680015a1342715f312045d50790f4f5dd586b0da551d83aa0002b5ce95e2be625f786c114f5c35baa4d4551d50000b2a50c286b0220005d8ba804f5c3d9dc000cd99a0a3,
0x7def7c362ca78714026bd68a000186b0e19c629f14057aa1a845afe7b26617f000376a6cf3000860d60721c8000498a53843ce000af98988e488a33865220005d8ba168d5daa0df0de001cec628b8579a13ab1489f40039d,
0x54235e263063500002718863652c93b956380004831b3104dd5384926e0006bb0661a2da120002c04e4c50b860b130ae93670e35c0008f120c6c5c9371e84c400160272629c3a9f0962dc0018b2c24e8b0139314e4868800,
0x120579f795f88e51490b8f496024ed82707e9a528a550e69a40009413c281699af000705a70e3400da2358005488e829a3a0006ece63e8400001ecc060aa668b81664886e4000040060390700e000b99ea0748d400024986,
0x7ae8e4e725d0002409b98911ea9d588bb7805785d1c18271921289a15819e128003761ec3d04d3cc28c512b357e16441a9484a000479452424c49b9e70944dc0009011f06c338da1bacf59e0fc1b8d85afa1e44050911000,
0x1b5130db1b578cd78d0375000024011db21e00033b5b638000c33058484984b14a6386a0d40001742ecaf45c61ac1448b050005149084a09814628a2f70c09c020033da7e802a2f0002ee180ba85a3f18b0d486229159853,
0x6cf0c0e09780006d8dac2a2ea00186be23141a9ea8755fca49e080009413028a9953e245e180017314e29800124488488b78ce3494f89c13af054ebba09e1b153aca786490a408b70d00c2aa9c142ab0c9b196422e54e800,
0x174b69eb0723fa000a09bc0ceb6889943000504361b67ac44da70677320009a92153235e263064100020dc303825040007f0dc9882d80070a8e0020030460a9019e10028e00004a3502489114654e490a43863bc000da9b6,
0x5231705d0f430c14a0d056040ee03a06c5b4944a191369c8896d0007acf7445bb80002404c09d632c98c8820000488a294621e0ac0489011ef004dc5c17457c7a18609412557a4b13a0ed34b992867f489b4e4450680045c,
0x1448882b8567704803a3a07220f42324707a0016d1452425189110f04e7681580912023de009b8b82e8af8f409412553aaf4970681d83f0a89a52487a0f6554ee1852261d51134f4440009114528c43c1380912023de009b,
0x116228c2a4f06810821a6482e96e302ca90e871a721b1b04740045c17511dcc9fd116888a1913438d390d8d844400227ad90dc8880006c732f596508b7320004808f78026c9ba9128c488afc4728a1282490f056b6956098,
0x17457e238f430c125cca227707f43a4175b2120a0943226e44e71d346b0b89f2350004889b95f28d11ca29210941241eb8f05676c029e505024047bc01371705d0f454e61957a0c13a061110540a48295620923a4c0513d7,
0x1483f87b0f412824a710825551cc075a214c512b34209388514d2dce902e0557b621deb2ea0e4840001375225189115f88e2407a08f28a4842504907ae3c159db00a4742b85646a260102ac46a00015bc01365189145c,
0x1364dd489462451705d15f88e514909860a41050838f4180aced8053ca0a1d23d639a1c98ec6e4c65c41a39149e45429a897b4ad04c91500044d14067438e900004a0920248782b04e92de89da076841080000d020cfe841,
0x2bf11ca292130cabc4e91542014c2a04174e76c029e57480a1eb24f0e40d1318280001282482b496e9c1dba700023c25049120f48c33da518a404c868106ca159adf31c8400009011e12824aaf13a8d5e907f1e8fbc3dbc0,
0x26e2e8480f409412447aa7780514909862445194889b46afbde907b0fe0a02c0577b4a304d0998eaca09dab431c76c3aaf700af58fe9cd8fac746846d0ce8441400011e1282489046af483f8f47de1ede009b28c4889b8ba,
0x504de2e0ba1e8a9de00540a4ab04c0a246a1e83dc251322b1598597a6a8c3f93b2262bd45bdb0aaad0004130ce4ec0007b26f1704804a4baf5e1287584a0022e0ba7ca0783907382705964aca1d4220563367ae72d1a800,
0xa70940045c1744edcc9133fae640002826f1705d0901e81282488f54ef00c33e503c1c8370738270587547d1302698831618835177bab19a291a82b333867599034000f51eb2ca4502910fab334b1f40009011e12824aaf,
0x5669b11a8000504de2e0ba1203d02504911ea9de02b474ef940f0340e41ce09c165583a84c47d74e0015a02826f1705d0901e823de01860941eca0c257322698b25d1a870609c1c1c8e9c0009011e12824aaf15829212ab3,
0x1604808f09412429057558a9051099546acc2c834000e9c141378b82e8480f409412447aa7780f940f0720e704e0b0ea46a0d23eaac1308d4001378b807a09be50e41282489011ea9c2c0520aeab15209814426564a35,
0xa09bc5c1742407a04a09223d53bc030ce9c2c2350f41eca08347322604d31062c975eb8c41a8704459ce8263907286f6d26d866ae446a000a0c5c174f01cc8a43fa44ce74133783962c33c3948a160399000ca8fe9fd,
0x4de2e0ba1203d02504911ea9de01860508d5f7bd20f65043fa1074ee6452425650acc2c3da5182b0c73264d8be06841383a395cc8008b82e848098134c41688c40d020d6fba70004ec89be97ac1c9cc8000a814908210,
0x11ea9de0186594b24520ac566c58298591a8b8c3545f05000025090732f61ea88b26f1705d0f411ef00c304952226e2dc060ac3515789d5948d44cbed83619ce734e6c23719e0dd84a001942b33308d4002ca0e81b16caca,
0x500020dc13378ad0001a434ae6da34583971f400425094241ccbd87aa228459378b82e82488f54ef00c32af0502604d3161a8b8e0306a148acd678590d02094a2c0000128483997b03d2129378b8f943a3d511422c5d049,
0x120e65ec3d511422c9bc5c17457c7a04911ea9de01867ca1d1600340502604d3161a8b8e0306a148b3d598680b2ec1d7bd32b20a0000901e84de2e04a732f6212be5568b003a3d511612447aa7780619652c905029159c7d,
0x8b82e98b0d45c61a8362d68be4540004a7b012557ac05800009bc5c175019f68d4134c59f68007aa22845c5c174618248a4158acd8b0530b23514a2e38be1a9600007aa4de2e0ba120f660313b1a88d5f68997da0021284a,
0x1204dde02a71e857e2e3997aaf604588a84a0a03abed148acc298595800d1d2098134c41561915c01a83645f760ebde99595800002cbc01481d44508b8b82e88a8ac5a6e90e01a582d161d20008b906e099ce395161d2000,
0x3786ee180f4000495d7b92066f4419800837030db3990001b03508b114a217a2f10d0209d82962d41653a27224a0cdc93d184a002282c658c0003f86e5cc0a00018684824982b1b09429450c5055814a2800030c1282488f,
0x848249868b8282e64db1c1820104001865810904930561a2e18d94828c488b013970f13024bdf0d41b0142c613ac2e338ce19415c2b3091362c18c425530b35e2ba111063839a875e2e64d21a51e8d71af1b41dacb163000,
0x2ad1114a0838880002a1863830406d36e3381ec24c44752928aac4400012824c7f9031fc00305818c70338d86b510c000520a8619869392c0128249c134b041a636e1b110daf1bc5cf11222c463d045c9920c4144b222000,
0x142c258c8ce198b863f80030cb021209261a2e16314139c1d4458410f61e982b1b290490a31222c04e5c3c4c0941263389c612af0672e1198c6450b1818f10ce0c101b437614b6e67e361af377340a9554854332aae3f951,
0x11651891160272e1e2630588815c2b2a98da27185ab719c3283f86e5c8319749ca852704e2c0c67237622000899041b70dd1b0cfdaf1a08520005c07a8fec6184aa819c31d708cc886690e0c6d6e636a3680060a2e18d8a5,
0x6131b46709d64c1040004a0929493182405ae3cf41174c245c000b830c129563190a4331eb2db0e91b400186580b182087a61a2e2120920eb1104eb0b57432855319888000c32c0848249868b858c1e8208758fec60a09ce,
0xae15a12c25000b00c30417c41b1ea88b84824982b0d170c6ca41462445809cb87898125653f1138c2e338ce1946542b42558c000c32c084824982b0d170c6ca412428c488b013970f1316307a0f6106221170dcae0528a1,
0xae159ec8b0138c2c670ca5f61a14b053066aac19800760a58c705d6040cc9296a4e60cc000928cef044e3c100024852c5b7821596300058061820be27ab0904930561a2e18d94828c488b013970e1256309d61719c670ca,
0x170c6c250a5142c24672ff0fe6d57a8c758cdc9af2893421040030d171042061c184a0006eb7567edd4002ac6326356300030cb021209260ac345c31b29051891160272e1c25049082f55f108b1141a8364250eab198c3c1,
0x1240cdf787580a506128da60ad898d9462445809cb870941058c0b52d5111848b01388e603b0b32c5a80009280a33863b265fe2743fb75888000c3424124c618284a09319d4989c13a1fd84b7518e5a80044c30d09049305,
0x6c50a58487a28c488b013970e1d4b547f8862d621800124618250b01388e603b0b8ce65a1480030d0904930d171015f787a8fec60a0c251b51318284a19c31d932ff5c22704e87f198f1a21c2938310c00186580c345c424,
0x63031c6732613b015f79411b51317fc4436ac71b90e68880005c18661233a120927de1e982b6228c488b013970f1318d84a142105563190a4331eb0725d6bb4da8d3638dc8df0410006196030d171090493056360cdf7c05,
0x558c64290cc7acb6c3910200110cc32c0848249868b860ac6c19bef80ad8a14b0919cc984e94184a3683d14828c488b013970f13025049082c61158c78885a8dabae4c4ba4120423b67a081042000c71b91be2d4000490b8,
0x11ee6d0fac91e42604d34560a0002484a30cb00c504d61a23c482a7580000c304a092b021230561a248911462c04e45c387637130a403380afbdb107a852c246732613b10c21102142ae11587f4a4eb8122c00002e0c304a,
0x620b3da28c4368719aa443000b262c34b39710c000c81a8db421000580a7c4845326f171c03e55681d05d08f781058751ce8603b182899146ce18280026f1705d4161d423c48189204acd829a560a00153aa109840800090,
0x8870080f06e82c3a964bab31829159b2a34a2610fb321e4eac0045c17423c6a1cd62c2204d2c95920016029f12114c9bc5c700f955a0730e823cc49021742d1e030503c6f2180ec1be38c212e380c1a8522b334b10c4c09a,
0x2b215dd83a400022a2e0ba16824047bc022650609ab439c39072c2d1bf1620e06d6d2290db0da69ab6c4c0cd6211600045c1742d0640d46a2c586d09a1331622c000580a7c478907004dcc49028b82e9e04537ca1d039ab4,
0x780e0229bab749009f487a0f650439ab40dc3d0e69c182c3f218b581486d9942e45be319d2000756b014f88f120e009b9892051705d15f168f022988b1141d62c3ed148acc2d0597482698b2a41a8b8c3506c8bef4dd7908,
0x8a6e91f7c052821ec47b8026e6248145c1742d1e007522704c720e5757070522b30b4b503fa2874ecf16a0007a4b50260ac548b50000907de1ee2e0ba11e3206a3165f02683f93b5a82b1d5800580a7c9bc5c1742d04808f,
0x134e9d883167aef486205845ebd81299b466ec018bc0000b014f9378a6241d23ef80a1ed6a45c174e01f486e39a1c847989204f0201bab148ca15985a3b8a2c5618e64cbe0683c00005049d9c185b0c47e3ab000b014f890,
0x150fc5f880014a285643100d11863080011eb01e004d7741b0a412409e1449114653ae182b0578aea814388b1362c04488059a224002c08a6a7ca288f1204ddc0447168624af8ba8b8409d24057de1ed6a3e90e41b9e0098,
0x8a71854e3390aad6d503ec160ce4000e5340ce59c800898f002784d0a2a9e3108f314b02298a5142a818e2a60ac8a0312948c2001e018a09e13428aa711ec35604537741b044a99898f9439c5753d1858c26e538c59630bf,
0x244e18528a18b6b41530560d01894a461000fc43a88a78013ca304d0a2a9c92148244e1a2646211e6296045328244ce733913aa782b060540ab04d8b0154a71f62ba6b66d8d032d672002263c009e13428aa78c423cc52c0,
0xac154310bd53c276018740d8e81293bd29c09d183a0000f002794609a14553924290489c33f111eb004588a0eace5de06a0d91854e0555402714f0600aea3c343b052c175d79250900f923b3900013ca304d0a2a9c92148,
0x31413c2685154e23d86c6229049160453244519c344c6730083d07b740c614e0555402c2022cd17c1fc372ea5d62183518f4fe218003f17806299cc020f413ca304d0a2a9c92148244e1847b0d2b8b02298a5142a8153319,
0x54e23d60086533130c530d8c4e813729c16ac5a16c167d82fc5f1a01c6ddd96b401b6e80003f10ea22845bc009e13428aa711eb0043299899188c545314a285502a60ac1893e294106b40a09132f104d958e4740001f8bc0,
0x13c2685105609d200860005189104f09a144879db406015d000078013c2685154e23cc52c08a6fc443299898e82013e90f65055a06e1e87060b0fc54c9b966aa600013c2685154e29450b4454c6b15300078013c26851,
0x10ce814cc4c8a6fbdf63e90dc1c83d4626c429450aa06201582a8bd53ca25464035ec2b4380c562c2f8cd32881028c5680028223d86c6222704c720e56569b85ab167d82fdb43ec001188478a5142cad9db101b02f5b432b,
0x7806282884f4dc248a5927120e754cc4c622490a438f622001e004f09a144c52c08a6a9c9208f2911898695c26aa9a02bef6c4219d0299898fb1f486e15a9b96726e000a9a02bc009e13428aa711eb009218a61a5709a948,
0x330c097e8cb780000c3131636295848a111422e0dc0c7327386d19c578cec518e4850d31ad8d31f2d85e000011422cc31c038303cce3446863d8db34c57828d6000011422c5d8b97beb2036068104bcc6a8cb600b20002c0,
0x7321b03508a1161245b2c8154f6d8605934c81d4b4110d66d4db2ed6c0d28dd9a60002e58cac859000045b111762e44931b29051892122092e18c31317863445b0a5142c258caac5901d5e02c08b6aed680560d41b034292,
0x262345ef86c7329b8d30b013919e2b9a484cb01039a6000619888bb2622485cbdf7321b1e031819222d8d94828c4909104970c2d96509d8ce1582bc57348f64d31a6000738db40f4dc001a50bc864b00001861764c45cbdf,
0x6c2e80000740d8b6d53000124fb02b057348ee1a509d7400002494624424a3389d73a1485682b048e4887a09418061f600049a91ca80ad000ee15485573a00156343338b000008b6222ec5c892636520a3124244125c3186,
0x38303dd0462740000494677d82755639d0a4fb0000d116c6d86d2db6be6f231000622344c30bb262698e040f172c245b08a124f018c0c954cc6ca414624848824b867865849d2c0740fb02b0575502745534a61839cd08cf,
0xa80c028001a22ec5b35f6043a0dab6065600188892172f018c0c91146185d93161231dd041b81873a313a000022d888bb1722498d94828c4909104970c4e8b0931786f005b186114c6064aa67d8159ecb0918e698689c0,
0x6c2e80000551a22d9ee99e85ccfc6b1a06c2d7c74bbd0003244508b17306e0639939d189720c76720006488a1163445d8b638103cd233e36d189720c77e2001a533e1d63b86fb6067c000a412400ae481582748050400009,
0x440509722e119ecac000d61922ec5b06a656638a129643c6d474360284001888d130c2ec989a61242e5e0318672702078b61143255308b636520a3124244125c33c3612e806384d8c4a95633bd13a2aa33b3e61839cd08cf,
0x8223a8a08008ce180c894134909a071b681c001888bb1722498d94828c4909104970c61898bc31a222c453c0630324d307567270207ba016027233bf154a015959b68c4b9063ba000015c5b0c954c488490bb67c39cd0c32,
0x1764c4490b91a2e81f0b990d81a98d94828c4909104970cf0cb093a142c655605281c276283d6806b60268860c03586a8a300aaa02a9414166da28000092b00e08ec4ed0c8ac14d3d44c09920c41600829c5d48a82c0040f,
0x244125c33c32c24ea33bec13a13515aa57b2155f60006222d9d01861764c468be10d42e5848928a0c6063aea0e6325cc86c636520a3124244125c33c3594276338560af15dec84d3480a19f28a36cb18a08aa416000c3311,
0x7321b03531b29051892122092e185b3098a0c60648c75d4c10398d6416fb02b0577b2f74e089d81ccf9971b67d8000688b61cc39cd0b6181c001888b67406185d9311a2f84350b961224a2831818eba83986c636520a3124,
0x1764c5e18d11722d824986740f85ccbec1362718c467192a959f1b681ecb9960ea1dc37db03ec0002ec5c892636520a3124244e182bb187321b0688e61ce690d0c0e81ea9402942440a94001866222ec98892172345d03e1,
0x6222ec98bc31722498d9247d83494f84f00a520a312270c2186896127429450aa0632ab1640560c41d4e029e4f91854a40f13a9b8e09b5686366170d6196dd073c327404c0f515546692c122c80007e10600274000049311,
0x672f7d8c07514a285502ac0ac1893e2c80005849d15c26ae109a80011422d888bb262f0c5c892636491f60d253e13c0294828c489c30d116cb218c29c192155532a01602714f4570ea70207b2b36d189720c75900004508b,
0x2c24e82b05553ca75d029c13a28601ad86323586a8cb146504db158686361ba0e78644c0f515546692c12158000518910923823b13b4322b04c0f5158000c45f61351762e44931b29051892122262a7c27b8678622964399,
0x1ac6de173bd000249888bb262f0c688b916cfb14f84f26ab21f0b992b0a804d89c630a7864aa567c6da07b2e6583a86f8ee6c0560003117d84d45d9311242e468ac87c2e643606a786c6c920d253e13c0294828c489c3086,
0x558b00c88dd5ff0b8438d61aaf7576872590001888d130c2ec988b9124561f79c081e1d58d94828c4909104970cf0dec07a6c519d4989c13a21c3fb09512ef450ac65eabe067ac6000618688b916cc60648c777a1c976adb,
0x2b0fbce040f0eaf0dec07a6c45845b13a550135640a1630aa464bbd10ebfdd72eb0561c9c93b0234121cb2742d2468003111762e44931b29051892122092e19630570ac344c31312b0fbce040f786f60e08750f4d885b319,
0x80e8e5fd19647200163311172248ac3ef0ea6185d931786f603d3626362d98491a13afe867a74142c61658c90dcbb48d0006222ec98bc3172c65561914e8001888b930c2ec98b09124c6ca414624848824b8658c15c2b0d1,
0x5d64680009217306c6e8d11762d84e09d0cec720eb3d1b83587e3616380004931117306c6e9587de1d45d9317863445b4675262704e867639074e58dc1acd848d0006222e4491587de1d45d931786f61b131b58c4685809c,
0x16c33d7607245700c508cb632c64000b9176d88688b618e34d7c2ec0dc8e40040f6603987e0f8686dd0d60cf7acbb0391ac00061824b11172248ac3ef1764c5e1bd80f4c6c5b0754730308d31c7f49d050b185963243f86e,
0xc445d931786248ac3d8172fbce09861a2469f087a6c4c6c5b09c13ac251cb193582858c22b192bb1752eb1ac6fe0186736a6ddbbaea00103d981341f019c00186558148d62c0338369a20fc1c8d7cd60001762e58d8d1,
0x4901a0daafc6ee32dbb80075cec0a924649010d24000172c60648bb16cc65159345d66d58c80081ecb873067000c44ac0bb262f0c493d82342e4c3309472baa33bef3823445b2ac4e8fe8df34a65c368ce3441f8391afa74,
0xae1595422b348bada507f6eadd4003111242e45db1b4e82858c0c92b04c5e1bd823461984a391a2fbce0aea0ce520a3124244125c34670ae159f087a6c45845b0e66943686eb19154c3067aec0e41b9e32cb0e0f6c2e85c,
0x5d6de4003111a22ec98986786248ac3d8172fbce0aea0cec6ca414624848824b868ce15c2b11a7c21e9b116116cc251ca74142c6064b776ea2a9860cf81cbb1a50720dc3686ebc6596de4380cb7b6bf02e85c0d092207000,
0x61833d760720dcf19658707b61742e2480d06d57e368196374003112b02ec98bc3124f608d0b930cde584a3981d06e060da6beab19d99c676000688b61f8391afb5f0002e4493ef0f42edb131b16c26c5831859c3243f86e,
0xea425f0a033ca00a2ea4d75c0c8341ea5a24c0ac000526a243fa89000c44ac0bb262f0c493d86f22e5f787a6c4c6ca412428c4886896116c124c3386234f8584c0e47306e060da1bac72338560aed7d9eb3b1422a98c0c9,
0x79020de40000b2661edbf0001170af0ba594fc04d0d462cb28003111764c5e19588486a09a958000c445d9317863445c96127424891146636490a41587def61b13791baa806929f26a1902788653ce81c30050aaa7050a89,
0x4120610480072517526a470760ec0019c324d15ee19f33e0004895e8b8c405d04912c128d40902044d46a3c862c2658a3f05451d42bbc8000c76040cd26a000e00758b82e82489112c3518b099628fc23a85233cd34df908,
0x536265e4000122258ca8d062c2663ab4b34af0c0036f6e03901d80030c5604884a3504dc5d8ba116b28e01c16ae1ee2e41611457a2384912c24081202242528933107902698b2c41a86f20419f55a8242c3c80000ec04a0c,
0x134bec9ab110011705d447242128248d462c2658a3f08eaa8829057412fc000158122128d43c81306189b8bb17422d651c0382d5e2e41611457a2384912c240812022425289331d26a0ecce0d81b2824d23c36ec368de34b,
0x116b283a88a8b85785d84912c24081202294499f8408790b8c3506c6221621231d26abec41bd47a6666120001202604d31055aa90c90567b70900015824c2584894a0946a09b890404124813f01766197195e52442008883,
0x946a09bc5c2bc2ec5d4470922584810230c22c452ca0ea7020b42414c2c58c0c4190c75e18df1c6cfe1200012305825090404484c3049294499ab83b3383606ca09786691bb1b61b4b85bc0c6786000ac09130c128d4137,
0x378d14ce06f1cc3c9a4baa2a8645393562d870c0009130c128d445c174fa439aca0e81244b0902048083d07b0dd0218ec037ac150cca8b546f6c2ab780011705d3e90e8578251a81202604d31077c6146247963a000ac091,
0x9225848102404484a51266f0ec57182b04e1a9cab0352e165519c37ac1482ba096060004884912c128d40902041642986a8b82e9f48730e85785d95f88e808c314a130269883d777cab4620768ee70dd83d33844799c390,
0x594c0c640d4630c585309a132fc16c0770ee000ac0910946a09bc5c175091f48730e82ee23890404484c3049294499818a61628adeb2e30a81499520913215d52303000560489860946a09bc5c175091f48735941d05dc47,
0x86f0ee1c43a8730ec0014a24ce68ea1d56f4de800158122128d41378b85785d04912c240812022944983bc1b826ad09d8e47d22c60e08b114fc03b8002b0244251a826f170af0ba09225848102404618a5126848fa43a073,
0x5ba1d0372ef40e3347386f1d4399ab43b0011705d4160de1bc001b6338d14738ec6ec39c000911751718b0d41882284595e28a484c31c05361ee0b06f6f46f21dc3b0008255685855a0004814524261a1b43e33f1397243c,
0x404484c314a24c2604d0b1620c58620d455b0ed7186c02281d7a0e719a1bc750e66ad0ec000ba8b8c586a08b1766197186a188228248753801bc73991524044088001222ea2e3161a8579880c41162ec251a812061a1dbe5,
0xee57a2384912c240812022425289329b30a6f008a090a46715903b1483118c0110002445d45c62d058af0bb12c4082c1a4548dd82b8d05650b8520d96300ec6201100022cac0910946a09bc5c2bc2ec5d44709225848102,
0x366df5be1d93b2000a5126734754ec37b73400048096094124562af348618e0b57123058a29216f46f0ebb486ec3606e0cb6fd0b87f99e8ea694d8b7f2006cdbeb7c3b30dc001862b0244251a826e2ec5d1c16ae1ee2e416,
0x6ae0444c8ac55eb54d20830fedfc6c1b5076310ecade3227640034868c369bf8001221244b04a350240810ac55e6902c1861762e8e0b570f7170af1452423118c4377d4a006685785d1d46f0d934ae68eb9b16fcdfc7f900,
0x548df40006c0d45604884a3504de2e0ba82d0ec450772bc1244b090204c60378a436cb584186b36a044d29856962b0713486fa00024a8d564148088002b0244251a826f1705d1c082c1d61d88a0ee2ec24896120408c31c1,
0x24cdf5f2add4fa1d0352d65e820c35af1196764d29857362b0de2af3490993e800094125592a20a415d049d90010ec4508b2b0244251a826e2ec24896120409011860ea700ecae30d41b1be8c45f620dea2d62101504c857,
0x28a484c314a24c9f4640d4630c58520ac62876557859330694d23d3736d18419cb0ded34da8d81b83942137184c710c8adc51ee68ebc35868759b8800876228458772b0244251a826f170af44709225848102404484c314a,
0x5843523bbc3000228ac0910946a09bc5c2bc2ec5d44709225848102876dc45331868431064075381059e18df1c6cfda1000123058c33c3076d5e170d97860021d88a1161dcac0910946a09bc5c2bc2ea2384912c24081202,
0xd4e554b9c363a0022e0ba7d21ec3731d63a0003b958122128d41378b85784818612c22c4534283704d5a0e539cf0d9e41d6e23218c06f148369a6b3c000390af06d1b06d9b32e419adc40045c1762e8488961342c58b2c4,
0x6302905d09a62c35058b3c7d21cc24896204808c331d5ba1a9e78530b2615e9c5f110c7400158122128d41378b82e83b8902bc261880c46302918a09a62c35058b3c7d2ad0398bb0922588120230c5289331d762b8c15827,
0x5babd1038cd1ce1bc750e66acad00033c2b0128489a81208083b9372bd1704c310188c605231d10af3c5d314134c586a0b17d2ad0398bb30c5289307a762b8c1582772a70d8e8000ee5604884a3502409b95e8b8261880c4,
0x1762ea2384912c24081202242618a5126678fa43a2b47ac150292090aea904cb2a3b2b882cbf2546299710002b0244251a81204dcaf45c174cf1f4ab40e61d05dc4709225881202242618a5126130269882ad62c3106a31d,
0x6f4824d81b2338df9bf0002b0258250491226a0482e27a44de2e0bb174808c314a1302698b0d4568e9dd8bb4056e9c0045c1742405d898134c586a2b47d2579f786e0f6e9dd380010621d68c77568000ac0910946a09bc5c,
0x2942589331859cf184cb143b26390080030c700e0b571230584b04a092241e907f10f1dc418750f2808a2921294499bf09962876429859520a315199c31c8041daf5158645e6b5700012901186092528489267b4b102c1a7,
0x2bcfbc3a8bb20461a3ba0152b1782c45e0005604884a3504dc5d98612c124482e27a421e3bba72bcfbe2e0ba88e4083fa0114cd5e0dc132761b4728da148d2da69cb402001d3ae22b0244251a826f170af0ba88e24101121,
0x520264343143b2b7cc71d90005604b04a092244d40905c4f489b95e7df1705d8ba204808a51260f21d4418878bc3206a31862c299f80ac79afe900a8e5f4645008000f61fd7c2010005604b04a092244d40905c4f4843937,
0x5702804b09c128ef08f120a9d538002b0244932083ce570a28d7532c1a2615c000560a509112c498251a81204dd0144717457a2e2e27dee9d009d9762ed015926000fa425049120f48909860f61fc393d60a8149ed28c,
0x130ab1908492bf11dc404d2bc228c32c430a3d159c1669cad4e70a433e2c95a80053248c9180053312e258005322504a0002b812c282a7542a644912212251948c53636490a43865320015395c0a012c2708f120e0150aa1,
0x75e644acbb00d8a996f0cd4ba714e8b6456a0014c8948b82ec5d4631202d60f42d82c37d488005322504d0988b85785d8ba8c62404798645020d5f8f469ccd0ce99f00112c91a991281ec5d0bb22718e2e09a62c35025090,
0xd82602495f88ee20268bb1142404789f56616448a281111cccf8f434acd0cf8008969a9d795912200225923532250480bb130c8462291134ef8252ac09257e23b8809b170af0ba11518cc30752261ed5a89f566164cfa94,
0x558334c8b645bc7152e80053312c9189409257e23b8809b170af0bb17422845c6312023cc3098134c858b0c41a8a455aadd0d8bd06699f8102915985930af4e3b99f00112c91a9912918c5d45c134c586a08b2bc6195aadd,
0x5289755a89e64c974002991291705d8ba8c62405a8660a00004a3215586455a80053312c91894092228afc477101344fab30b21d54a0531742ed9407b22667e2e15e8c624047986094a902bbd40d8a98632914ba288e8b21,
0x89648d4c8940f62e85d91333e1402495f88ee2026c6312023c2509f144acd2e88354e3d15f89e64cabd5aa5d000a662e15e8c623cc334e7366755380089648d4c89409257e23b8809a27d5985933e140510751762284804a,
0x1648a1508f4588fa84c89e650acd578c60b2a8cd0b7f6901bce725d00048e2e0ba88f0590e1ce0088915080089648d4c8940ea140afc477101362e0ba11422e3188f584f4d6a8740b2279ea2b362c2906a0b281466459000,
0x1286192e86f33e1402495f88ee202695e17718c4808f09427c512b3642ab0620527a820c3fadc0d4af87a39b54e695c30008b85783a06c5b21bc0044b246a644a19f09257e23b8809b1705d8ba11518c4808f09444c3da5d,
0x7d431066aef33e0014cc5c17518c47c1666ca847515c00048e25894532e18c325d0de67c280492bf11dc404d8b85785d08a11718c47945584f4dea06e0b20d22a2b30d42805210862c2086a2f15e90206699f00112c91a99,
0x128124afc477101344fab30b214ccf8bb11422e3189011e618253af528e18281151442795ab2670c000481860941244c09a2b2ef95abb05c01b1c30005322522e15e1762e8454631206192e86f70c67d140830fe5707a2e5,
0x134c85563be62c6494b0d45c81a85900089648d4c89433e124afc477101345d88a11718c4808f30c1284fab30a6165c30834ba1408a8a213cc99e62b570c0014c8948b82ec5d46313026967b160d435171a5d00112c91a99,
0x1a88d5479915d06f2183631bef300009409b1705d8ba62c3520347714861559b800002505d88b1202612eb215a0310522916360014cc4b2462503ab8609257e23b888b82ec5d08a11718c4808f30c129613d31641d02c898,
0xde9a8cf84988ee202688a11e1284fb865662082cb1b75ef502304807c1492384800112c91a9912867c2495f88ee2026c5c2bc2ec5d08a11718c4808f30c1d5c30b2106c6c28380132278d7ab364cf30350788fab8d538c8,
0x11422e3189011e1284f8a256614c2c91513cc9957ab522a00225923532250c33cc0de67c2495f88ee2026c5c2bc2ec5d08a11718c4808f090f4c2cab3140c586a4065ba2903505052c261df04800048e25a9912857cc33cc,
0x24712d4c89411422e3189011e6182504988e57c5d95e8b8e202699f79812041b1b0a0455c009913cacd932af0b31f551aa70aca3cc8ae55e26f0644306c637e2e00089648d4c89430c67c240836361402495f88ee20268bb,
0x2c04e4c50b81330555987550e16492b92006f30e70f2860d145e380000a663192166a848cebcc00048e259452425749b1da0900014c8941342623189011ec4df40f482ac5a0b0c339c3ca18345178454000ca198c004c800,
0xa6a902c9a5528d490a05634203516b9625e60dc8baf2b2118002991282684c45c09118c4808f30c12a0ac163807387934e580d145e19f000684de1a06d4c6c002991282404c09a77d1723184811efa03a08a092c848a8f4,
0x2426182504913ec4dc013a2c22e468b161ac34d7987533e6ecde42a580d0c790ed432d50038c900ab90352d208c1342300053312c4a12328a48425090130b01a18f2432025ca8263b41240380513ed307689a77d18cc32b3,
0x8c60004a30d61a0004a4648c80004a4308600014c8948b918c2408f7d01d04509030c12824898134ab0233157a6649908b91a235464af333e798de42a580d0c790ed6a8118002991282684c45c8c612047be80e822845890,
0x65000091a1542a00091a144280004a3306600004a32e65c0004a41082000091a1c4380014c89f13e00091a114220004a3f57ea0004a3226440004a3216420014c8a01400014c89e13c00225c528a40004a1132260014cc63,
0x694d280009464cc9800094616c2c0044b4ce99c0044b4ca9940044b4809000044b2467b4f680024712dc4b8900112d2a25400112e2a45400112c91b887100004a26c4d80004a2284500004a3fd7fa0004a3206400004a328,
0x112d1f23e00048d11a2300112c919ec3d80004a3d97b20004a2a054000225923702e04000948f71ec0009453ea7c000947aaf54000948cf19c0009453ca780012344a89400123448890000941a43480009468ed1c00094,
0x25202c0500025201402000251a634c00025216c2d00048e25b8570a000919fc3f800225bd17a2002259233c87900044b246768ed00024712cf29e500048d02a0500112d1fa3f000251562ac00112d3426800112d2e25c,
0x251a1b4300025159ab300112d28a5100112dd13a200025167acf00025169ad3000252034060002515cab9000251de3bc0002515dabb000251f13e20002516bad700025218c31000250be97d0002518730e000251ec3d8,
0x16a0014c89412e25c001234088100044b4829040044b4cc99800123896774ee80024712cf59eb00112d35a6b00048d10a2100112d2aa55000251a2344000251682d0000251e83d000048d01a0300025158ab100112d3526a,
0x1285e0bc00012914e298005326bd4c8001286e4dc8001282dc5b800128bf97f000128720e4000128770ee00012819833000532251dfbbf000251e13c200025034869000250600c00002515b2b6000a644a0f71ee0004a0b5,
0x33219c0004a12023c24bd40a4ab02446330c27c512d616b0599a98a1706fd59b4e33a6fc000940ce25000094580b0000094782f04000941e83d0000948fb1f40009446a8d400094420840000940680d00044b2468e091800,
0x30c12824be80e81b8233d480219c4fad60d46fc5c8d11aa35a2a3160ea279802af32a6fc0045c8c612047be80e81182488a7a90043389f5ac1a8250900a4ab05106e116514c30f437e2d60b4541706fc000488c623d8abd3,
0x1201dca80504c134ed2b30a66382c9a5548aada92143443849500d6948b5cb12f306e45c8159722002318831102604d2bf09024047b211e9055141cb1703319bb151b827da73507363a0740008b8228458488c624047945,
0x134afc3a0e81723458b0d6722c5464aef33e798de42a580d0ce58ed6a8e44001868b86fc7446309026868b161ac2e4b093a1062204c2bf0e8241df08b11e5149084a09227d898d35e867cdd9bc854b01a19cb1da865a6354,
0x3060004808f18c65c34a821ca15d9faa934060c0008f8c61204fb13120afd520a216aaacc71a00d2cfc72a2d00027c418488c624047a2882b0a87a0e539cd2c331ca144af9c800037e2203f8838b81223189011e61825098,
0x3142e15985301a3d1169835ca278653243060002446311e4860ab9b396730cebcc43200c0680013f170dfb917206295985317023e318486262204188a1206182504945a279922af19c3295aae81443405a9835b65d6359c8,
0x32ca023abc731d12c000520aea01400001aa35976a3800012231890558f98c8c4b00034447c6309027d89890092afd8b0a21acc78232a256468e171bd37a0002505331caac2300013ee44df8881071702409011e129c8139,
0x6a80150d1e208c638d298229e885d293c2fc7bc9e0008b86fcc18d135ee44440838966f4de80009118c47c1582c72cd7800090228df8883068e06888f8b918c4fb137221fc4189030c1282489e648abe258a263c325532ed,
0x4340240381b72a014f002b04c134d2a3c6a4d94c00c71dadb4c18001a25849d09f09118c4808f092c586b0d38150b87113c144c78232a256468c9e000120d29a608f28a484c304a092ef9603435648650b8ed01201c97018,
0x11f0aa160e52780004808f4506be1542c1ca600000d019aba0f00007226fc3fc5c1161223189011e514909860941244fb133064e8b08b91a26bcde8743766f2151cb6984f04f32455ed28d08e21c2a8a1705333a35865a19,
0x1b83699bb4c1407bc0021942400cde8008c612047b1511020c482c413c281921e001a344d793c396802170e51c4d290000011f18c2431312012824aaf648c54c3180272628672b301a65d519a1278800e434733a03400090,
0xe87bc9d0b91a2354649af63cbbc9e1bb3781d4e5c2e1c4d284f316346292050cf6d4b78701754328690b81b7220023184811ec5424b13442a89591a3346000299977b8884000488c6240479211e9054d79cb3984e6181bd,
0xa701861890642ef8252ac7d0228908493790c2150bc1bed14f819c1e4d5062b0056aa508406235aa91ac8e134401d0b12a2568610292f1c20002504900e014038008b8228458488c62404792130c6fc3f88872260d8aa00,
0x2a611401a452809358dc157983e4e743008a0004809864226a2e46309023df407413ec4dc888a1166198b0c31a6b8c352cf104384cfaf340e335800e1000e444f88b30c23e2e463090c4c4d3161a6b8c3509859e20969bd0,
0x1bed0c001860940e5603436a83b5600001c637db58390002404d09877d1723184811efa03a09f626e444508b28a484c304a092c84709602726284c8ca5661d4413260a6a1d67ad054816435125122b8d2ab928ba0e4638d3,
0x1341149d1611723458b0d61a6bcc3a99f3790a9a18c95c81a9e80531c2b4d8d8e10002404d09877c5149084a0927862e829760900ac85975e3840004a09202403b9509a421520567b2ed4219534e6c6c002c03803c9b1b43,
0x8602f07080011f1723184813ec4dc888b120618250497d01d070bd4802b582906a5582898d8d11acc584f32455e6558d80009118c482e316a31c6986663e3384f3266360022e46309023df407413ec4dc888a116240c3098,
0x59e1a89780063620c47c5c8c61204fb137222284589030c2604d2cf0d45005c8d135ec586b0d35bab903c0c657e6f21534308a0004189859e1a84d08f8c61218988a11624190ae31a6c585c0cc5b6500709bc394e6ca0000,
0x18634c97ae38e62885a86645a00022b1b10627dc8c5c116120c304a2726285c2b30a64ac97a2d8ee1ac672d95c01d51680009118c4792182ae6ce599d66e6f47c92b00023e3184813ec4c481bc8603846fc323e034c512e3,
0x63c118648115c81a8088001b83e874b521f40006898659eb00350c95c84bc0004563620dc8c5c1161223189011e12824a2d13cc9157ab51442d4330ce194bed1680008ac6c4188f8b918c2409f626e444589030c8b4d7b16,
0x18eb90352990eabd1788cb83c00047b1e83c6546f9c48eaf1da61a983c00068986094ab1679910d508cce0ed6a832463ae41da0022e31b45a344d784510623e3184813ec4dc888a116240c33161ac34c9e1cb85c394978a2,
0x3720440045c11412048186636115168d135e0444f41e1da4f0e5c2e1ca38c7134a83c0011c0d50d6b6c7680012023c2504902227957c5c648c6d168d135e2e4228838c61204fb13722228459860e86f2151cb1da28a0f0c9,
0x148044000838c612047b1511422c909602726285c0cc5f63391681182a72d9b8dc1f26f51680010612231ac45ca1ac3aae045a00045afb09118c4808f28a6f2180e11bf0c9a08d3626be45206a7b2b80cd075374a912ab6a,
0x4a915c871fc1080023184830d171c8c1e45ac58d788311ec544589028a484251bc8610a8718df1f272da081185c34066afb1a6ca17c8a40d4f657019a0ea6e92ab6a2e06422916648a774131053b45c000083116260a02d0,
0x35edb4729ce69b0b46d0df6a8210001af12023e1842a1c238c6f9cb6dadac6836d000330672fb5c00020f3918b8228458488c65149098609412516b162e0b123b86b19eb803a8845b30f52aa51310e241283005e011269dd,
0x1223188f28ac4cd18d30d70297a25a2a61d52c1a30011723184811f0798a88a120128248847d0f4c3a067130ab19099232400047bd480219c338008b918c2408f83cc55c888b1206184188413c2804d324626308632e0,
0x75a8e8b38360a6f99220982a01558f2d37b2291d68008c6120c90d162d170d788f83cc54648d51725849d39111422c4812130c1d0de42a3960e56009863d0b87134a346292050cf6d4710702ef0eab78baa1a43285c0d8e0,
0x8c612047c1e62a648648d51a2240d7bad13c2689e1cb0730b8728e2694eb4000838b918c2408f83cc54c90c91aa3445c961274e444508b28a484c304a1c0b1035ad94b41d43c2580600fc201da4a67840200772a13421a5e,
0x1101fc2446312023c2504913ec4d598537aea2c4f09a31cc91578ce194ad45122b5981a5609d3394d35a58fc1e4731b81d30001223189011e1244545c83cc54c90b91a235464bad7d01d033af313067cde42a686eb40045c,
0x7621fc441d362a33190898394278502af15ec4d59b2a18c14ccba578a8ecd45aa30f41782bc747ac96c3a03a4a478404003238e4d0216f4d85da0abcc6b43c88e0002e65d9b2176000f5d618540e8f58e500075a628b03b1,
0x1a633d94355148399a2215422260071ca35c0380008f8c61220ac021206182504913ec4cb789e134c9157bf256a288b780009118e0b0f81e4c59668d3144d61998dc2de001d68488c624047945242618250492c04e4c50b8,
0x32aec4001612745149084d00e7841488623800159bd70a65bc003ad09118c4808f30c472013e90fe2207a4153985bd8a80e14026989b2a18cb7c0700009118dd6c02120fa47a4168603ec7c0f22426182531659ace06e358,
0xa826191479188038003ad01c2ec5d4021101262395f7101363189011e6182516f13c268602af3fa0d06000075a1223188f01c345f4874238ec5eab160fe2206b16f5ec27c64b1501c0004808f0941244f09a648abe01bd6,
0xdc1cca29862726285c16f0f715195098642330603376663c86000011f18c24415120484708dc1f2d40de8fb180001ea98a23900a0100075a1223184901d11caf8ba176e22013e909a1fc4407439a300502cd7ae72852053,
0x170330618f21f0d68750e66703707cb556e0338618008c64859b8dc1f26f46180011f18c2400e7d0241d6c021e9054c309f6263020b3161e430c698fa130289f90c0000cc9998fa1f400047c63090039f409075b0087a415,
0x1e4c89908987a9004338523323403d2a364c15dd11886b43a8733381b83e5aaba200012824ba200e0aa2e8ad744000750e9670734000cd18abd99100011f18c2441582c3c98b31318c30869adf1f4ca84c0c200012231939,
0x77e000790fa744001d6c0201c1223188f7d01d0370c37442e46891c62c3597b2f31921ed8a96f13e30c0009011e1282489e134c9157bd48026546180011f18c2400e7d0241d6c021e905437074242618248c062a30e0b316,
0x1a8eb5f48908042ec7a4160dc1cc24c472bee202695e11e514c32b32de1ee2a32a130e899a1cd33ad386000018718c240ba62c351d6be91210085d8f482c1262395f710134af08f30c27d5996f0f6efc513a2668674d2b4e,
0x9030c5d46375afa4484021763d20b0730e857a2388f30cc586a3bf18019d9b0fb1d4871120041800002446382cfa4370901e43e1ac3386663ec75098860d69159d0644292040670003707cb586b0001df8c38c61205d316,
0x8c6c54328c33003357818850aa0c2e2a30aaf75ed88c3100005c0cc5e030c000540941243aa9b0e4f74cd065814a24680555eaa8cc78650001223189011e12824bad01c30c5d0bb7d21d06009e134c9957bd480665460000,
0xfe12231c075a2b39ed09814414c2a2b21486205d15e1a88a20429b5cabb8621880001ca0500e82ccd8e78ea1e7021ad0cd810000ddc308623900700011e128248907a42203face7b414c41ad1130151590a414501c43848,
0x342d45bfaa70003004784a092241e93d811020cc409e64c73c4d00d300034000d0196bf0e7800094240603d83102799308f092abd5a89a140f48418880fe2e0652f05f81d4682cb01a2880680011e128248907a420c43888,
0x120301e908310ef604407f09118e03ad159cf684c0a20a6c55598c9148bb83295e00023c25049120301e93d81101fc2446330c6204f0a0134c9957ab501b11caf8ba2bc141c422862828826858566a302ca6c31ca8d539a0,
0xf41c17200d0002406004a11e125e93d8110f682a4632bcb0c39048314f58b789813ec858a8cc54e0004784a092240603d27b022041aa7176344d795e13c269921cf27872ce642e1ca389a515e000a9c8e0bb17223c25049,
0x1d0c2168d3334f74382f56aa369b9b6e1e2d5400090860390a29216aa3990a90727a768eea142e6d54002a7094240603d88c623c24bd21105796187280e1fc24186558c8568b220d0c556f89f31a5bd8984d0c034d41a89,
0x398d1ce419d390000af08f094124480c07a4f604407f09118c9098680eb0d673da0e414c2a2a701a260512b2806c54520cd6ab0560b1cc1e43e21817d1f634ccd3386dcf746e0e942a84483b550001ca018d009118c48464,
0x14500d8a8d018cbdce4000094241aa89e64c23c24aaf56b18c240a0626268603d27b02203f921272628650ce56614d4605d31cfcd7c0a21a0a8ce4415398dc19a9bd33a720000f21f0dc1b800012023c2504955e6189e1a1,
0x9a1c9083d613026990ad11881a16f9c80005784784a092240603d27b02203f8488c67206891c7d21c9d8c072de3584faf662a324e40002bc23c25049120301e93d81101fc244636aa2785009a64cabd89ab5390fa5f9072,
0x60ec2d7021000026569b21150840001c830cf88253d80d4c34c53d511422c4186b2bc27d838cc5c0c85930a8180000e4186626acd678aa60e884af00030c1282488f12118c240c07b0f483f8882bc7222395f1742edc43e9,
0x8648840018a7aa129ec08a898720c3313566b3c9b0a260e8851080030d034231360006289c9608985749b387898000e41867c4129ec06a61a629ea88a1163010809f60e331908a8616b557008242000186a10104b3c550a8,
0x3406a59aa210001189b41f36d07c001c830cf88253d80d81a98698a7aa22a2604942088600ad67a827d83bd3332840001c830cf88253d80d4c34c53d511422e260b81061acbac1081637d1089f60eb10661bc5f6be4708d3,
0xae2d5553d952cec02e925724ed4019e50629ccabbfd83e680d4b3524a000e41867c4129ec06a61a629ea88b8988844fb07198c857daf914234c63b1f442000e41867c4129ec06a61a629eaab37fab3c298a15482d55541f,
0xbc6a5ecb4c138d81698826c00004dc5b61c660cc0000a6619f130d8986295541f08c680770f063ed80698cc5f6d80001c830cf88253d80d81a98698a7aa228459392c012508124290e21108831044204c858642a9050856,
0x314519c3c5b0ad042260b833034c63a9281233172b5369c3ac763318643f07b212440878058f600037cdd3536a600190ad01942719327300049491186390c349c960314519c3be2094f60353d5116acdfe8533302d55541f,
0x11649441a737c45d60806b6c027c911392c0519c386c0d422a260b809226e2db0e0ac15557bc113a3d97c8cc823024758f01fad39a89a23729a13582c2c65a0ed38b8580049413d3ca88cbd9a2000c344db0e19c4889c960,
0x856f4e0028d104b544e3d95fc1594942b000618e430d198f883606a092be4cba9651a149468006c027ce41867c4129ec06a61a629ea88b1065d6081a216acb4770f08563317daf91a631d8fc2b000618e430d314f54253d8,
0x1c438db536f19457800186816e6cce925000720c33e261a629ea8b8094f604586a8562794cb0b0ea208650ce5e30ac0012524451a15924290796158006c027c9292230c721869392c0628a33877c4129ec06a7aa22845849,
0x5c0be463360524ff605c1536ab80001bc374ff5fe8000b015952360000da9bb0df7fa000e41867c41ad8698a7aa20c3508a1170ac9384a296e244944c566ff4af2cf0a6615520a2554178c728f24a682069b633a6d4ce34b,
0x720c33e20d81a98698a7aa22845c2b24e128a5b8912513024ae02bcc1de9a8d0b2209e829215cd81eca9200027c59ad62bc000e41867c41a98698a7aa22845c2b24e128a5b891251304186b2bc27c57307588615ec8cc,
0x486000253b40920a9d706b31427d5985376c11d521c8898f5492b890b21d44188771e2e0c32ee21c7ac1d071554178d03d976f034a999d36a931a59a11cada9db800144afd6807129e9ac3880024e52c25049248521c7bd0,
0x390619f130d314f56260b8092a49da02a71eeb8438830d6a397d05219832983b0b60227c59875566c4d338530b2495523b608e90d773b721c1f8f5acf0741c4a82aa498680d0c0d6d4674da8e5696ed80018a2c0638b1a43,
0x5c83d03ac0b5b867463c1475c0004f88830cc362631324a3d1ef2bf2ea28a081361be4d800186390c34c504a092f55f142b296ed84f30b194338873b45f40a841bae7680004586a5f6a644110e0010ade812709452dc4892,
0x1e8681ef2e565a5e0bc00030d02d9a99d66a0004407f30cc36260cc194eb8351341e907df3be70011305c1868166d8ce9b56cecd49a1340006198698a0a6a907a2bf14307d551a083e000c330d1943304508b8982e1ef2e1,
0x7d03d205b3582a6755b0f2144cc999000114ed0c31c861b1305c07f1105e183ac41983d190c0b7cf054508b566e36c70b5e36c319f03e700072c6e3377ce001da186390c36260b831427d598535484d9f3b211422d555335,
0x1b83619bb386b43a9d70007ceed0c31c861b1305c18a13eacd993ae5d302d9a99d36cada0a0e114b061870d35d20003518661b1305c0f45ccba43dc1f5d20004f98661b131ef06e1e8eb99ab2156c289d700013e61986c4c,
0x970b19684cc998001a5382a11420001442a85aaaa340cb59fb401bccfc003b430c72186c4c170f9d74b07198c85d70a116a294370f4816cdc6e0db1c2d78db0c67c0ba4002e65362940030d898c1c660b87d03d205c15,
0x272580c512270e22a260f467ec85df0cc194a9975adb64c2204e09d5dac39dc0d30bca117680028c488921483ca520000f41101fd868b83144e4b0175820730718df84f0b1423514b8e4dd293e2c6791420002d05c52fa5c,
0x13a2722608a198a98c509f56614ca31392c0489c388b17012824ae10eb15227adc046901e89e50b2e4800c811442d5cea1233c675a699e000628b004a092ab1df18d7711c02b48149811c2026b9020002989f290518c330d,
0x1041969cc35309dce80028c4e4b018a244e1c4508b8982e0c304a092a99720ce64cb844e07573b152278520ae08d2595075092420040000ed04407f290618e430d8982e06619e2eb041a834e1d667800186390c3465326,
0x8982e0c51860923306509954cbad930750dc276352d677c1a85104055417820000390ed17498661a6284fab35da14ca408b8982e03f99e6422885aaaa73a1198f8697c034cdb2f1820d38e0869000619ce99d84ed30e639d,
0x1442a85aaaa0ba716138467c01a8362d6080000c330d89909cceb4d6b836613800820cb4771a984f09c0014828c619869392c0628913878982e0248280eaa502bbd438a675a634d3a27140041065a714e28000a627ca408a,
0x250e2dc5800094ab1df18d27c8f8001462445802505330af702e93e0a4ef9d1a3e3c80909612821e819030002a058dd1ba30005189118a272581c9ba527c58cf213e000ba4a408a768618e430d31427d598535da1a420321,
0x3983ac780fd1a70a9a73686a26f0e70f54b899996b4d6e41d4d0a0647ce2c2a98d770151d3150750090ed10f0028311292c0388290600009412456a4b054ea0003a64beea0223a60005189118a2725809f3a30a4e98f214d,
0x94124299857b81755589b61caf035175820732151ce5ce3d10900100480d050005d0b9c69ae70001017494828c618e430d272580c512270e22845bb48982e02504919832a002a67c6c983f8880d45d44e09d81304208b0e,
0x70eed2260b80941244420a2eb040e642a39cb95a72121d870400a205e27940580c19c0a9c721e41ec98c08520ae2b5078001e839172ae76a47057280061a2e15e09c616ae8670755baae8000882904884508b30cc3626139,
0x390c34c51392c012824ae9244519c3948080ae83506c41ef4e000ec52c15cccaaf802275078002906198684a09214c2e997556c084d99961cf506709d64c3b00018639022c452e9080ae83520c642520a330d272580c5122,
0x66e3706d8e16bc6d8633e01b600107883114618e430d10426590bb43144e4b004913e288552b316a14d5505d52810091146290715c3b3f0af09dea0460d8f80200000a62885a89f30cc362618a66aa919f84000022845986,
0x6284fab32df1305c1c830c12a0599d828101951b8154ccd5619c8280016e2dd18e100003b430c7218684911622907883104265908401b65215d3d3800b543609d802f50cc8db000c36260b875c295838a10dc3d05ac0b,
0x83081ce500030c7218698a0fe2216696f3942905430e616338e50001b6ed0c31c861b1305c18a13e5bc4687b1100a1730731e9050c6b2a13a2a985b211950500009f30c721868b83141295c2dc080289902ac77c6354518d,
0x89e08dd40ad4d454023a4975c000a3186390c34c51600fe220832cd0a826d870ce64c275eb08e0e81b131abc4a40b5fb88e0010506dbb430c72186c4c170c1c66321394eb8528a10e81cc370f4456b355c40b1501ecdc30b,
0x5b914a278237502b53515008e926278000921b8142520f608deba630a61501682e49c938003b41b7050e508e28c618e430d272580c512270e522260b80943306540064c2303d081138275732dc61cf5839c520a8149df057,
0x250000b19664d09a0003636d4399b5000821044e824e000ed06dc14394238a3186390c349c960314489c3c4c170eb990a4e57026d870ce64c27627ad94a41e83dabc4c6fdc16c4f000720c304a0e81cdeb2bc0a81482b87a,
0x1d8f5d4b05449c0003606a2905189118661b1305c18a2725802504919832a003260f42044eaf38d4b31950540a4ef9eba4e3706da1912829a9dcb8b94298924820243b64a00018a272581369682e2791ca249250410121df,
0x642520a312217058024bd4764274a930b3c833903af1202449099b836d0c90980082084ce82130001242985452c9dc0014830cc345c18a092f4e000ec52c150ccbd75e61ec7600029061986c4c17062824881050f4e0007b,
0xd41b09424e1d81e979ae60e63d13bbd742615d5789c13ac396632a4406e0db42a86436069b5c33aeb0a69724da768b890472884c0030d273040e81d26628807c0fc854880002124404111000030cc34c506a0d89ddeb87a,
0x6ced2c730d96ecdbc650e600022845bd01247211009f15caf0b900039061986c4c7bced03f88b17062959b1324a100dd9bc820675a61cb380d9d10000768618e430d8982e0c51392c0128248db82872891146290e1c4744f,
0x41c4b0003c9624669e480061b1320840b37702c002132e41b0353b41101fc41bd0124618e430d8986284f8b3566c4c928535483995f3eb144aa8c71a081a6d8ce9b5696389fa3741a03980018661a2e0dd9bc820674dab4c,
0xb2101520750aea507300011422d0994b09449dc4bd0124ed0c31c861b1305c18a106220b90e660e615620cc5662b9870ce61702cdb1b582ad9dba1bb348dbcce12c794f25e480024e52c2504915aea01515071e7b00412c,
0x124ed0c31c861b1305c18a09222c453c97d01d0370e60d45793bb077a6a902ca9633215d799080ea3980014b09449dc4bd0314720248e6578f4c570595663980014b09449dc4bd01251305c18a30c1244f8b3566c4dea053,
0x58021ca1ec492458098523388394b28a33a89dae116000ed109bd030c72186c4c124580c50e620cfa0370731705bd8987b080f24001c80fe220832cd2deb0c2985414827c3a073530214352bc20c0010994b09449dc4bd0,
0x4eea92059b6376dbdbb19c3746857e92c1a6c48960000b26654b296000618e43b4426249e830d898580c50e620cfa20586e0e61d09394b1704e42504979227c57307578c38660850f43393b8408a8f5d522fd0469a9c782e,
0x390c36260b8314581098927a0398833e80e81ce059160d46d8af27760ef5c6607b370cdcdd92c6debc4da2130011305c41566ece06c0ea6cacdc00186390c346730b42624a263d02c0629da0e620cfa03a1160d4579838cc,
0x170ed109b62898628253da0a61515989f60e331908a10fe195672c31481c9873d619c2a1930a1000d89ff8a51421b9670a100061986c4c13ec1c66321094f6a038b810e20c3faf059c2845230e0ca338543260ca001da186,
0xb066944bdb31e30c0028c7b863dee000106ed03f8a17a0618e430d17084db144c3141284f8b3566c4c92853518a914818e340bb97c0751a6bd4651cf0caf795f8a2840fd2069b7840000c340b3766701d865000618e430d,
0x712f40c31c861a2e1da2136c5130c5049186bc9f40750f41c97fa9319c161872a415c15d59bd430a2cde800014252c25127712618e430d170ed109b628986282487f10e20e1030719830d7e0750f4615598ae61c3397abdc,
0x7c000c51392c0e4d28103288768f502d288000e8c1036a6de1616f000730e8c2c3a2000c31c861a2e1da2136c4628b004a092284a5927712f40b7ac37ae2b8390540b0c39eb3b219cc2caa24b49a0a96180014252c25127,
0x2c012824a136c4b0c4912228c52203bda7a414c2a07f566b384f89b61c338cd32613a0f9eb0724c69412916f2885c4b88003145801702d4a09400009261ac386732613a520a312210e20dee872118ae8b79442e29912f83e,
0xb2d9d743e6504341e22b03431acda99d68c8800030d8982e20846b8d6000298b3144fd0c72a9788a01e200030cc345c40b3786ecda99d6ced30e0367000221868ca8982e07a1755d10406846b4c6001da186390c345c18a,
0x566ed05c049116229103e80e81b983b322bc2cc353d4802100ca87579610000186092c1de999760e0004508b2e2280e418661a279858ce61c2c226313314acc298ca7682e0250490fe22092883440bc4360754c652c93b89,
0x61c2c0c50a0566ed2260b8094124201257febc9f40750f41c949ad5166f52009955e4000c330d170d88298ce1951302512510673d482f08d6194ce3de0766d4e08e36d049400171140720c330d13cc2c6730e1611318998a,
0x6980eda38f168e000c330d6163386544c1702bd60874816dbe0ab351b8361b835a6ba705038af000f796086a582000c330d61632a0599d3786edb7b4c68e3c5b780030cc362641566a731b82930005c4e418661a279858ce,
0x19cc385818a140acc298ca7691305c04a626bc857b62816f79f42810d01fd499cf520bc14646b338638d003b1c6705b23de000619868b86c5131898536163386504a0dd02d4619d31cbb9a3c1566a361b835a38302c001bb,
0xe61b87a281456ae1d915b766e503d90440ebc5e12123686e1aea2b0001d0c330d61632990849114a05ea0aa5aaf4c3a85950ea04000f40dc1cd86b0b19c32a260b8106bc43aab72eb041a71c1502000b89c830cc344f30b,
0x30cc35858ca124c846730e1371305c18a16a228e0ae60eab55690aa0d4aa55b85d38aaa40008b16ac35858ce1951305c07f106bc43aab72eb041969cc38237dad9c10006198689e616339870b00a632a260b83144e4b0074,
0x36adfd960007bc518c31c861a4e4b018a244e1cb889e12519c2bb0b19cc384d8b0140acc298ca7682e115aa97421e83dbb338aae12907f0460901702d0b6f45d93934c07a1c912021a0e8f5bb20002803632a76456ce2800,
0x9b8bac2a81e72d870003906182504961a5809c98a171131da17113c28185ab319c14d870b07bc2489114613719dc38570acec9b13d20fea31f998e73aad9d9ab82b41a0e7b272b69053632c69cd6cdac4c000684d032c,
0x54cfec352b95c81d467af332a32e35323154118001481382755d86a0d8b59858000951305b1c81a225c493d811422ca4186106c395d89c136ae633b0a0ea3262cbe376703c4fab6566ad80004633b0a15b00039c72e153b3,
0xa61184fbd3800174cb8d555626d5d86a0d8c095580056c12a260b63903444b8927b02284594828c48824b0b8ce1184dc5b576158353855a4164413d35a02882300016c3444b94812422d85b241142e4c304961432423400,
0x5670a0ceab600012a260b63903444b8927b02284594817261824ab6556ab84fc001aa3258509b5761b179c010ea2756aaab00022ca42b379cc2d570600c81a947ab9104ab8002b60951305b1c81a225c493d811422ca4049,
0x2b4598b4c6a5102a82c8910460a487c527248f12239522810cf890d44ed40ce99c842ed4000d11722da07b4e6a03a9a80003911305b0d112e2495589e8ce280253d81165205c986106c39d9abb57303c4d8756151656e8c7,
0x114aac502b676a1a8362995ac1d4412f359e3545540076a000249c88982d868897094249ec2ab140ad95705313d19ca432411422ca31221725849d186576ae44d875104c2a2cae65ba32463874329001fdaf376aa3cca8cb,
0x244518ed04d138275f22bc13eacccec28698d34698fe85ed340044c2c22d8e40d112e488a31da09aed5eabb500012824a03712900010233b476800007094124158248ba43c00a034060002544c16c72068897124f60a40b9,
0x11422e260b63903444b948124619873b37c63884f34d1da0006889f7c6af0648a4614f8c001c88982d86889712519cc340f76a584911463b4134a40b95669b0ceb4c398dfdad8e2376da0768e2000344c31c881e5845b097,
0x5e7150ca8238d4246350001da22a260b63903444b94813a3703506c5ad0044f8d58003700044c16c7206889713a2704508b290248c33e369af915e1ce8543c87c0fe660372190d61a6ca46e0008543b87c9f068a2887f000,
0xeaf4d79a0715432d91b23000722260b61a225c490dc8ce521920ed11422dda961244518ed04d30c12824be3566165e9c6a136289f22ac19e645918fe0002d86889729022824bd3124c90458b930cc2864aa65d61b95b875,
0x1fcd691c039698000142dc5b8000e742a8463c86e00030d03cce99c698d68dd8fe0003b44508b8985845b1c81a225c911463b4520490b90923707f06a0d8c8d9180064627de9c005aaa583aaf36460019204d566b496b059,
0x566165e9b4c4dc1a8362d25ac1d4552f355832c6e42381e671a60008982d8e40d112e520450491da584911463b4135918a0566165e989213d19d9208b76a2e4c304a8d426c513e45586446e40f33a6721434c18eb703dc7b,
0x7c62704ec07118f90cd3dd118002260b63903444b9480941244934c7a421c418b976ad88c33da52027992467322bf1780cf0eaf91fc09b7f00022616116c72068897244518ed04d2902485c986094124450ed64627850324,
0x29012824892698f484388376a1fc5cb622c2488a31da0a6165ed28c5202782f3248ce645fb2f00ea1e96589b144f6dfb0008982d8e40d112e52025049124d31e9087172ed5b1161244518ed04d30cfe0298540b0acd578a0,
0x6d0394e000081f0b8db90f000acc4fbdb0b82b41582472493c8784341ce580da0e0005845b1c81a225c911463b416026ab313e2e49d186094bc1770c561e66934265056091c924f21e10d073960369a00044c16c72068897,
0x7f86397b2f71acbd8000530a8a602980076b130b08b63903444b92228c768269481242e49d186094125a63627a41fc41887118fd9598a07b501d672d10b03584daaf13a9a03aa893801e887a0e81466a05000396701adc2a,
0xdca297b98e470000688b6614324c73c51021b975881000345f086c16c25ca4092172f5c3dae65e63546b42f530d40de1bb8543c87c330138c904a0cb6ca250001b63710c94c00081f0bcdc42f0003443f8887aea2c502b3,
0x65424a33b2417212824bd3154ab0291918468e03dae65e6355a81bc3766e9a5052000346078b612e1344089b290249920b9470bce3daf719ed3a090e41f10a91c00036c67211c23000bb03728a5ee6397b8001a22d86b238,
0xa6bd84a09e140c9233ab37f8b482907a5ccbcc6a8cb32a6e9a81b6854bdc6b2f7000bdcdc3616ba3c97b8003786ecdd34a3740022616116c72068897244518ed04d30ced6053e10d41b029af612828159859290279693fc,
0x1b2588000b61a225ca404a092249e907f172d88c33e12c2488a31da09af6a03ace0a81606b09b55e275eb1d121e3f1981b536f0b2160001f03f2150fc000618e444c1a3029f0bb52c22d84b92228c768269481242e43506c,
0x520ad2002b0006182584e092020019fc3f8000c31c82c42e85db0d30c000e4186094126260b62c22e468897124488a31483b4135dac0a7c2bddb13d20d10b04f0a064919d59a6c0b0a40c8afc5e033c3d0e21f8589a9366,
0x13c781933900000adc1945242e042684e8c69f9cf2e304a1f11a8031407e9b01f84f64508a00005651490b8109a5809cb8370600015c538a60002484a30c138258073f80ac9182504ce25200020467841580030c13825049,
0x85a37daa2f962a27ca02cf0cc2883300018a3197caf900114c4508b7061223189011e5148a3907d01b87a45482d054899ce1e50c1ad0ee6c63158aae413e31d8a2e4000229c18488c6240419af450220741ef278e41623ea,
0x702134270488c624047b14566b582d098134a916784c104d50e71c61c2d14e300005714ca2921702138482ac11e12231be87070b60b0df378386153453563608435456a31980354000b903538309118c4808f106eccba9af,
0x116e0c2446312023c331c614027d8b3153e02d4e70a48610aa030ee19e34db52fd5f22097e8008c61204789f62ae0c503167d022c4842d82c37cde1f0149018678d35fa209feaf93e000015c530ccb903606a114e0ca2921,
0x80ad89c189e134c98c01cf39e00015945242e0426c63120f695204c22a00229b8309118c4808f5c81a8362fd720fa07a41682a738794301c24545009f68ac559c0981d7005ad0cd68a001c184811eb588a91500114d7206a,
0x64d0b85eafb46a31d3f36d0d41acde2e75f600015c5370651490b8109a1382446312023e02bff6c420c439af4501fe150e439ec59672d122a2605105a300c555999b19a291781e65370c43919a7bb0c40045311e241ff883,
0x5ac1a93fb9f73c1781287c074e71c11050f800218b457061223189011e20dd99af85a38d7d8a013ec598a8bf0730b8628987eb0b40002b8a6e0cd789011f0c5d9c2d1c620da288b28a485c084d09c12231b1417cc584f09a,
0x8627bc4408368ae0c2446362cba04d0bd3009f8004530570c5a288a116e0ca2921702134270488c623e16be80e81f05031617e2f979b020ea1a93da7e6c0c080002b0e8e0ca2921702134270488c623d8a2b317c1658b09a,
0x274585c238400114dc18488c624047c3168ac08f7be80e83d20b41539c3c870b331402698a40117c2f5aebe8000121c1c6382c23e0a8f262cccc5f898802ccc00302862d15c1c63106220f7a7e17e6004c09a57e7bc00302,
0x8c6fa439945242e042704d7aa1b8390a0134acd952d80b29e842a7f0bc2140002b8a6121c1c6382ce1048145242e042704d7d0f5447c153990c07d8881e4fa4370727ae1695989f62ace1911a76b469c0002b28a485c084e,
0x7d0f54243838c6fa43707212023c398f482d0547908562cfc84f86762a34d9135c6b4734e680005714e31848706e11f408562c241f4945242e042704d7aa3d20b08f82a3c83731418434d8a8fa130289f93f20000ac24383,
0x90e0e31be90dc1c84836262a2785009a64cc5159c030b434145af831c3400002b8a651490b8109c135c23e87aad88243838c6fa43707212023d8b1150b4acc4fb15644c844c3d680666d8a80005714ca292170213826b84,
0x59a2d0459140d422841c5f4ba1422f80005714dc238328a485c084d09c1223189011efa1eabe90e41b8680f410a7360b41562c69c7e0f217e2f999af3802ca07c87b130b35a20a459a00015c5328a485c084e09ae11f43d5,
0x8be350524068be00166b84120a44280c4130c8428000056e11668b41164503606a11457cc4945242e042684e8c624047ab30b41655204c8beb59e9baf130974acaac104ec0309088be00015945242e042704d5661642d384,
0x59a6245a38470651490b8109a1382446312023c8a06a0d917c4f0a0134a65932b35ac1d4410590d681d678a2560a8c2b47d51e644872e81910c20b15c396ba000453708240de4306c637e1800011614166b8470612231b16,
0x9b18c272b30b4a902c88a116b34c48b411e2615fbd37601b037a7f0ead814a3b000057cc4baf2b2245d80750aea51d800005651490b8109c13559ae859ae11c1c6312023c41a28110afc7a39b5426955f80005714c45850,
0x28a485c084d09cacc2d059548ec0c2abf0d81bd3f8756c0a51520008a60aca292170213826ab30b222845acd3122d047ad67a81a82badd4f81d55f80005651490b8109c13559ae8114140442bf30a288c280005651490b81,
0x5de00229ae8114141668b4708e0c2446312023d8b0d454827c522bf5843d20b15c39c3e0793582face0770eb6c6d986217d000a904fae8114b35c23838c6241140882b8b107a2bf0000ad66c63090e0d8b0d411422cc48b4,
0x4f81d00002b28a485c084e09a5f4502b30b2279669898c624047ab0546570d0b46692d207a8f50000ae29ae81101fdc238345051490b8109c134be8a05661642d09013cc98452cd8c6c84620cb5de44d508f450413158ab5,
0x1145f44f0a05661643a3d375e288a71dd254ad4264513fe7b4023af0000ac4838464c51490b8109cac55aab50000aca29217021382697d140acc2c85a5d02284585059a2d1c23834502207a8a25de1d03606f5049fc3a856,
0x9a132289ed012010fa1f40000ae29b84120ebe02acd1061fd7807a110e0d140870a051490b8109a1382446311ec59689151a82605105a588ace040a481000229af05dc311780000561416695f31311ca29217021342708f,
0x79aad58a2b30b02882ca8c546638799a1340dfda8b510000ae29baf59a23cc48903e8f4841b8480a1fd78075810279e6b2611051490b810b0a40c885056a289c191345012231c1666cd68798f30000ad6695f88e51490b81,
0x8c6121c1b5110ac586a0907d2e10a292170213826bd51e90583987216911c4789f0cecd8750fb438890020670000ae299f459a6245a38470651490b8109a1382446312023c283af80af4841a280fe222042f013c2803a913,
0x8c6fa4370b4708c85688c40d0b7c5a00005714ca292170213826b517aa121c1c637d21b8391f459a2d1c209011e1cc428f462d0586a067566168ee2dd5e8ca84c321558e8862193668a28d29a969cd8cdb1a90000ae29acd,
0x7087d1a8bd57d21c84789e134c9958bd68066544d00005651490b8109c135a8bd511e7d1669891206a5e9088090e0e31be90e4c59ed0b4130f5a0199b11e00015945242e042704d6a2f54479f459a624481a97a422024383,
0x3160ac4d29f53e0005b09a53425c4b80061a2ec5d80061a62cc580061a584b080061a2d85b0005342687bb0d61a0001589a314a7c25a9a2445185ba9a000268158d21a40004d0f71ee0001592128a2423184870213826b83,
0x11422c300624f89fc3a8554f09fc000f7176a684914812e2681598b24434845bbc0d41b18730b53cb4e2b875616000a30d2244e149100053e13c2780053e1442880012e520a400012e518a300012e4889100012e24849000,
0x9e25c5dc5316c52185a861141803129e5282743a8285cc9fc3906a5ac9fc000f7176a68a418b0a22484b89a11422c41b0e0fe9fd562861362895e2860004881598b1a425c4d3bb0aaa814309c0eaadd4300053e488158d2,
0x61aa687ba9f1340acc594812e22845b0b50c9fd562eb8003258509b540af03206a0d8a796b09d5d60014d30d1ee2ec5b14809e4884b82b13462c510aa614325532eb5acf503706a0aeeed4f055138a817580053e2681598b,
0x7fef603f888136a8032055506a243a8880002eca40511340acc589253ebadec3ff1101fc4388359c2794f2cb8b21d44400029025e298bb61a2494d09a1ee22c452eb13ef8c3630e80035600af313a1d56aaeb000144490bb,
0x16d14c5db5b16c002298f76a4d480030d1923240030d1ac358000b6534221762ec000a6844404808000490bb2910aa150001250ca1900012501e03800110a684d0f77c2f84001481762484b82b13462d4f9221a414427aeb,
0x78c000492cb596000910570ae001f086b0d6001f09b536a001f08680d0000279487a6f4c001481770020000061a3546a8001343de0941200026997b2f000269983300002699732e0002687bc118220004d0f753503e07800,
0x558ab0000920a2f69ed0007c21a8350007c21b0360007c26dcdb80012e26c4b80053422182304000584c582b46c8d80018b1340ad502a000062c1589a53ca78000bb1245219232400025c4e09c00025c4e89d00024828bc6,
0xc00014f9ae35c0006904f50ea1c00088534ff1fe0001ee2694d30a614000442d75ae0005d892290ffdff800124144c5bd80a20004429a80700c001611109d93b0001a48fd1f8000a2a41480001a414542a850002482898b,
0x1ee43c8780061a2687bb5061a001f09221245204d32c6580014d088644c8800092290dfdbf8007c25205d8922ea5d40029f10c218004531762f05e0007c22219532a00034920a4100013ca43ce79c0014f8640c80014f860,
0x32e65c0006c0d41acbac0f2910a85009f80835a01b0413a34d4f35235c3a9978ea0005d60786a5aeca84ea9e0c06b95632e15473197c2a1f70a8001481242ec7e148000f84492987c2001f0a9a1343de17a9a000f854d09a,
0x1d465c4fa9a53c18032057540a1c4bb0a1930003d2762ae8d91fa4105815c0002910c0a40019713e2803609c13b00c6a8d6808a69f09486610447d8bc864a68000ea0d81a96bb2a7f8f384ea9e0c015d562871541e9e9c00,
0xd615c342905200014f0640c80014f0600c000087b2464800087a9e53c0003585713c2704ec077b4a806b19a80643ca44128666dc878000a2ffc3f87f000ffc34068000ffc3586b00015c2885100015dffbff0000a43506c,
0xc903faec644bb0002ec0a21c9760000c843c2b87f59615c000640fe15de33c6000c90358680aebf1920006481ad762ec000c903585780f01c0006412e19000290648a78cb324000191500640001803405750aa1400060,
0x53d01c5029e0001914f3c65d8ffc87a850aecb1869b56fe2d8df29e]

set_option maxRecDepth 2000000 in
private theorem checked236 : checkColumn 8 59186376 236 11 11 2047 63 2023 74 leftAuts rightAuts specs 0x1200000000000009ff771ddf7dff00ffff739dffff700ffff765fc196600fff6375a2187600000000000000000000000000002000bff2100ce1937000000000000006000028000009000fffffffffff000ffffddfcdf1000fcfafbfbfdf000fffffffffff000efdfdffedf1000fdaeaad269f000ffffdf88fe800000000000000000eb9fffffdff000fdffbaf2fda000000000000000005587fae77df0007da7eaf2bda0000f106af7edf00000000005000100000100000040800013bb19a19fbfe800000000000811800008017879e7980e0006ece600007f004c59f019e6100e000eec6600007fe000eece600007fc0008e84400007f6000ce8e600007f1fc85dd3d9e7980000020000004007fe5bc7ffffe00e4ff7bc70295ffe4df7bc70e95ffff70bdffffee00840f6bc70e95ffe4ff7bc70e95ffe0f67b470e95ff 0x3fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200000000000000000000000a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019128920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c236 = true := by decide +kernel

private theorem glue236 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (236 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 236 11 11 2047 63 2023 74 leftAuts rightAuts specs 0x1200000000000009ff771ddf7dff00ffff739dffff700ffff765fc196600fff6375a2187600000000000000000000000000002000bff2100ce1937000000000000006000028000009000fffffffffff000ffffddfcdf1000fcfafbfbfdf000fffffffffff000efdfdffedf1000fdaeaad269f000ffffdf88fe800000000000000000eb9fffffdff000fdffbaf2fda000000000000000005587fae77df0007da7eaf2bda0000f106af7edf00000000005000100000100000040800013bb19a19fbfe800000000000811800008017879e7980e0006ece600007f004c59f019e6100e000eec6600007fe000eece600007fc0008e84400007f6000ce8e600007f1fc85dd3d9e7980000020000004007fe5bc7ffffe00e4ff7bc70295ffe4df7bc70e95ffff70bdffffee00840f6bc70e95ffe4ff7bc70e95ffe0f67b470e95ff 0x3fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200000000000000000000000a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019128920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c236 autL_ok autG_ok specs_ok checked236 r hm hw

private def c244 : List Nat := [
0x45e350008a22c8c749d20022c8c0e0338d3349cc34c0029dab35a340022f8c5d675dd529ca7002318bdd3760f03c0008b85d171ad82cd682c008b5557a43e8cc008c22b8b8ac30cbc85a0b2008586a32,
0x10c9c7e5c2199880022e8ae2c004082ad1b7d41d8e0008b62b1043f0240501d3f8dc008b62c8ba2b168a916df80f840109fb0741f594582a189450aa024074fe360022b8ba2c07d672a9135a1a50d8b8,
0x778aa718002288b741d00022b8ba308b0da2a8c1221c6314cd849a42109223dd1220003188832da322000719cd200821fc81745a923dc60022c8c22d8b84116c3f6245e168583ed65369b45cd8870425,
0x8b6308ba2b30cfa379f1788a98e4008ae2e8b4582ac5f1783c0f5807943a1fc008b22e8ac230841e57d6216ca90c51d480aa041bb47ce2200008c22d3d9c60f83f601a30022d8c22c8ba2b368f62fdee,
0x1802378c3450ae0f1800f4df5b031480105211f110260bdfc1e1b227db3199700955810d8c119d131cd5851d10022d8c0963e89882a102389223dd174400851cd31a3b0022c8c0df33cce7363a0022c,
0x8ba2b17c5e3e85807a390f1803dc3d085a32acc337898254df08c7f008042b91d450aa6bdd11a9c15b58f2702510db37e466744008ae2d8c22c8b85e1602117da32541e8e4f72ac233e87f0111d2a9af,
0x6a0d1899aa83c91344003c1a8349a80010b420f3530f30022d8c22c8ae2e2ac23078213785e161d10755f2a51d2a85b17cfa8e43c6003d30c66195610d91f041200e4317e56010c6a63c7f0022c8b630,
0x161a38e43c0f5800e9d10755f16ca947514018aa0087f7099127c9c121b26f4641e16220031480105211f111fa63438135f98cc720280c59145398f3344cf33a3a826212308a765d828d1141ddb59000,
0x8b2308b43d0f0fa379f949c480614649c008ba2d16c5a7d5800e9db0022c8c22e8ad6430c9637898254230841e57d1416c016f91d2a962002308b62c8ba2b8c62f30cfa37898254df08c210785e17cab,
0x4f58613c44615831a1070022b8ba318be2c8b63022c8f224f60e83b2acc33e8de2609572486211d974ca42962a41d657e01c3ee386d5dd448a50022d8c22c3d83a0ec9808cdf589b57741d449f541c00,
0x8c22e8acf60e83b2acfa3789541c1e0842337d628e5b30743c3dddb7d5af2b8aa19d225ac310996a5a46841c008b62c8c22e8acf60e83b2acc33e8de255657e01c0f03f3ee38789b316cae36daf2a867,
0x3792b4f82510df97a4b62d8008ae2c8b6308b8f60e83b2acc33e8de76d657e01c0f0fb8e1b56cc5b1dc7461186111db0022d8c22c3d83a0ecde0782337d626d5b307474195f55ac770996876c008b22d,
0x800a42055a88901888008c22c36ced3b8f1770ed0022d8c0fa25601204826b9c932dae00200204c988a03404a4000180592d7b429058008ae2e064ab021417dc180a92d1d0008ae308b62c0743b30cfa,
0x72382b8f62543c8e4db16daf2a8fb6d47761044619790981d7b0b6049540b0194f44f1381650443560254a0ab6147a19ddb27096888902ed99681ae208a5724ed32d5a29d0c298ef534a50022d0e83b,
0x36c3a0ecc35941c8e05b6bcaa2b81d0fd543ecab021db6d49c1dd845e4440982c619ec064b60493d13c4e6141650443560254a0287b4b02961487cc52d8008ba2d8ae2c8c0de021653e9f80fc3a0ecc3,
0x111f77a5834e95c1c07a2c8af099856e52d5c84c278ed6d8a18eda48547e204c966cf032db60022d8c0f60e8c5334d0845a43c08122ccb671a4002148ecc58ec008b22d8c22b8b8f6254de3e9f80f239,
0x55c0f4b4ed85611801c5804c6224843c1c50007e204c966cf032e150022c8b6308ae2e3d8958e4db0783a3783b30d650723816daf2a8ae07cfa7e03f550fb2ac08258b627d076cc1219d2b4f98609443,
0x22c8b6308ba2b0e83b0702571404310ae7edf50f03f3ecab4e1c179caa1a81b61d3b13c1b0022b8ba2d8b2300941c3d83a0ede501c082adeb7d5f70f03f3ec5b1e9546d1f061420370fa6d8db13de9,
0x7cd892b420101e8284008b62e0fdc57edb0181c50022d8b83f7ec590f9b0601b00022b8b85f2b5f57acae714008b62e0fc3e7edf8164946c0008b22d8c22e3d83a0ec22080de551b40fc947edb016c94,
0x6181b0022d8ba308b0db18059251653d85b06e153161106c008b62c8ae2e285077ecae7ac06021e44fc20101f841c008ae2e8b22d1745f2b5eb024ae7cd89080407a1070022e8ae2c8b4602b05c179fb,
0x2a8412b965071e56d8ab021548dc1b4ac124f44f614681e9845e4441382d7b07406c008ae2c8ba2d8c06016c590f17b3d8fb6d095251f136daf594ae104257e5e91e80f6152d13ced55c1b5e55e1a444,
0x8dc1b1145510d866153e19c691e8126cd845e6224f49f1382c0b489240bb561ec665a009419209ae059c94a08432cf029ca63acef529ae0022c8b6308ae2e1805b165070f17b3d8fb6d095251f136daf,
0x8c06016c590f17b3d8fb851b4254947c4db6bd6511443618671a5b35e49f0b4c6561ac6b4c5239cf6b4008b22d8c22b8b86016c5941c3c5ecf63edb4254947c4db6bcaa104ae5941c794ab0200155096,
0x71e52ac08551ae6b47b4ac124f44f614681e9845e4441382d7b0741d0008b22e8b6301805b1643c5ecf63ee147c4db6d09626041094c57e5ce87c7a1ec70615b9735b34089f60db51dc7b0022c8ba2d,
0x80ab0022d8b2308ba2b180ae16c5941cfb1043c5ecf6251b4595f125496070db795af2ac742709e6cdb919c6861984110ab0022c8b6308ae2e1805b165070f17b3d8fb6d095251f136daf2a8412b965,
0x1ec008b85c179896b8008ba2b160a86251b2a80302138250008b62c8ba2b2ad07104748dc3c551f30705c2a965790a80111b4e0087cc008b022081541d0008ba2d8c22c41cfb164602acfa6d0da71965,
0x369f58e058795b400804310fa25a394c53836c062a9af6206a6c58713d3b0412e4e42d110fe139fc4f0786c89f6cc7562c43560255c4e12223b808ba218cb6687e205a97408429cf043c86001ae25165,
0x22c8ac230841e00c060211d020008b62c8ae2e0fdc5088862b5fb6c060714008b62b0fc3e7ade8024860022e8b5070f0412185a1745f609070022d8b2308ba2b41c411d2373ec3c2adf3371ae1ec1c,
0x8ae2e2a8ae08c2116c591801e174df68db43795f075253ea390f1800f4080c437489f90484351437001b75a16a6e4e739c00238847248e002308b4f80fc3e85209319ac2288e211c922800358d483db0,
0x52dd343a1e002318bdd47690e768008b6308b22b8b8aa2b8230845b164600785d37da36d0de57c1d494268e43d3e83c6016b1a593111ec0643a0204810d5a51945560330601248d270bd270022d8c22c,
0x790f7258950996b19c696cdb764ce727c9c1107a6d48a7b01949df9094d54915882a0804889240bb23d22238e28795a438c629cf042c7a0000884dda3d0ec52e284390e002318bc083961e768f43c8ec,
0x3dc1d601e44947a5a4691d8775ad6a6e5b509c310dc9e27d226cc121c1454904357844129b08521f3161f0022d8c22c8ba2b08c210785b59caa2b8591805d37da36d0de57c1d494013ea390f1800e83d,
0x8b62c8ba2b87cdf08c1e6d0de3ea395903c0f5800e9f50756257ca9588008b2308b8df084591821f17d6468db487c008ba2b8b6308b0602b85b1640837c230841e59c5d2a9a36d0de3e8968e55f0f03d,
0xd16f199905d44811c6c5784a590d6352078388923dcb0d0008b6308ba2b8b01e08e1f0845e1716e090ac075672a514004e0474c16f8f97843d0d91f041200e56f1999011df20fcdf8920c3616400230,
0x305be3e5f20f83f0d1b5191b15809a0c5bd48071041f65204a520008c22e8ae2c8b41e08e1f085621785c5b8242b01d59ca9450013811d305be3e5e10f5f20f89626ca26c4645843647c100452048439,
0x2a96e520008b22e8aca81621f08c21078ac1716e59c242a514718008b2308b62e8ac08085482fcf6719a30f83f2b13668c008b22e8ae308b61f020df08c21079622b05c1796e59c243801d2a5140051d,
0x7783e5383d161132a5670fcc030dc624e1f5a8685a1b764c362644a545ba11c6764591002308b22e8ae2d368f62a058020230841e520a959caa7783e0fd36520008b22e8aca81621f08c210791444c24,
0x840749424079134594f034464dd370022e8c22b8b62c68ca8020230841e3d8da520090140744dde4943e0fc24539910c51653c0d11937644008ba2b8c22c8b4da078f668d480140908c2101d25090a8,
0x8ae30300a96e9b83a1480022c8ac210791444c0544c008ba2b8b22d68dc62a058020230841e4d8090140744dde494a9091677c43d4dc315a8685a1930d84a5451711c0e519370022b8b0084d80502423,
0x68c582a03b87df5091132a5f001008085672a96a1a1680d917039461200d459c664c44300e037d6b0e1557e44a185c163cff5209630c9e6dde9388e82d0d379a0b065d250e358d10b4190a525430022e,
0x87593000a742490215ac6b00042d49524008c22d8be313e22975509424008ae2e2a10d429495240082206366080022d0e83b2488f818d500209828d58280083210355060022e8b62c8c22b078234dc3a,
0x79a3160a84dc3b87c3a7d42444ca959caa7c0c0010e07180837d6a1a16864c36111170340e459461204750c6319df970838828d5418b57a94430c07135b84fde638815514ff7046b8208b525ac338d2,
0x45dc05180f49807049e951443700008c22c8b62e68c620c4580ee1f08c3a7d4390d4e00919137c4811d57579f913444185b07058f826243f4d535e0c81e0f1b47c701c43a5c00022d8b22e8c22b08c21,
0x7c8aa78dde7181e188685ad6a0e0315551610c124f8380022c8b4230841e0f03f1055264c008b62c8ba2b68dc62a05887c0808c21079370ec3a7d42444c042a5677c0aa64c350e4315a516188680356b,
0x22d8b22e8ae3068ca81619387c0808c21079c00f84010952551f23dc242a91378c042a4c20e16839c350d9170340e4f54611848141564f98f54cb00cd1a4f8008b22b8b8a808c215502444ca901058,
0x1745f59c210022c8ba2d8ad9387c0808c2168c582a13e0756e2a9547d43a4d80901d257d4008b22d8ba2b4f81d551a32a05864e1f02023079f50f43b7c1362a407785f50022c8b4230843e1004255154,
0x5b8fc371be3e4008b22b0862e8b4410e85a1745f2b41e7a136080022a16e7ac600f57b078008ac218b6308b22e2b45f1745a3e4410e809014072b1eb4943d3f0dc5edbe1641e0022c8b81e084237d45a,
0x5401e0022d8b0211043a0901d5401e0022d8b8410e81e7ec5e161807ec008b0218b62e8ac1e1043a3e5f860020164a87ed6e0f4aa495364c4037ec008ac0901d25494008b8218b6308b0f910460171fb,
0x153800d4e4c94f034284714f0022c8b43b0705214d514cc300a40d039180c0000862e8c22c3741c089651805c6f9ee371ee0022c8b81c0885e161ef7ec0008507715c50022d8b0210e841079fb0881c,
0x783d0ed500fdfb5385a17582538008b6308b22e8ac210edfb070225403f0f54e3f0dd079ee164a877c0501cac77938370a96f94f13d851a1845e4300b14e0022d8b22b084220ec1c77c075403f0783d,
0x881c3754e714e007dfb53df88d95f1745f165be624f87ec008b22e8b630714e01805c179ae6f8f853c008b8606b9ae0022c8b62b8b81e539c507c220f03f8dde22a5f1181ae7ec008b0218b62e07022,
0x429d3428008c62f759d73d5d7002308ba2c0862d8ac3f079c5091f82b5e801cc30241f7ec5f8d9f03dc5d59c1d57c59540f8380350b56a7996b1e46e054626ed456e0433f992538008b0218ba2d8c01e,
0x7d5f165be25cad7a00730c097edf03dd672a15053969574621116b6e82b289190380f0511c5144379c393a96a56c791ba086f09a42a0d864cc428008ae308c62f30cd93622386cbc22ccc73c8975d0b,
0x5a86e6edf43898e0022e8b22b0841e714247e0ad7a007025fb07e3617c5d59c1d57ca8165505ac2d0ad5d4644403c14639451b8435a9e70e58e0022b8b62e8b2300841e714e00fc247e05f174f807636,
0x714247e0ad7a0097ec1f8d85f175677c01d57d8e4284a1315d514350b4145a96b5187918848651460022e8b0218b62b8c03f079c5091f82b5e830c1f7ec5f8d9f03dc1d57c59174f83818e189686e035,
0x22c07c1d5a9152cd150022e8b0218b62b8c1460fc1e714247e0ad7a0c30241f7ec5f8d9f03dc1d57ca81645d540f838063189686e0355a9151b8156ed45388437d1923f8350022e8b22d8ac210fc1e,
0x79c5074240fd503e01f381fb7e23657c5d17cad7c0592a1677a0f76f80930c07518355adba0b42b289695751e464441281405d4547043454397e5e7184792c9bd6409a3fdbb1b632880d73620e11d45,
0x241cc22444000d936210364008ae2e8b22d8c021079c5074240fd503d945170f807cac7a003788f7450a86bdfb018608e11d2b45e0b0395751f1100b7a82b58c6f1998f7dc4310c008b22e8b6308ac21,
0x8ae2e8b22d0843f079c5091452b1e87ec1f1823800c4348013075503d85c3e1e23dd142a1af00806474ad53c97178e05751f1104a02dea7d9440ac712cc4658d5b7047319848269666c97828a0836624,
0xf237251650022c8ba2b8b6300841e7141f074e0091fb0fcf8540f6514602b05c1794f8e1e800c062b5147891d2a0f76bc4348013068440d82d599211cc6402d906c4482694251dbd134717d94700230,
0x258206083f540db858c820dc3688c6688008c22c36cbc326162f0008b23037219880ca864008b22d0862e079c50901d07d476b9657c55f0f058165f86245d51c008b22e8b4216b9c50742416c5a8d965,
0x18c796f574619ba6149a38c4912ca26ed3460c6d03c184e4af4aa192f2036888f22e1a32d9f2450089d9f001ff3219f3c0903c4a767c000862c8ba2d8c1473f03d0ed7b160597ec1e7c01f5b8dc6f893,
0xf43b5ec581645d7ec1e7c01f5b8dc6f8c26083f2b4a879df718cb261934124b2002300862b8b22d8b9470f43b5ec58165fb079f007c5d5b82d2b4206083f7a0093f0dc6f8c2258db2a1760a9e77dc61,
0x2497258db2a057615e61e46e055bb5c52b268e26e062619ba125054d15b2f0ed764bd85a232348120dce2f0008c62f659d931910761d90022c8ac210241f0942a4ad2c050140022c8ba2d8c22b51cfc,
0x8c22c0862b8ba2d7ec1e51c3d0ed7b161f02b45907c5d5b8206083f541e83f0dc6f8c2050bc67cb22f0008c22b8b22d8b82151c3d0ed7b160597ec1e7c01f1756e0b0ad081820fd507a0fc371be30814,
0x862c8ba2b5e9fb079470f43b5ec587c01f2a0597e0205b8aa495314d8034d8008ba2c8b62b8c0217ec1e51c3d0ed7b161f007c593f05d2b56e608203703f6f9507a0c2050bc5744b618631897a5e800,
0x7edf007c595e42a5d92d19c0e6193315051565590022d8ba2c085470f43b5ec58079360fd825e9fb5e1555702014979614685e4008b62e51c3d0ed7b1601e4d83f609fb15456615861a0635e1780022d,
0x862c51c3b0f57b2a1360fc58079822a93000c047edf007c590a9764b4670380f619331505660d401a0076144f4c8124ac2577dde080540022c8ba2d8ac2151c3b0f57b2a1360fc58079822a93000c04,
0x32412048008b5470f41e801ff22dff0022d8c22b8b02107c0400c0f4b4da51cfc078c82e59b875c332c92315a13c07c3c4a7048008c22c36e16870c8870008b22b7ec1e55420501e901d400022e8b62b,
0x5ccfc7040400c0f4b4e3368e1609831a217320b93241266dc37286d32cc524a25684f0240f129d9b0022c8b63051cfc7041e0f5857edf036e007fc8b401a685c902462485c008ae2c0841f0100303d2d,
0x8b0218ae2e8b5360fd470f43b5ec58079822a85460c6261856500a84c0031a18513d32035fb7c155081570a11c4cdf7185593ed7a36c596e90466e16320b96799e0022b8c22d8b0217ec1e51c3d7c01f,
0x32cb40022b086308b0da07c0400c0e4b4b8320b93259d70ccb315ab3c0873c4a721c008b22d8ba30151470f43b5ec58079360fd823ed7a7edf036c593f18318868618567dc617059e2589e6e5b900230,
0x51c3d0ed7b1601e4d83f608aa2a1306e4534cc0d4c9fb7c01f010030392d149851a054564fb5e8db164fc555f7500200b02d184632d1e05cdc1619e638c07308196dd293f90321e008061822c7c69595,
0x726012e0c8894816a4b50022b8b62c085fb079470f5f007c0400c0e4b600290b8894a40008f22dcf7248e224cb3c1c9002306ddb8259b80009c275b86fcfe2740008573704e3654008b62e8b0218ae30,
0x8c22b085fb079470f43b5ec587c0db6e5360fd82149851a0aa2a13014d33035322d056618633ec595e8fc19dc207c0400c0e4b5951ac9d15159254de258c327d7177c2e099ea064b578de62c12b3b4a4,
0x19dc26546b275b83f8b56fca0405352c12b0c9718721d8008f22dc72407c8919724624002308b62b8b02107c0400c0e4b42951c3b0b9513f01e2e0c83261d80c9122d973187c3c0a73c61d0022e8b62c,
0x2a9316f8a82fc976d1380022d8ad470ec3d079304e0014c0008b22d8c22e8ac2151cfc0ec3d7ec1e5ec58164a87c01f36d7a4d83f3ed822a93001003564546e45214d854cc680380d4b5322d05661863,
0x554101592e7e8266f4008ae2e8b630890a951c3d0ec054c4bf16938161806d0fb6d0008b4218b22e8ae24168a951c3b0f5fb4c03f7e180080a8495317e0008b62e8ae308905a2a45b51cfc0ec3d014c1,
0x79bd6cc655f4534e4104ec4f15d7c5546a095736cc008b22b8ba308b4218905a51c3b2a43d07df8015312a1803ec3f3f0aa16cc16d0966f8de7bc012fc067ec1e2709f6f5b51a8781957e5dc4f0a93b,
0x15312a1800fcfc2a85b305b4259be379ef0041e194665f4534e4104ec4f15d7c7e46a09573194008b22b8ba308b4218905a51c3b2a43d07df8015312a1803ec3f3f0aa16cc16d0966f8de7bc012fdfb,
0xa9950adb51a8786c57e5c9fa13c564edf97a4102c52e4ace23b63b671c9224906a9fa002308b0db079c8320c9204f0670cb670008b5470f41e661c832dc80022c8c22b8ba2d08624169470eca90f5f8,
0x7c0a94c5e1005f00022d8ba2b51c3b0f5fb07a242a5fa7840101d31890008ba2b8b22d8c0218905a2a45b51cfc0ec3d0781f7e005304062a931008bf6d0012a0de259807bdbe0fcfb6cc65709772709f,
0x7f9fd329fe0022c8b6308ba2b08530019473f22417060179fb7c01f5b8dc6f89336cac0f43b4c4a86bc5a25c200792e4e82c148537d97d1c4735cdc15d9c238d3a0022d8ba2b8905e2b1470ec3d7ec1e,
0x16802308970801e0fd300193a040114ed3c13c571497c628641997d6c97670851288e40a995599577a55c2c52b38ced7f8b7318c56847c71cc8324f0708008b62c8ba24181f007c5e7ed761716e51c3b,
0x199501bd73095f715d3b04d290b1f62cd5b1cdb2288977049a258c63160581089241cc72c921f5a729cca3c4f0318008b2308ba2d8ac2151cfc8905c1805e7edf007d6e371be24cdb2b03d0ed312a1af,
0x308970793902d3c1257f1bc665cc257dc574ed5b31a14848be329967dc00086308b62b8b22e8905c181fb179f007d6e0b4ac51c3d0ed313f0dc6f8c20793902c20709e824cdb2a1af168064c13c1257f,
0x7edf007d6e371be24cdb2b03d0ed312a1af168970782c7dc5214df660471191c16c49a7d8008c22d8ae2c8b8218905c181fb179f007d6e0b0202b1c27a0064c1470ed503f0dc6f89336c3d4c4a86bc5a,
0x2a5e86083f51c008b22d8c22e8ac2151cfc8905c1805e7edf007d6e371be24c2036cac0ec3d4c4a86bc5a709e8019307d95d12c534f18102c0c1cd2f5d82a0ec008ae2c8b6308b9c251cfc8905c1805e,
0x1078b01d0740041e2c090240003e51c40595650003e51c406b9ae0003e51c2141d07001478b44251c0051e2d10040001478b43e0f8008b22e8ac218b41e7ed470f624180ac1705e7c01f5b8200ec03,
0x7c2407514074002a83e1014707421091658ac0400d3f46c07084006262b8b8aa2a8001643e1005851d89624005962b8b8a8594005962e16459001658b858160000741f6b8245955f5940041e2c07c1f,
0x7025471003e2a93f51c000762b01c070001d8ac090240008565]

set_option maxRecDepth 2000000 in
private theorem checked244 : checkColumn 8 59186376 244 10 10 1023 63 238 81 leftAuts rightAuts specs 0x20010004003d44409dc722700fbf5100081a0a0017f00004618120000000000000000000000000000000037f000006185200000000000000000000000000000000200001010000000000000008fb0d7d101d420000102a2ef869b000c217800c048000a092c50a901000f42eeaf26da00000000000000000f5a6eaf27da000ed82f002a420000000000000000000020008460000702eeaf279b000d42eeef27bf0000000000000000000000000000000000800600c0000080000000000000000000004082104180c000a448600007f41000c086084880c000ae08600007f1f809809718698000000000000005f00a001101060800e00024c0400007f0000000000000000803082000000049568400011d51b07a631f76800a47f73c70e95ffe0e833870e95ffe0687b070e95ffa41730460e95ff 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c244 = true := by decide +kernel

private theorem glue244 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (244 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 244 10 10 1023 63 238 81 leftAuts rightAuts specs 0x20010004003d44409dc722700fbf5100081a0a0017f00004618120000000000000000000000000000000037f000006185200000000000000000000000000000000200001010000000000000008fb0d7d101d420000102a2ef869b000c217800c048000a092c50a901000f42eeaf26da00000000000000000f5a6eaf27da000ed82f002a420000000000000000000020008460000702eeaf279b000d42eeef27bf0000000000000000000000000000000000800600c0000080000000000000000000004082104180c000a448600007f41000c086084880c000ae08600007f1f809809718698000000000000005f00a001101060800e00024c0400007f0000000000000000803082000000049568400011d51b07a631f76800a47f73c70e95ffe0e833870e95ffe0687b070e95ffa41730460e95ff 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c244 autL_ok autG_ok specs_ok checked244 r hm hw

private def c248 : List Nat := [
0x7e41602fe2f97c0101818200c03110944e937c8020628120993cfd003ee0cfc7ebf000fb833e5f8fc00419f2fb7d801f30182be9f2007bc0a08f97c801ef02823e1ee0082c05eef7,
0x2b1814aa61b0dcae3d1e2a550c70f8751e0b7f045fa8b710304423462552cf46b1c4624721ba5eade3ea093853289ecf07765a5800fb83b41a4d12894400de58211bc008028dfc00,
0x828a046215cae0828e0041605032f85828187e9b0442513a753c6910ae13a0082c0a0704808dc6cf4491b442eb6d96d38002fbf209018140e0a017f988b00803a38da120a85d1204,
0x82c0609036b96ccae5788e0722412ba00600822a9d6394880209011d16d48db2d2cc010381410442513b8d3c331a8e82e1059a90729e0040e0b011408c428e31a49220349002065f,
0x2b181deb721adc009275b1c0104810dc6c170829104008140cc88d6b8544c277423c01020c0502c8d320020b012fc0cc8f975bb442f9004120b012f958c0be7f00208351d28ca200,
0x412045f82bd06e364931cdac27a91d6e0082405f85f8140e0a371b0c866557fc0020b74931dca6d133d1ea477a001f90281c12025f82955ff00080cc64571b0884a27728845090,
0x110944e9d413bd20e52c35d26047280207048095c6c2114241625648002070480bd13a821389444571b00404d749884505658bbc010480c0de8571b8d96e0101191048f108a164b7,
0x39b2592008240824352017950d90f17801048140528e52dbd0ae371b0502a826da3c10e10040e090182c09ca5b1abd0ae221289d3aef41241285831385dc694a002070480bd0aeb7,
0x1b95d24e52db85ac24590811e0704160c4976da705a2e368488e6c28869d4da1e8ec1ec12713178292f3cdce4f0f06576e6460c0188b0e370bac97b1d0f27a4cb399e5275000e475,
0x73002062212b4da60082c0609028186022132a944026e10085a8f51123401018240e04f441251ca5b2b8dc6c8f3223450e80a99001020b209040081c1203058117df707833d12836,
0x6a3f40a066c2200101814100e5800a1c20aa528d5380081c16022314239aa63670020705808944ed478189e0004936d9e00818884ed46a002085f82c0c68356131c8246110944eba,
0x824160465360593a8e488cc6a3a5f294823961244010282405f85f4e22020652ac01fe650040a090580c0d3888081aca2a21a291f23864108ca05110944eba328019cdb028020288,
0x4e994ca002fc0e090181415226d0bbf53a652398cd8d54e08846881a96d4ad71c881da230041154f51ca200104190cd549d00410be65550e072c232800bf041a8e94ac21c994005f,
0x21910d49e4eafd54381cb097e008217c6a3a5fafc010282405f85f08278ab007fa7801058140c20163538c4a9e6f8853c0082c0a0704808402c6a21a3966e375890b4d86d825c600,
0x140020b0481afc8e45640e174eb740a15400818884a275d2e8005f824060b0281afd7c351a3e5faaa1c161d845319b1b0221289d74f90017e07017639840210135dd80082c0a085f,
0x6c33c12c70040605045fbb0669d0a0a0aa3263aa970c70017e09025faf868357c8515428762e11ceb76000bf03110944eb85a0857000824047058763b00103824045024132d00658,
0x4160504759a4846b0827a0051640e072a408002085f814157ec70b1ac20ba802f86835553ad1ceb0041202fc2f95600ff80002050482c057eec190ccaa9d0a0a18e342d3108ab8,
0x8240420eb34980b63a6a23c0a5a1d00205058240420eb34980105802bc0740082404b63a6a3380a8f0323c010282c120210759a4c0421432070392c3a1a8e800410a2c81c0e5489e,
0xb1b424150b88c4600829953a437f08c460081415d64134914d8140b1942c0082c09d669208408a43351948a0081416025f81841d66930104742874114c4d4672e40620228020505,
0x530f4783f54aa1861f0e92516bd0617056ab72285bc7e3e9e1a0d13d124005f8141609011199010947296c02924a8d5e8371b33cdac23604904157eb88aed63d9e0ee983c0020505,
0x36b08d851768808e820abf524622c01c6a490d229523b6093094bc14bccbc490040e030282c10befb8388dca357a0dc6c5b320212801679b5846c092082afd713b440474915dac58,
0x23a48aed676988b0072713186bc1f8a54ec65b0685a2e452a41e5e333a5761e0c8c1508c0622c38dc2eb25ec763cb2d9a8124802070580c12045f11b95e85b320212801678486e36,
0x713b440474915dac5824af5822b1daa43e1a73a8480a80ea2d3ede061f8fa7868344f4490041603048117df7078312446e57a16cc8084a0059e121b8d8dac2361446a820abf5c443,
0x150ac76a90f869cea1531007c3f602a186b5268758a8b4f940f4f63419ceaca0f800ec793d330f40081c1603048117df70711b95e85b320212801678486e3636b08d8511aa082afd,
0x78339eaf12d091b024004060905810460018099594636513f8d4fe0040e090280c14befb83c18c02372bd0b6640425002cf090dc6c6d611b0a23541055fae2768808e922c15d7ac1,
0x7f04600130c144dcc8231ade0ce7a9ac01018241604241a06026fe089650e381b400dc15352788c6b78235c06a0017e0b028240606591c0d9fc118004c3051372882a6a5f278826b,
0x8e08361b000c22311802090282c04be110986200fe30a8c68a43685d8463438051ad47698401028241602fe08c002618289b84834351ac886169b39ea61004120b02120d07036,
0x31000c90182160b00032404100800192020703801cb018216cb60072c106a350008de88241000466132190002330a51280011985cae50008cc2f47a00047018215cae0011c106e37,
0x7e800daf44a17c6eed76800da362f8dde8c26100124152b984b6d66b0019f020a85400cf81048240067c0a0a6d3680002944924800014a020b66167b3c0064808040200324060a62,
0x5430c361d2722d7a0c06970569572284fe7c403755c862a26dc80036049e8e52894400fd1b048d8357138800ed8188206006140a0a6c3600185052190c00c28291c8e000aa08c2fd,
0x2fbd06c3530925c81a452a47a3b5b3045c4c5e0a4bce7798649ebb3f9f158ad419240023729606af42f8dca2cf0a95cc24736991285b493f46d03711b00e820930810a71e8f07ea9,
0x3bf5caed4a1b584372fbd06c356b004c20824a252eea0d0b914a91db0498bc14979cef30c93d767f3e2b15a834500046120ab89244728c0cb062411b19e077eb95da9436b09ac37,
0x308046a367a17c6ec236a51dae57e81d9e6c41188b1032891d24e20a8484697173a834a96d0ed824c5e0a4bce7798649ebb3f9f158ad41804002309055c49223946065831208d8cf,
0x57ab90c544d8f001018281c46362fbd0b03528b099e4736a4928152b96cc2ed323f4d8e204208248a3025c02a74b0f478a9602a0364d0eaf116290627cfe7c402695c544b80010d6,
0x5d9fcf8ac56a0d580080c1446e51b1606af42f8dca2cf239b524940a95cb6617699206fd711b10412610212e8a3029c7a3c1faa580a86186c9a1d272f1161f1482818a14f9fcf880,
0x46031161c6e17592ac7b1d8f2cb66a04f20080c14c4d66781dfae5410d86a6c1b97de8c24a248da477696206517105424231e069523b6093178291ead85cda2f39c328a303192e66,
0x250020b011b189e85f6b308da947691d24e57e81cd903289610435091902a572d9846ecf7dc1e0ce22188d14604b8f034a91e8ed6cc6608b45c4c6d2f01e6614aecbc307387832a8,
0x8398480a80ea2c18a71fb0c9cbd4b3783e7d681e1f60011849283636bd0be376b395fa07679b10503289886a58321e42a572d9847a3b53ad9821a17368bce779864948c63030e08b,
0xa95cb66132388f28209020522f252a4361a74a854e401faa1e4c30e9349648459e818fb071fcf88042ab93654570006c372fbd18494491b48e121aa08b0cf321b02a5b2bb95acfb,
0x5e2b978005e3b4522900020c8c20a95cb64736a50f2cf713586a1249185ca518196104955e030988b5e9bc3a2b162a140400db9d780076945fa36363946a622c40de86d2f8dd9ec2,
0xeb9424354116150e5001b19e1d0e801d2e520394004a360a578fd4f9b0004a360a46cfd74ba4004a2886c9400250d82435362a49400149289400]

set_option maxRecDepth 2000000 in
private theorem checked248 : checkColumn 8 59186376 248 9 9 511 63 156 76 leftAuts rightAuts specs 0x100000000000000000000000000000004e00000618300007f000044182200000000000000000000000004100000279000004190000000000000000c100000000000000000000000000000060000d00000000000004000000001000000000000000205a687000102800022030004040200220200000000439000000000220f220300020822002000000025000000000004000000100000050202002203000c0002aa200200000400004000000010000000110000000000000100000000000000618200000000008608600000000000200000000000001000000000000001400000000000040600007e00000000400200000008000000007f80000040400007f000004100000001000010000000000000000000000009521000e01fc804040070001ff000042870c05ff600012000095ff04000a400a01ff 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d952480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c248 = true := by decide +kernel

private theorem glue248 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (248 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 248 9 9 511 63 156 76 leftAuts rightAuts specs 0x100000000000000000000000000000004e00000618300007f000044182200000000000000000000000004100000279000004190000000000000000c100000000000000000000000000000060000d00000000000004000000001000000000000000205a687000102800022030004040200220200000000439000000000220f220300020822002000000025000000000004000000100000050202002203000c0002aa200200000400004000000010000000110000000000000100000000000000618200000000008608600000000000200000000000001000000000000001400000000000040600007e00000000400200000008000000007f80000040400007f000004100000001000010000000000000000000000009521000e01fc804040070001ff000042870c05ff600012000095ff04000a400a01ff 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d952480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c248 autL_ok autG_ok specs_ok checked248 r hm hw

private def c238 : List Nat := [
0xa2a200a7ba9fa8a800b0b8bcb1b000bdbba0a1a100bdb9a5a7a700bdb7b0b000bcb8a5a6a500bbb7a5a5009fba9ea0a000ba9e9f9f009db7b99e9e00b9b79d9d,
0xacbbb7ad3e3e00abba9facac00b0b7bdb5b500aab9bdabab00b0b8bcb4b000a9b8bcaaaa00b0b9bbb3b000a2ba9fa3a200a8b7bba9a900b0b9bbb2b000a1bbbd,
0x2a7986983f45594147918600bbbdbcaf1f1b1d9b7f34352829872800b7bcb944535f4a003ebb747119ae00b9bb3e12111b1c741200b7bcb8ac3e424aaeafaf00,
0xbcbdb9af3ebb74565c0e9971194c00bb3eafbdb8bcb91b289791515d505a4c546f6f00bcb9bbaf3eae7452191c797400bb1f1d7f9100bc3eafbdb9b7bbb825,
0x5b5531301e23467d72932429184e0a798d613f350790695939676100bb1f1d789800bbaf3eb9bdbc4c13555b1011981f1b1d784c00bdaf3ebb4c1b6f9786344c,
0xbb3eafbc4c3174565c0e71191a7d9c2a7100b5b7bbaf3ebcb94cb602011310115f407a61781a7079526100b5bcb8af3ebbb7bdb91310114cb601025f40980403,
0x716b1b6100b5bcbdb9afb8bb3eb7617147411d1f4cb602014f31307a8234505a6b0e0f52596d79090b3f205e65720439156762076b003ebbb8706b456b00bdb9,
0xa2b7b93ebda402010d0c75405f5a1c1b5832338168363600bcbdb93eaf5259969600a2b7bdbbaf3ebcb90d0ca401024a589734355a9881191e7975527500bb61,
0x2796193f993235376364016400b9bc853e0d5396709600bcbb3eaf27261b1c7d0d00a2bbb9bcb73eafbd0c0d58a401024a751c405f5a368524439964378500bb,
0x6430b601024b191e700f52594a9a544b00bcb5b7bd3eafbb4b643130b6024401683527267d9c1f4b00b5b7b8bcb964b602534b444e57924b00bcbb3eafbdb744,
0xafbc4b31853ebdb9191c7925528c705a1c00b5b7020200b5b70101004cb8bd4f4f004cb5b6b5004cbd3131004cbd3030004b854c4c00b5b7bb853ebdbcb9530d,
0x3435505a137a70201a3f45729c6a1429596c917f4871225e55837e0338678f3a2d8e4c004baf853ebcb9137970527000bbb7854b0102b91b4012715f131300bb,
0xbcbbb8854b0201b9574e1d467193115700bcbbb8024f85b7bdb970453f574e2a253450926a035967893c3c00b5afbbb83ebd4f8501bcb94bb74c311c61068c,
0x4c6135505a13707a191a3f459c6a29597f46225e83083d66220085b5bdb94baf3e6106255a3c13702f7a7b202f00bc0201b74baf3e3031bb5725684079821a25,
0x220040b9bd5a5a0040b8bd50500040bd35350040bd34340030020131104bbbb768259b404000bb854bb91a1f7071101000af3eb74f85bcbdb94bbbb83130012f,
0x7b67213a8430006ab9bd5959006ab9bc5252006ab90f0f006ab90e0e00455a854f506a6a0070b8bb45450070b7bb3f3f0070bb1919005a7070005a1313004022,
0xf7878004e5a02500f9292003057570030b8bc4e4e0030bc2a2a00bcbbb83052455001b522b7134baf3e34593f7040313510199c2c298a7f3b4665885e062b03,
0x5737c84163a948b492e80310071b8bb47710095b8bc4d4d00114b85717100b70f020e4e95950078b9bc54540078b911110092b704b70092b703030057135a10,
0x135a721300703eaf4b137b4b007670207000310f5a131076760078b7020f505a4e70b50e854daf3e313510196a4011710359342a5257544b1314177277606e21,
0x3c629207620013020eb70f626200225a40303c3c00136a1513004b222b220070853e]

set_option maxRecDepth 2000000 in
private theorem checked238 : checkColumn 8 59186376 238 8 8 255 63 108 53 leftAuts rightAuts specs 0x400000040833000000000000000000000000000000000000000000000000000000000000000000000000000000510000041800000000000000000000000000000000000322f02030001020200020000000006800299000000000000000000000000000000000002a022930000000000000000000000000000000000000000000000000280020b00000000000000000400020d2001000142020000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000007700000000000007e00000000000004500000000000006d00000080800001a00000000000000700000000000001700000000000000000000000000000000000870014ff005052000001fc000008400601fc00000000000000000400400e01df0000000000008c00000003001433 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003624a248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018954800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c238 = true := by decide +kernel

private theorem glue238 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (238 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 238 8 8 255 63 108 53 leftAuts rightAuts specs 0x400000040833000000000000000000000000000000000000000000000000000000000000000000000000000000510000041800000000000000000000000000000000000322f02030001020200020000000006800299000000000000000000000000000000000002a022930000000000000000000000000000000000000000000000000280020b00000000000000000400020d2001000142020000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000007700000000000007e00000000000004500000000000006d00000080800001a00000000000000700000000000001700000000000000000000000000000000000870014ff005052000001fc000008400601fc00000000000000000400400e01df0000000000008c00000003001433 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003624a248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018954800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c238 autL_ok autG_ok specs_ok checked238 r hm hw

private def c246 : List Nat := [
0xd4393aae5000d3d8d5d450d400d2d9cfd3d300d1dadbd2d200dbdad0d1d100cfd9cdd0d000d9cdcfcf00cdd5d8cecd00cbd6d7cdcd00cbd6d7cccb00d8d5cbcb,
0xa95e6b37c62fcf00d4dad79ea96b7100d4d5d6dad737575e6bae5a616ebe3700d7d4d5dad650b337575e6badae715a61bead00d6d7d81d1c0d0c302ecad300da,
0xd4d8d5a9575e6bbd1297be545700d7dad8dbd6d46c2c2dd2add9126597ad00d8d4dad6dbd7206cd9cf2d37aab3616573c7d200dbd82a7b37b3d900d4d6dad7d8,
0x1c302ea72f00d4d8dad7aeaa2f6ba5a500d8d7dad4d1a96ba52e2f37d100d82bd9a72ed100dbd5d8d7dad6206cad572b7b51d9b32e385e6bb2bd60ad00dad7d6,
0xb25759c700d4dbd7dad67265d06ca96b5e201cd2c712c700d8dbd4d6dad72c2d3750b3d96573aa616ec76500d7dbdad4d8721d1cd1393a2faea52ad000d7d81d,
0xd5dad7652b7b51d9b32e385e6bb2596dbdad00d7dbd8dad51c1d7265d0216cc72a2b7bd9a8b32ed3ad38b259d000dbd7d4d8dad57265d06c201ca938c7302ed3,
0x55c000d82c2d50cf00d4d6c30c0d9db000dbd6d8d5dad7d4512b2a66747cc30c0d9dc92e53701f24a350b0233184a1288400d4d6dacfa9120c5e971200dbd8d6,
0xd7dbd8d4726ad0c765327bacb33ed000d6d7dbd8d466747cc3c600d7dad6d8d471a920385e6b9fc2302e0cc6b26d7100dad4d7d6d8d5585f6ccf9ec31f0dc0c9,
0xdad771b87b385b6370b559606dc15b00d7dbd8d5da517b2b2a3a726a1d1c2fd1a737477d5333b48d3d3b4db1b742d100dad7d86a1c393a6ccf2f50a52a3a00da,
0xd8dad53a726a1d1c4766742f122a2b7b513137c9a7acb463687d3b5a438abb074c904c00dbd54b4645898a034b00d6dad7d85f6cc02a2b50b02ec000dbd8d5d6,
0x7e044cd17f8d88a6194d4e7980b790425c0809ba91924f6800d5dad8dbd7d6d41d66747c6a1c3a2f122bc90f51a7530d2a149a137e4c0a9880184c00d7d4d6db,
0xdad7dbd8d4683a6a1c747c4c2fab12d12f00dbd8d4dad6d7d53a726a1d1cd0474866747c2f122a2b7b5137c9a7b463680d0f147d533b5a6e9a8abe6213021e,
0xd8d5c7d4d72e54991e2123a7a12428859900dbd60c64ad7f00d5d8c7d6d4542ec40e1113999d1a1b7f9900d7dbd8d6da6a723a2fc765d92b7bad2eb360b238c7,
0xdad6d8db35365d1b5eaf7db5b946af00d6dad7c7d45e6bc25e00dad5dbd85636352b51b24b7db91b00c7d8d5dbdad4712a2b7b51317f99d93744b53b3cae9900,
0x68b7500d7d4c71f249f9f00d6d40f14979700dadb3635b5b9464600d5d8dbd4da522d2c653744451baa3d3bb96500dbd8dad57b51b58c591b00d4afab999900,
0x7b2bd9adb32e6038b2b300c7dbd636af714467ad4400dad8d5db5265353656757b514b89b9443600dad6d7dbd8d5655d562c5e46494a4467757d979fca55c105,
0x4500c7d6d7d49b1e1fa4c4a7ca250e2014809469ca00d4d6d7c7bd860e0f7a9b9dca161024949b00c7d8dbdab3454436af717bb5b9383800c7dbd8d6da36af71,
0x6471ab2a2b7b5184c9b01f242e5333a3379c23b415835a960b87291f00dbc7d5d6dad7d4d836af9971ab2a2b7b517f3144b3455b383b3c59606dae8c2e0a8fca,
0xd658c7600c38c60c00dbd8587c367c00581f1f00d7d5dad6c7585f6cc0cf565dbc5800d7d4c7dad66c5fc0c35dc000d5dad7c7d4d8dbd6454766747cc60c0d5d,
0xd4c7d87c0c58dbd6a3302e880d649db3660d001fd8dad6587cd5d4c70ca3542e30c6c438af0e11593f4171c89dac5163317eb198043418c580260a888800da,
0x827010116601b2447f8c3f4104b1ac3431a027c586170a81b10071d5d851510071d8db7b7b0071d82b2b0071d82a2a005d58c77c717100dad6587cc75dafc65d,
0x7c1f71d4c778ae5a82023d3bb2537d3847378e854d4e28b78f90a1425c080931ba93a24f799279002ad8dad7dbd67b1fd52b585d717cd4c7510d211e2e54a7b0,
0xd45d587c711fc77b510cd6d5d8db2bda2ad70d6f771e21b137ae3d3b5a6138b2be667d530f95bf790a8f864d27b6a24031ac7900582bd82a5ddad5d7db7b51,
0x66660023d82e2e00795838380023c7d42a22a3230079d7da6d790079d723230079d72222002b7cd87b5ddad7dbd62ad4c779246e7620a72e37aeb4626f64c479,
0x662e2b747cc7b0740038d7db74740038d6db]

set_option maxRecDepth 2000000 in
private theorem checked246 : checkColumn 8 59186376 246 8 8 255 63 97 68 leftAuts rightAuts specs 0x1000006186300000000000000000000000000000000001000006180200000000000000000000000000000004202252003000000000000000000000000000000000002a0229b00000000000000000000000000000001000220265b000000000000000000000280061a0000000600004000000000000000000040300f2203000400000f20020004000006200000000000000000000000000000000000000000000000000e00000000000000000000002400007f00000100000007f00000002000004f00000000000007f00000000000000000000002000005f00000000000000000000000000005f00000000000000000040070001fb00050a400201ff00000000000000000100400601fc404010020201ff106010020205ff000000070090f3 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006255248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c246 = true := by decide +kernel

private theorem glue246 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (246 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 246 8 8 255 63 97 68 leftAuts rightAuts specs 0x1000006186300000000000000000000000000000000001000006180200000000000000000000000000000004202252003000000000000000000000000000000000002a0229b00000000000000000000000000000001000220265b000000000000000000000280061a0000000600004000000000000000000040300f2203000400000f20020004000006200000000000000000000000000000000000000000000000000e00000000000000000000002400007f00000100000007f00000002000004f00000000000007f00000000000000000000002000005f00000000000000000000000000005f00000000000000000040070001fb00050a400201ff00000000000000000100400601fc404010020201ff106010020205ff000000070090f3 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006255248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c246 autL_ok autG_ok specs_ok checked246 r hm hw

private def c250 : List Nat := [
0x92911211760f748a0093949038363c7f8d008b94908d3838008a958b8c8b008a95888b8b0095888a8a0088909489880086919388880086919387860094908686,
0x8f009392919638454b5067482b4a11816e48009196934853784800949323288180208100969238944b2b4a114e15956e23262867670092941211292527689500,
0x9293389691667f4e15541f6e774444009238171811668b009193100b095e5d1e5d0093389491080e1d226a5e3e0e00939438212025266b8e0093908b38318f8e,
0x38282623154c2a4b48656f0096386f6c2a2a0093381d226a6a0094919360435d851c63009277124e8b79630e790092914e8b4416797708770093381e1f6b4e00,
0x2021523415164c617012558561009392389490342125957f1318645939340094933896922326286f772a2d516d7e4a5100949692386f26234b48647700949692,
0x682c009491939692463f2a2c4b5070804d5000949192969338463f0c232851692a1e454b50787d6745009493969238272569502a4c957e690094929693272529,
0x5f631d450096932152857055520038924e7e5015500038924e7e661650009491929093453f0d0c29273b6150393e2c72131475367b8522720094922729191517,
0x3c65583b840092919394901b1a8f090860611412333116185c56733e323a8032009490843b5758028400939291941f1e8f09081b1a7a17187c42848529610093,
0x75073b05768a14666523140090939192600d8f09311b7c121419585800909384355758025800909193928f0908311b1a601e1f61121419328460009094388423,
0x8f94915150793f79009391923894901a1b318f0809603f19141316187a1264395657038f009391928f09081b1a19177a19009193909238945836600d0c8f09,
0x8f514444009194168f50443f4400928f1618725179508e16009296388f931816134f4a95514e6e536b1c216218009238939094918f1613257e6433393e727172,
0x551d223770475a74090b5e470096904a302f06015a5a004492964a4a004492121200449211110090949138168f938d44253b412c75420a0d0f7f1c1f215f4400,
0x382f306e300051428f4e4e004244484400428f515100449692119312169491292527412c954c47832021527b4242009444929390961211918f954c413b272529,
0x129293168f916c3e392410683a5b0304098285151c755d0d390091938f10091d225e0900964a5142382d2e6e2d0094911112309692494368704c6800964a5142,
0x8e8e007a91943f3f004a443896938f42302d121194906c24397a55370e70743a7a002d38444a51169312119491396c248521837a407a00384a94442d30904e51,
0x94763d008e91944394008e90943d3d003f8e0e1112838e003f9194403f003f910f0f000e163f12518e4e8f633f00428f5116124e3f8e94910e6a453e0e007a8f,
0x3d949093369300940e0f16127c94003d12160f]

set_option maxRecDepth 2000000 in
private theorem checked250 : checkColumn 8 59186376 250 8 8 255 63 86 33 leftAuts rightAuts specs 0x490000041823000490000021002000000000000000000000000000000000490000021100000000000000000000000000000000000000000000000000200220300000000000000000000000000000000000000020300000002002203000000020022000000000000000000000002002003000000000020000000000000000000000000002200000000000022030000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000003f00000000000000000000000000005f00000000000000000000000000007e00000000000000000000000000007b00000000000007f00000000000000000000000000fd00000000000000000000000001fc000000000001ff000000000001ff000000000001ff000000000001f5 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d952480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c250 = true := by decide +kernel

private theorem glue250 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (250 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 250 8 8 255 63 86 33 leftAuts rightAuts specs 0x490000041823000490000021002000000000000000000000000000000000490000021100000000000000000000000000000000000000000000000000200220300000000000000000000000000000000000000020300000002002203000000020022000000000000000000000002002003000000000020000000000000000000000000002200000000000022030000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000003f00000000000000000000000000005f00000000000000000000000000007e00000000000000000000000000007b00000000000007f00000000000000000000000000fd00000000000000000000000001fc000000000001ff000000000001ff000000000001ff000000000001f5 0x1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d952480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c250 autL_ok autG_ok specs_ok checked250 r hm hw

private def c252 : List Nat := [
0x5ed2cfc01ebdf774facf201c3e6fe5c0070f9bf8ef01f37f0e003676f7bf780d9dfd6ed803678f3b7600d5e3cecd803577f5af500f7db56a,
0xcc03bfbede19bd831ad8118363e112cc079f5d992b619d580f5efbb2f221d3e081b3192a5e51700cb876f5d5674580387bedcd93201ebdf6,
0x88248689e7a780f3dd936f5dbdf84e4888874f820694594b3b068dad6fca32586bb46188e807aeeb1b3601efb3556ac079f5efb3254bda66,
0x35f2282364889c3d4cb69898f08f5a03dfaf2e88a14695ad7346e7932d56a8064dbd58ae72b80edefc436ad215e6a03cfbf0dbd434a488e5,
0x22893562d09d15c03c68a52d16a062f276212a2fddb8e5c3db4e407a6ccbdf9aa4889a36b6ca64492b692cb40326ddbbfaf3efc2d749dbd5,
0x2138480f0347d09a03d79f07cead74488d32b3718e1f830006de048b213700d9a03df9f5549114c892562ce74693e90036f1e7b7af7dc924,
0xaab5209265a9d93a7e90901e7d122280e1ea74c0796ccbd7bf092a922226ca03da6263ca3c480f3ebbb2f7e1b245a48e9fc081e588337089,
0xf7e3d09904438524f2515a6fddc421a7220d203bf80e1418a1a3e44801e7d7bef4c4bf7649e40d2f0077f2243850644996934c0796ccbd11,
0xf1eb31757efbb6ce851bf86d6bde36432943352b80d2d95ab01a5b66cc034b62e5c077f3ebc112425d850f4de4a2b234e5be80764d203bf9,
0x262868f963c057f262b80afe4b16015fc932601dd7ae03d77565f3783474fbb6d7854d7603df8f4c9b1f3a68842183a8518282c3601a5979,
0x97e3dc19600710185abcc980060e265abcb96002f81c38005f0306000be3dc284002f82040005cc5c7abbc14077ae589830a1e48501e2b96,
0x264bd2ca113a8c804cf266600]

set_option maxRecDepth 2000000 in
private theorem checked252 : checkColumn 8 59186376 252 7 7 127 63 62 38 leftAuts rightAuts specs 0x410000000030000490000001000000490000000000000000000000000000000000000000000080000041100000000000000000000000000000000000000000000000000000000000000000002203000000020020020000000200200000000002002203000000020020000000000000000000000002002000000000000020000000000000000000000000000000000000000000020000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007200000000000000000000000000007200000000000007f00000000000003300000000000007b0000000000000370000000000000000000000000000000000000001f4000000000001fc000000000001ff000000000001fe000000000001f600000000000040 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003654924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c252 = true := by decide +kernel

private theorem glue252 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (252 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 252 7 7 127 63 62 38 leftAuts rightAuts specs 0x410000000030000490000001000000490000000000000000000000000000000000000000000080000041100000000000000000000000000000000000000000000000000000000000000000002203000000020020020000000200200000000002002203000000020020000000000000000000000002002000000000000020000000000000000000000000000000000000000000020000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007200000000000000000000000000007200000000000007f00000000000003300000000000007b0000000000000370000000000000000000000000000000000000001f4000000000001fc000000000001ff000000000001fe000000000001f600000000000040 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003654924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c252 autL_ok autG_ok specs_ok checked252 r hm hw

private def c254 : List Nat := [
0x6e4751777700999a953337858d00969b984555666600989a952f38808e008e959b8f8f008d969a8e8e008a97998d8d008a97998c8a008a969a8b8a009b958a8a,
0x96404586400099959b1a33875f27730096979b98955550452a2976532d730405615300980f107d0f009918196a5100969808070f1066660098969b9727444f54,
0x3d4200991f1b1d6a6a009a9b974e494d52874800979a9b964e4942488742009810176b6b0099967a7f3d3d0097999b989a4e49861c1b6e875720776f20009a9b,
0x1217837e4c7f009897999a9b961114166764784a4f3b414688780097989b9a0b0c6a4e496942586e872922204900999a9b971a1c1e694a4f856900970c42486b,
0x323a9490919293840097969b9a980f7f0d4d5228445489642413844d00959996333b597d009a97980f7f4d0d237d7c120d009b989a15566c88232300989a977f,
0x8585009a9b9996433e3a3c408900999a9534388657009b9a9784924f7786224b73687300999b98271b1c776e5777008d5f92008f959a9236909136009599968f,
0x5f60290e009996959a979b083901068589433e3a740e4b505d2092270e0098999a953935302e33378239009695858908075c5b030800999a9b96433e3a3b3f44,
0x333781340098999536342d328e8e00959b360e9a9638046029476f5a3f29000e3636009b9698999a953a3e430e2f34385780660e009695979b43080601390e4f,
0x950e9a9b97544f44272d3275494b502027008f9b97950e8e2526904e0102536326008f8e61908e00950e9b96348e0504292744615a47610098999a9538342f2e,
0x268f360e9599989b978e3c393303279193544f2818940b0c7c5e56506356009b8e979636269895990e27544f4472590b0c0a3c5a40311819650f3c00969899,
0x533b734a016f62212b707000989b993626979a494b5086201b1c5842200036268e98950e999653732d757b3b3b009b999526369a974f3c333756776d4b496833,
0x95979b988e99360e9a9670181932840b0c0f6f4550557d516a78641c4d3f510099952636338e9a97840c0b325f0337396f5e4b6f000e97958e9a9b3326368d20,
0x955333518e6262007395019500538e263620737300200e535300322020009995979b980e8e51129632846f0c45505559790932005195982e51005198121200,
0x1c1b329b2b266e260022991c1c0022991b1b0022533632268622009a9b2b26362122712200629b2c9b00629b2b2b]

set_option maxRecDepth 2000000 in
private theorem checked254 : checkColumn 8 59186376 254 8 8 255 63 75 30 leftAuts rightAuts specs 0x400000000823000080000001902000490000000801000400000061003000000000000000000000000000000000000000000103000000000000000000000000000000000000002030000000000020000000000000001000000000002000000000000020000000002002001000000000020000000000000000000000002000003000000000000000000000000000000000002002203000000020000020000000200200300000000000000000000000000000000000000000000003f00000000000000000000000000003700000000000003700000000000003f00000000000002f00000000000004700000000000000f00000000000000f00000000000001f00000000000000000000000000ff00000000000174000000000001f7000000000001ff000000000000170000000000001b0000000000007b 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d49248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c254 = true := by decide +kernel

private theorem glue254 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (254 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 254 8 8 255 63 75 30 leftAuts rightAuts specs 0x400000000823000080000001902000490000000801000400000061003000000000000000000000000000000000000000000103000000000000000000000000000000000000002030000000000020000000000000001000000000002000000000000020000000002002001000000000020000000000000000000000002000003000000000000000000000000000000000002002203000000020000020000000200200300000000000000000000000000000000000000000000003f00000000000000000000000000003700000000000003700000000000003f00000000000002f00000000000004700000000000000f00000000000000f00000000000001f00000000000000000000000000ff00000000000174000000000001f7000000000001ff000000000000170000000000001b0000000000007b 0x1fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d49248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c254 autL_ok autG_ok specs_ok checked254 r hm hw

private def c255 : List Nat := [
0x9320067c522400878b34486020e3cb0e180838f2c28203362830403ac595dba00e31e474e8038c791cb8019713870017e2c6c1800c7897af,
0xb002ae2d15ab00a98f3d5aa028e4cd52a00a393353a2028e3cf4a880d18a8d1012b1679b3404ac79a64a012b2659728048c99654a01231e6,
0x9e022e7d31a300799f43d7a018e5d0c99004d934274c02c63d166c80d3a26ce9a034e78716280d399d3c78034e460c5880d38d32601a7158,
0x519342a5402d65cd72d007b9b4bf7e01966ced1a0051973a95002d65cd6ed007b9f43e7a01966cecd9004d973a85002ce4cf6ad009ba34cf,
0x9fa32a0445cb809f9f150213c063d184ae100ff2e28035f80bb8b4dfbe02ee3d17ae8069934b66801563d2ad580b5933ddba01a65d0d5a00,
0x2e5c046cd8a38e8c015e9c73f466c4116060e64793487c58c1c74780698b363061093702088971e4cd8400d3167c6dc101080c894364403f,
0xc9a0b1600b31e82b8c02cc38402cad5eb00579f4659eff34608b0b893c68518421439c58033699f192a33468067d13cb89102c61e3c0230f,
0x5afac5cb0063bead6df0186b5fc17c02c]

set_option maxRecDepth 2000000 in
private theorem checked255 : checkColumn 8 59186376 255 7 7 127 63 69 20 leftAuts rightAuts specs 0x2200000000000002200000000000002200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000240000000000000000000000000000240000000000000000000000000000010000000000000000000000000000010000000000000040000000000000050000000000000050000000000000050000000000000010000000000000000000000000034000000000000300000000000003400000000000000000000000000000000000000000300000000000003 0x3fc000000000000000000000000000000000000000000000000000000000000292492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005249248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524924800000000000000000000000000000000000000000000000000000000000000d4924800000000000000000000000000000000000000000000000000000000000 c255 = true := by decide +kernel

private theorem glue255 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (255 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 255 7 7 127 63 69 20 leftAuts rightAuts specs 0x2200000000000002200000000000002200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000240000000000000000000000000000240000000000000000000000000000010000000000000000000000000000010000000000000040000000000000050000000000000050000000000000050000000000000010000000000000000000000000034000000000000300000000000003400000000000000000000000000000000000000000300000000000003 0x3fc000000000000000000000000000000000000000000000000000000000000292492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005249248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014924800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052492480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524924800000000000000000000000000000000000000000000000000000000000000d4924800000000000000000000000000000000000000000000000000000000000 c255 autL_ok autG_ok specs_ok checked255 r hm hw

end RamseyHeavyCert

namespace OMA.R45

private abbrev Rows := Fin 8 → Fin 16 → Bool

private def Maximal (r : Rows) : Prop :=
  ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
    IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
    lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
    lexValNat (extendRows 8 r) (colOrderNat 8)

private def firstColumn := (List.range 8).map (fun i => (i, 0))
private def laterColumns := ((List.range 16).drop 1).flatMap
  (fun j => (List.range 8).map (fun i => (i,j)))

private def word (c : Fin 8 → Bool) : Nat :=
  lexValNat (fun i _ => c (Fin.ofNat 8 i)) firstColumn

private lemma lex_append (f : Nat → Nat → Bool) (front tail : List (Nat × Nat)) :
    lexValNat f (front ++ tail) = lexValNat f front * 2 ^ tail.length + lexValNat f tail := by
  induction front with
  | nil => simp [lexValNat]
  | cons p front ih =>
    simp only [List.cons_append, lexValNat, List.length_append, pow_add, ih]
    split <;> ring

set_option maxRecDepth 4096 in
private lemma lex_split (r : Rows) :
    lexValNat (extendRows 8 r) (colOrderNat 8) =
      word (fun i => r i 0) * 2^120 + lexValNat (extendRows 8 r) laterColumns := by
  change lexValNat _ (firstColumn ++ laterColumns) = _
  have hlen : laterColumns.length = 120 := by decide +kernel
  rw [lex_append, hlen]
  rfl

set_option maxRecDepth 4096 in
private lemma word_mono (r s : Rows) (h :
    lexValNat (extendRows 8 r) (colOrderNat 8) ≤
    lexValNat (extendRows 8 s) (colOrderNat 8)) :
    word (fun i => r i 0) ≤ word (fun i => s i 0) := by
  rw [lex_split, lex_split] at h
  have hlt := lexValNat_lt (extendRows 8 s) laterColumns
  have hlen : laterColumns.length = 120 := by decide +kernel
  rw [hlen] at hlt
  omega

private def rotations (k i : Fin 8) : Fin 8 := i + k
private def reflections (k i : Fin 8) : Fin 8 := k - i

private theorem dihedral_auto : ∀ k : Fin 8,
    IsAuto 8 59186376 (rotations k) ∧ IsAuto 8 59186376 (reflections k) := by
  unfold IsAuto Function.Injective
  decide +kernel

private def isBracelet (c : Fin 8 → Bool) : Prop :=
  ∀ k, word (c ∘ rotations k) ≤ word c ∧ word (c ∘ reflections k) ≤ word c

private lemma maximal_column (r : Rows) (h : Maximal r) :
    isBracelet (fun i => r i 0) := by
  intro k
  exact ⟨word_mono _ _ (h _ id (dihedral_auto k).1 (isAuto_id _ _)),
         word_mono _ _ (h _ id (dihedral_auto k).2 (isAuto_id _ _))⟩

private def light : List Nat := [0,128,136,144,160,192]
private def weightThree : List Nat := [164,168,200,208,224]
private def weightFour : List Nat := [170,204,210,212,216,228,232,240]
private def heavy : List Nat := [218,234,236,244,248,238,246,250,252,254,255]

private theorem bracelets : ∀ c : Fin 8 → Bool, isBracelet c →
    word c ∈ light ∨ word c ∈ weightThree ∨ word c ∈ weightFour ∨ word c ∈ heavy := by
  unfold isBracelet
  decide +kernel


private theorem packedBits : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) i =
      (word ![a,b,c,d,e,f,g,h]).testBit (8 - 1 - i.val) := by decide +kernel

private theorem firstColumnBits (c : Fin 8 → Bool) (i : Fin 8) :
    c i = (word c).testBit (8 - 1 - i.val) := by
  have heq : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] : Fin 8 → Bool) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [heq] using packedBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) i


private theorem light_proved (r : Rows) (hm : Maximal r) (hw : word (fun i => r i 0) ∈ light) : HasClique 8 59186376 r := by
  have hb := firstColumnBits (fun i => r i 0)
  simp only [light, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h
  · rw [h] at hb
    exact RamseyColumnCert.glue0 r hm hb
  · rw [h] at hb
    exact RamseyColumnCert.glue128 r hm hb
  · rw [h] at hb
    exact RamseyColumnCert.glue136 r hm hb
  · rw [h] at hb
    exact RamseyColumnCert.glue144 r hm hb
  · rw [h] at hb
    exact RamseyColumnCert.glue160 r hm hb
  · rw [h] at hb
    exact RamseyColumnCert.glue192 r hm hb

private theorem heavy_proved (r : Rows) (hm : Maximal r) (hw : word (fun i => r i 0) ∈ heavy) : HasClique 8 59186376 r := by
  have hb := firstColumnBits (fun i => r i 0)
  simp only [heavy, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hb
    exact RamseyHeavyCert.glue218 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue234 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue236 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue244 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue248 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue238 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue246 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue250 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue252 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue254 r hm hb
  · rw [h] at hb
    exact RamseyHeavyCert.glue255 r hm hb

end OMA.R45

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2


def H1 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [164,168,200,208,224] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c


def H2 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [170,204,210,212,216,228,232,240] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c


open OMA.R45

private theorem lex_eq1 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H1.lex f L = lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H1.lex, lexValNat, ih]

private theorem lex_eq2 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    H2.lex f L = lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [H2.lex, lexValNat, ih]

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 w
  let r : Rows := fun i j => w.val.testBit (16*i.val+j.val)
  obtain ⟨s, hlift, hmax⟩ := exists_lexmax_orbit 8 59186376 r
  apply hlift
  rcases bracelets _ (maximal_column s hmax) with low | three | four | high
  · exact light_proved s hmax low

  · apply h1 s
    · intro p q hp hq
      change H1.lex _ _ ≤ H1.lex _ _
      simp only [lex_eq1]
      exact hmax p q hp hq
    · rw [lex_eq1]
      exact three

  · apply h2 s
    · intro p q hp hq
      change H2.lex _ _ ≤ H2.lex _ _
      simp only [lex_eq2]
      exact hmax p q hp hq
    · rw [lex_eq2]
      exact four

  · exact heavy_proved s hmax high

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2
