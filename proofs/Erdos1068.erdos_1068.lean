import FormalConjectures.ErdosProblems.«1068»

/-!
Disproof of Erdős Problem 1068. Ported from the certified conjectures.io result
d5e35e41-6e20-43fa-8e9a-acead5e2bd48 (solver credited in the PR body; Lean-verified
12 Nov 2026, certified 19 Nov 2026). Changes: the final theorem is restated against the catalogue
declaration, and two `dite_eq_left` rewrites became `dif_pos`.
-/

/-!
# Erdős problem 1068 — counterexample

The construction below has chromatic cardinal aleph one and has no infinitely
connected induced subgraph. The final theorem proves the counterexample dg
for the pinned Conjectures.io task.

This file is the submission body. The verifier supplies the trusted imports and
the enclosing `Bounty` namespace through its task header and footer.
-/

noncomputable section

open Set Cardinal Ordinal Function

namespace Erdos1068Counterexample

abbrev dl : Type := (Ordinal.omega 1).ToType
abbrev dd := Set ℕ
abbrev dk := List dd
abbrev db := ℕ → dd
abbrev dn := Σ a : dl, Set.Iio a → dk
abbrev df := dn × db

def cu : dl :=
  Ordinal.ToType.mk ⟨0, (Cardinal.isSuccLimit_omega 1).pos⟩

def ct (a : dl) : dl :=
  Ordinal.ToType.mk ⟨(a : Ordinal) + 1,
    (Cardinal.isSuccLimit_omega 1).add_one_lt a.toOrd.property⟩

lemma bz (a : dl) : a < ct a := by
  apply (Ordinal.ToType.mk.symm.lt_iff_lt).mp
  simp only [ct, OrderIso.symm_apply_apply]
  exact lt_add_one (a : Ordinal)

lemma ch (f : ℕ → dl) : ∃ a : dl, ∀ n, f n < a := by
  let o : Ordinal := ⨆ n, (f n : Ordinal)
  have ho : o < Ordinal.omega 1 :=
    Ordinal.iSup_lt_omega_one (fun n => (f n).toOrd.property)
  refine ⟨Ordinal.ToType.mk ⟨o + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt ho⟩, ?_⟩
  intro n
  apply (Ordinal.ToType.mk.symm.lt_iff_lt).mp
  rw [OrderIso.symm_apply_apply]
  change (f n : Ordinal) < o + 1
  exact (le_ciSup Ordinal.bddAbove_of_small n).trans_lt (lt_add_one o)

lemma ap (a : dl) : Countable (Set.Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  simpa [dl] using Cardinal.mk_Iio_lt a (by simp [dl])

lemma cz : Cardinal.mk dl = Cardinal.aleph 1 := by simp [dl]
lemma cv : Cardinal.mk dd = Cardinal.continuum := Cardinal.mk_set_nat
lemma cy : Cardinal.mk dk = Cardinal.continuum := by
  rw [Cardinal.mk_list_eq_mk, cv]
lemma cq : Cardinal.mk db = Cardinal.continuum := by
  simp [db, dd]

def de (t u : dn) : Prop :=
  t.1 ≤ u.1 ∧ ∀ (a : dl) (ht : a < t.1) (hu : a < u.1),
    t.2 ⟨a, ht⟩ = u.2 ⟨a, hu⟩

lemma ci (t : dn) : de t t := by
  exact ⟨le_rfl, fun _ _ _ => rfl⟩

lemma cd {t u v : dn} (htu : de t u) (huv : de u v) :
    de t v := by
  refine ⟨htu.1.trans huv.1, ?_⟩
  intro a ht hv
  exact (htu.2 a ht (ht.trans_le htu.1)).trans
    (huv.2 a (ht.trans_le htu.1) hv)

lemma bn {t u : dn} (htu : de t u) (hut : de u t) : t = u := by
  obtain ⟨a, f⟩ := t
  obtain ⟨b, g⟩ := u
  have hab : a = b := le_antisymm htu.1 hut.1
  subst b
  congr 1
  funext i
  exact htu.2 i.1 i.2 i.2

lemma au {t u : dn} (htu : de t u) (h : t.1 = u.1) :
    t = u := by
  apply bn htu
  refine ⟨h.ge, ?_⟩
  intro a hu ht
  exact (htu.2 a ht hu).symm

lemma bb {t u v : dn} (htv : de t v) (huv : de u v) :
    de t u ∨ de u t := by
  rcases le_total t.1 u.1 with h | h
  · left
    refine ⟨h, ?_⟩
    intro a ht hu
    exact (htv.2 a ht (ht.trans_le htv.1)).trans
      (huv.2 a hu (hu.trans_le huv.1)).symm
  · right
    refine ⟨h, ?_⟩
    intro a hu ht
    exact (huv.2 a hu (hu.trans_le huv.1)).trans
      (htv.2 a ht (ht.trans_le htv.1)).symm

def di (t : dn) (s : dk) (u : dn) : Prop :=
  de t u ∧ ∃ h : t.1 < u.1, u.2 ⟨t.1, h⟩ = s

lemma bw {t u : dn} {s : dk} (h : di t s u) : t.1 < u.1 :=
  h.2.choose

lemma bx {t u : dn} {s r : dk} (hs : di t s u) (hr : di t r u) :
    s = r := hs.2.choose_spec.symm.trans hr.2.choose_spec

lemma bt {t u v : dn} {s : dk} (h : di t s u) (huv : de u v) :
    di t s v := by
  refine ⟨cd h.1 huv, (bw h).trans_le huv.1, ?_⟩
  exact (huv.2 t.1 (bw h) ((bw h).trans_le huv.1)).symm.trans
    h.2.choose_spec

lemma bi {t u v : dn} {s : dk} (h : di t s v)
    (htu : de t u) (huv : de u v) (hlt : t.1 < u.1) : di t s u := by
  refine ⟨htu, hlt, ?_⟩
  exact (huv.2 t.1 hlt (bw h)).trans h.2.choose_spec

def cp (t : dn) (s : dk) : dn :=
  ⟨ct t.1, fun i => if h : i.1 < t.1 then t.2 ⟨i.1, h⟩ else s⟩

lemma bh (t : dn) (s : dk) : di t s (cp t s) := by
  refine ⟨⟨(bz t.1).le, ?_⟩, bz t.1, ?_⟩
  · intro a ht hu
    simp [cp, ht]
  · simp [cp]

def bv (b : db) (n : ℕ) : dk :=
  List.ofFn (fun i : Fin n => b i.1)

lemma ax (b : db) (n : ℕ) :
    (bv b n).length = n := by simp [bv]

lemma ao {b c : db} {n m : ℕ}
    (h : bv b n = bv c m) : n = m := by
  simpa [ax] using congrArg List.length h

lemma cr : Cardinal.mk dn ≤ Cardinal.continuum := by
  change Cardinal.mk (Σ a : dl, Set.Iio a → dk) ≤ Cardinal.continuum
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun a : dl => Cardinal.mk (Set.Iio a → dk)) ≤
        Cardinal.sum (fun _ : dl => Cardinal.continuum) := by
      apply Cardinal.sum_le_sum
      intro a
      rw [Cardinal.mk_arrow, cy]
      simpa only [Cardinal.lift_id] using (Cardinal.power_le_power_left Cardinal.continuum_ne_zero
        (Cardinal.mk_le_aleph0_iff.mpr (ap a))).trans_eq
          Cardinal.continuum_power_aleph0
    _ = Cardinal.mk dl * Cardinal.continuum := Cardinal.sum_const' _ _
    _ ≤ Cardinal.continuum * Cardinal.continuum := by
      apply mul_le_mul'
      · rw [cz]
        exact Cardinal.aleph_one_le_continuum
      · exact le_rfl
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

lemma cb : Cardinal.mk df ≤ Cardinal.mk dd := by
  rw [cv]
  calc
    Cardinal.mk df = Cardinal.mk dn * Cardinal.mk db := by
      simp [df]
    _ ≤ Cardinal.continuum * Cardinal.continuum :=
      mul_le_mul' cr cq.le
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

theorem bd : Cardinal.mk df = Cardinal.continuum := by
  apply le_antisymm
  · simpa only [cv] using cb
  · rw [← cq]
    exact Cardinal.mk_le_of_injective
      (f := fun b : db => ((⟨cu, fun _ => []⟩ : dn), b))
      (fun _ _ h => congrArg Prod.snd h)

def cs : df ↪ dd :=
  Classical.choice ((Cardinal.le_def df dd).mp cb)

def cj (t : dn) (s : dk) (a : dd) :
    {v : df // di t s v.1} := by
  classical
  letI : Nonempty {v : df // di t s v.1} :=
    ⟨⟨(cp t s, fun _ => ∅), bh t s⟩⟩
  exact Function.invFun (fun v : {v : df // di t s v.1} => cs v.1) a

def dg (t : dn) (s : dk) (a : dd) : df := (cj t s a).1

lemma ce (t : dn) (s : dk) (a : dd) : di t s (dg t s a).1 :=
  (cj t s a).2

lemma ck (t : dn) (s : dk) (v : df) (hv : di t s v.1) :
    ∃ a, dg t s a = v := by
  classical
  let _ : Nonempty {v : df // di t s v.1} :=
    ⟨⟨(cp t s, fun _ => ∅), bh t s⟩⟩
  refine ⟨cs v, ?_⟩
  change (Function.invFun (fun w : {v : df // di t s v.1} => cs w.1)
    (cs v)).1 = v
  have hi : Function.Injective (fun w : {v : df // di t s v.1} => cs w.1) :=
    cs.injective.comp Subtype.val_injective
  exact congrArg Subtype.val (Function.leftInverse_invFun hi ⟨v, hv⟩)

def da (u v : df) : Prop :=
  ∃ n : ℕ, v = dg u.1 (bv u.2 n) (u.2 n)

lemma bu {u v : df} (h : da u v) :
    ∃ n, di u.1 (bv u.2 n) v.1 := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, ce _ _ _⟩

lemma bp {u v : df} (h : da u v) : u.1.1 < v.1.1 := by
  obtain ⟨n, hn⟩ := bu h
  exact bw hn

def dm : SimpleGraph df where
  Adj u v := da u v ∨ da v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro u h
    exact lt_irrefl u.1.1 (bp (h.elim id id))⟩

lemma az {u v : df} (h : dm.Adj u v) :
    de u.1 v.1 ∨ de v.1 u.1 := by
  rcases h with h | h
  · exact Or.inl (bu h).choose_spec.1
  · exact Or.inr (bu h).choose_spec.1

lemma af {u v : df} (h : dm.Adj u v) : u.1.1 ≠ v.1.1 := by
  rcases h with h | h
  · exact (bp h).ne
  · exact (bp h).ne'

lemma ag {u v : df} (h : dm.Adj u v)
    (huv : u.1.1 < v.1.1) : da u v := by
  rcases h with h | h
  · exact h
  · exact False.elim (lt_asymm huv (bp h))

def cn (t : ℕ → dn) (a : dl) : dk := by
  classical
  exact if h : ∃ n, a < (t n).1 then (t h.choose).2 ⟨a, h.choose_spec⟩ else []

lemma bs (t : ℕ → dn) (ht : ∀ n m, n ≤ m → de (t n) (t m))
    (n : ℕ) (a : dl) (ha : a < (t n).1) :
    cn t a = (t n).2 ⟨a, ha⟩ := by
  classical
  have hex : ∃ m, a < (t m).1 := ⟨n, ha⟩
  dsimp [cn]
  rw [dif_pos hex]
  rcases le_total hex.choose n with h | h
  · exact (ht hex.choose n h).2 a hex.choose_spec ha
  · exact ((ht n hex.choose h).2 a ha hex.choose_spec).symm

def co (t : ℕ → dn) : dn :=
  ⟨(ch (fun n => (t n).1)).choose, fun a => cn t a.1⟩

lemma be (t : ℕ → dn)
    (ht : ∀ n m, n ≤ m → de (t n) (t m)) (n : ℕ) :
    de (t n) (co t) := by
  refine ⟨((ch (fun n => (t n).1)).choose_spec n).le, ?_⟩
  intro a ha hb
  exact (bs t ht n a ha).symm

def dj (c : df → ℕ) (k : ℕ) (t : dn) : Prop :=
  ∀ v : df, de t v.1 → c v ≠ k

def cw (c : df → ℕ) (k : ℕ) (t : dn) : dn := by
  classical
  exact if h : ∃ u, de t u ∧ dj c k u then h.choose else t

lemma bf (c : df → ℕ) (k : ℕ) (t : dn) :
    de t (cw c k t) := by
  classical
  unfold cw
  split
  · exact Exists.choose_spec ‹∃ u, de t u ∧ dj c k u› |>.1
  · exact ci t

lemma bo (c : df → ℕ) (k : ℕ) (t : dn)
    (h : ∃ u, de t u ∧ dj c k u) : dj c k (cw c k t) := by
  classical
  unfold cw
  rw [dif_pos h]
  exact h.choose_spec.2

def cc (c : df → ℕ) : ℕ → dn
  | 0 => ⟨cu, fun _ => []⟩
  | n + 1 => cw c n (cc c n)

lemma aq (c : df → ℕ) (n m : ℕ) (h : n ≤ m) :
    de (cc c n) (cc c m) := by
  induction m, h using Nat.le_induction with
  | base => exact ci _
  | succ m hm ih => exact cd ih (bf c m _)

def br (c : df → ℕ) (t : dn) : Prop :=
  ∀ u : dn, de t u → ∀ k : ℕ,
    (∃ v : df, de t v.1 ∧ c v = k) →
      ∃ v : df, de u v.1 ∧ c v = k

lemma aw (c : df → ℕ) : ∃ t : dn, br c t := by
  classical
  let t := co (cc c)
  have ht (n : ℕ) : de (cc c n) t :=
    be _ (aq c) n
  refine ⟨t, ?_⟩
  intro u htu k hk
  have hnot : ¬ ∃ w, de (cc c k) w ∧ dj c k w := by
    intro hex
    obtain ⟨v, htv, hcv⟩ := hk
    have hd : dj c k (cc c (k + 1)) := bo c k _ hex
    exact hd v (cd (ht (k + 1)) htv) hcv
  by_contra hmissing
  apply hnot
  refine ⟨u, cd (ht k) htu, ?_⟩
  intro v huv hcv
  exact hmissing ⟨v, huv, hcv⟩

lemma al (c : df → ℕ) (t : dn) (ht : br c t)
    (s : dk) (k : ℕ) (hk : ∃ v : df, de t v.1 ∧ c v = k) :
    ∃ a : dd, c (dg t s a) = k := by
  obtain ⟨v, hv, hcv⟩ := ht (cp t s) (bh t s).1 k hk
  obtain ⟨a, ha⟩ := ck t s v (bt (bh t s) hv)
  exact ⟨a, ha ▸ hcv⟩

def bm (c : df → ℕ) (t : dn) (n : ℕ) : ℕ := by
  classical
  exact if ∃ v : df, de t v.1 ∧ c v = n then n else c (t, fun _ => ∅)

lemma ar (c : df → ℕ) (t : dn) (n : ℕ) :
    ∃ v : df, de t v.1 ∧ c v = bm c t n := by
  classical
  unfold bm
  split
  · exact ‹∃ v : df, de t v.1 ∧ c v = n›
  · exact ⟨(t, fun _ => ∅), ci t, rfl⟩

def bj (select : dk → dd) : ℕ → dd :=
  WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop))
    (fun n previous => select (List.ofFn fun i : Fin n => previous i.1 i.2))

lemma bc (select : dk → dd) (n : ℕ) :
    bj select n = select (bv (bj select) n) := by
  rw [bj, WellFounded.fix_eq]
  rfl

lemma ad (c : df → ℕ) :
    ∃ u v : df, dm.Adj u v ∧ c u = c v := by
  classical
  obtain ⟨t, ht⟩ := aw c
  have possible (s : dk) :
      ∃ a : dd, c (dg t s a) = bm c t s.length :=
    al c t ht s _ (ar c t _)
  let select : dk → dd := fun s => (possible s).choose
  let b : db := bj select
  let u : df := (t, b)
  let k : ℕ := c u
  let v : df := dg t (bv b k) (b k)
  have hk : ∃ w : df, de t w.1 ∧ c w = k := ⟨u, ci t, rfl⟩
  have hb : b k = select (bv b k) := bc select k
  have hv : c v = k := by
    change c (dg t (bv b k) (b k)) = k
    rw [hb]
    have h : c (dg t (bv b k) (select (bv b k))) =
        bm c t (bv b k).length :=
      (possible (bv b k)).choose_spec
    have hschedule : bm c t (bv b k).length = k := by
      rw [ax]
      simp [bm, hk]
    exact h.trans hschedule
  exact ⟨u, v, Or.inl ⟨k, rfl⟩, hv.symm⟩

def dh (b c : db) (k : ℕ) : Prop := ∀ i, i < k → b i = c i

lemma cm (b : db) (k : ℕ) : dh b b k := fun _ _ => rfl

lemma cl {b c : db} {k n : ℕ} (h : dh b c k) (hn : n ≤ k) :
    dh b c n := fun i hi => h i (hi.trans_le hn)

lemma cf {b c d : db} {k : ℕ} (hbc : dh b c k) (hcd : dh c d k) :
    dh b d k := fun i hi => (hbc i hi).trans (hcd i hi)

lemma aj {b c : db} {k : ℕ} (h : dh b c k) :
    bv b k = bv c k := by
  apply congrArg List.ofFn
  funext i
  exact h i.1 i.2

lemma ah {b c : db} {k : ℕ}
    (h : bv b k = bv c k) : dh b c k := by
  intro i hi
  exact congrFun (List.ofFn_injective h) ⟨i, hi⟩

def dc (t : dn) (b : db) (k : ℕ) (v : df) : Prop :=
  (v.1 = t ∧ dh v.2 b k) ∨
    ∃ c : db, ∃ n : ℕ, k ≤ n ∧ dh c b k ∧ di t (bv c n) v.1

def cx (t : dn) (b : db) (k : ℕ) : Set df :=
  Set.range (fun i : Fin k => dg t (bv b i.1) (b i.1))

lemma bk (t : dn) (b : db) (k : ℕ) : (cx t b k).Finite :=
  Set.finite_range _

lemma ba (t : dn) (b : db) (k : ℕ) (v : df)
    (hv : v.1 = t) : v ∉ cx t b k := by
  rintro ⟨i, hi⟩
  change dg t (bv b i.1) (b i.1) = v at hi
  have h := bw (ce t (bv b i.1) (b i.1))
  rw [hi, hv] at h
  exact lt_irrefl _ h

lemma cg (t : dn) (b : db) (k : ℕ) : dc t b k (t, b) :=
  Or.inl ⟨rfl, cm b k⟩

lemma bq {t : dn} {b c : db} {k : ℕ} (h : ¬ dh c b k) :
    ¬ dc t b k (t, c) := by
  rintro (⟨_, hc⟩ | ⟨d, n, _, _, hd⟩)
  · exact h hc
  · exact lt_irrefl _ (bw hd)

lemma bl {t : dn} {b : db} {k : ℕ} {u v : df}
    (hu : dc t b k u) (hv : de t v.1) (hadj : dm.Adj u v) :
    dc t b k v ∨ v ∈ cx t b k := by
  classical
  rcases hadj with hforward | hbackward
  · obtain ⟨n, rfl⟩ := hforward
    rcases hu with ⟨hnode, hagree⟩ | ⟨c, m, hkm, hagree, hc⟩
    · by_cases hn : n < k
      · right
        have hp := aj (cl hagree hn.le)
        have ha := hagree n hn
        change dg u.1 (bv u.2 n) (u.2 n) ∈ cx t b k
        rw [hnode, hp, ha]
        exact ⟨⟨n, hn⟩, rfl⟩
      · left
        right
        refine ⟨u.2, n, Nat.le_of_not_gt hn, hagree, ?_⟩
        simpa [hnode] using ce u.1 (bv u.2 n) (u.2 n)
    · left
      right
      exact ⟨c, m, hkm, hagree,
        bt hc (ce u.1 (bv u.2 n) (u.2 n)).1⟩
  · obtain ⟨n, hn⟩ := hbackward
    have hvu : di v.1 (bv v.2 n) u.1 := by
      rw [hn]
      exact ce _ _ _
    rcases hu with ⟨hnode, _⟩ | ⟨c, m, hkm, hagree, hc⟩
    · have hlt := bw hvu
      rw [hnode] at hlt
      exact False.elim ((not_lt_of_ge hv.1) hlt)
    · by_cases hnode : v.1 = t
      · have hlabels : bv v.2 n = bv c m := by
          apply bx (t := t) (u := u.1)
          · simpa [hnode] using hvu
          · exact hc
        have hnm := ao hlabels
        subst m
        left
        left
        exact ⟨hnode, cf
          (cl (ah hlabels) hkm) hagree⟩
      · have hlt : t.1 < v.1.1 := by
          apply lt_of_le_of_ne hv.1
          intro hlevels
          exact hnode (au hv hlevels).symm
        left
        right
        exact ⟨c, m, hkm, hagree, bi hc hv hvu.1 hlt⟩

lemma bg {α : Type*} {G : SimpleGraph α} {S P : α → Prop}
    (hstep : ∀ a b, S a → S b → G.Adj a b → P a → P b)
    {a b : α} (p : G.Walk a b) (hs : ∀ x ∈ p.support, S x) (ha : P a) : P b := by
  induction p with
  | nil => exact ha
  | @cons a c b hac p ih =>
    apply ih
    · intro x hx
      exact hs x (by simp [SimpleGraph.Walk.support_cons, hx])
    · exact hstep a c (hs a (by simp [SimpleGraph.Walk.support_cons]))
        (hs c (by simp [SimpleGraph.Walk.support_cons])) hac ha

lemma ay {α : Type*} {G : SimpleGraph α} {v : α} :
    ∀ {w : α} (q : G.Walk w v) {x : α},
      x ∈ q.support → x ≠ v → x ∈ q.support.dropLast := by
  intro w q
  induction q with
  | nil =>
    intro x hx hxv
    rw [SimpleGraph.Walk.support_nil] at hx
    exact absurd (List.mem_singleton.mp hx) hxv
  | cons _ r ih =>
    intro x hx hxv
    rw [SimpleGraph.Walk.support_cons] at hx ⊢
    rw [List.dropLast_cons_of_ne_nil r.support_ne_nil]
    rcases List.mem_cons.mp hx with h1 | h1
    · exact List.mem_cons.mpr (Or.inl h1)
    · exact List.mem_cons.mpr (Or.inr (ih h1 hxv))

lemma ca {α : Type*} {G : SimpleGraph α} {u v x : α}
    (p : G.Walk u v) (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ p.support.tail.dropLast := by
  rw [← SimpleGraph.Walk.cons_tail_support p] at hx
  rcases List.mem_cons.mp hx with h1 | h1
  · exact absurd h1 hxu
  · cases p with
    | nil => simp at h1
    | cons _ q =>
      rw [SimpleGraph.Walk.support_cons] at h1
      rw [SimpleGraph.Walk.support_cons]
      simpa using ay q (by simpa using h1) hxv

lemma ak {α : Type*} {G : SimpleGraph α}
    (hG : G.InfinitelyConnected) {u v : α} (huv : u ≠ v)
    (S : Set α) (hS : S.Finite) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S := by
  classical
  obtain ⟨P, hP, _, hdisjoint⟩ := @hG.2 u v huv
  let badAt (x : α) : Set (G.Walk u v) :=
    {p | p ∈ P ∧ x ∈ p.support.tail.dropLast}
  have hbadAt (x : α) : (badAt x).Finite := by
    apply Set.Subsingleton.finite
    intro p hp q hq
    by_contra hpq
    exact List.disjoint_left.mp (hdisjoint hp.1 hq.1 hpq) hp.2 hq.2
  have hbad : (⋃ x ∈ S, badAt x).Finite := hS.biUnion (fun x _ => hbadAt x)
  obtain ⟨p, hp, hgood⟩ := hP.exists_notMem_finite hbad
  refine ⟨p, ?_⟩
  intro x hx hxs
  apply hgood
  apply Set.mem_iUnion.mpr
  refine ⟨x, Set.mem_iUnion.mpr ⟨hxs, ?_⟩⟩
  exact ⟨hp, ca p hx (fun h => hu (h ▸ hxs)) (fun h => hv (h ▸ hxs))⟩

lemma ab {α : Type*} {G : SimpleGraph α}
    (hG : G.InfinitelyConnected) : G.Connected := by
  classical
  let _ : Nontrivial α := hG.1
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, inferInstance⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl u
  · obtain ⟨P, hP, _, _⟩ := @hG.2 u v huv
    obtain ⟨p, _⟩ := hP.nonempty
    exact ⟨p⟩

lemma ae {α : Type*} {G : SimpleGraph α}
    (hG : G.InfinitelyConnected) : Infinite α := by
  classical
  rcases finite_or_infinite α with hfinite | hinfinite
  · let _ : Finite α := hfinite
    let _ : Fintype α := Fintype.ofFinite α
    let _ : Nontrivial α := hG.1
    obtain ⟨u, v, huv⟩ := exists_pair_ne α
    obtain ⟨P, hP, hp, _⟩ := @hG.2 u v huv
    have hfinitePaths : {p : G.Walk u v | p.IsPath}.Finite :=
      Set.finite_def.mpr ⟨SimpleGraph.Path.instFintype G⟩
    exact False.elim (hP (hfinitePaths.subset hp))
  · exact hinfinite

lemma ac {α : Type*} {G : SimpleGraph α}
    (hG : G.InfinitelyConnected) (u : α) : (G.neighborSet u).Infinite := by
  classical
  let _ : Infinite α := ae hG
  intro hfinite
  obtain ⟨v, hv⟩ := (hfinite.insert u).exists_notMem
  have hvprops : v ≠ u ∧ v ∉ G.neighborSet u := by
    simpa only [Set.mem_insert_iff, not_or] using hv
  have hvu : v ≠ u := hvprops.1
  obtain ⟨p, hp⟩ := ak hG hvu.symm (G.neighborSet u)
    hfinite (by simp) hvprops.2
  cases p with
  | nil => exact hvu rfl
  | @cons a b c hab p => exact hp b (by simp [SimpleGraph.Walk.support_cons]) hab

lemma an {t : dn} {u v : df}
    (htu : de t u.1) (hmin : t.1 ≤ v.1.1) (hadj : dm.Adj u v) : de t v.1 := by
  rcases az hadj with huv | hvu
  · exact cd htu huv
  · rcases bb htu hvu with htv | hvt
    · exact htv
    · have heq : v.1 = t := au hvt (le_antisymm hvt.1 hmin)
      simpa [heq] using ci t

lemma am {t : dn} {s : dk} {u v : df}
    (hu : di t s u.1) (hv : de t v.1) (hne : v.1 ≠ t)
    (hadj : dm.Adj u v) : di t s v.1 := by
  rcases hadj with hforward | hbackward
  · exact bt hu (bu hforward).choose_spec.1
  · apply bi hu hv (bu hbackward).choose_spec.1
    by_contra h
    have heq : t = v.1 := au hv (le_antisymm hv.1 (not_lt.mp h))
    exact hne heq.symm

lemma ai {r u v : df} {s : dk}
    (hru : da r u) (hrv : da r v)
    (hu : di r.1 s u.1) (hv : di r.1 s v.1) : u = v := by
  obtain ⟨n, hn⟩ := hru
  obtain ⟨m, hm⟩ := hrv
  have hlabeln : bv r.2 n = s := by
    apply bx _ hu
    rw [hn]
    exact ce _ _ _
  have hlabelm : bv r.2 m = s := by
    apply bx _ hv
    rw [hm]
    exact ce _ _ _
  have hnm : n = m := ao (hlabeln.trans hlabelm.symm)
  subst m
  exact hn.trans hm.symm

theorem aa (W : Set df) :
    ¬ (dm.induce W).InfinitelyConnected := by
  classical
  intro hG
  let _ : Nontrivial W := hG.1
  obtain ⟨a, ha, hminimal⟩ := (wellFounded_lt : WellFounded ((· < ·) : dl → dl → Prop)).has_min
    (Set.range (fun v : W => v.1.1.1)) (Set.range_nonempty _)
  obtain ⟨r, rfl⟩ := ha
  let t : dn := r.1.1
  have hmin (v : W) : t.1 ≤ v.1.1.1 := le_of_not_gt (hminimal _ ⟨v, rfl⟩)
  have hcone (v : W) : de t v.1.1 := by
    obtain ⟨p⟩ := (ab hG) r v
    exact bg
      (S := fun _ : W => True) (P := fun w : W => de t w.1.1)
      (fun _ y _ _ hadj hx => an hx (hmin y) hadj)
      p (fun _ _ => trivial) (ci t)
  have hbag (w : W) (hw : w.1.1 = t) : w = r := by
    by_contra hne
    have hhist : w.1.2 ≠ r.1.2 := by
      intro h
      apply hne
      apply Subtype.ext
      exact Prod.ext hw h
    obtain ⟨n, hn⟩ : ∃ n, w.1.2 n ≠ r.1.2 n := by
      by_contra h
      push Not at h
      exact hhist (funext h)
    have hnotAgree : ¬ dh w.1.2 r.1.2 (n + 1) :=
      fun hagree => hn (hagree n (Nat.lt_succ_self n))
    let F : Set df := cx t r.1.2 (n + 1)
    let S : Set W := {x | x.1 ∈ F}
    have hS : S.Finite := (bk t r.1.2 (n + 1)).preimage
      Subtype.val_injective.injOn
    have hrS : r ∉ S := ba t r.1.2 (n + 1) r.1 rfl
    have hwS : w ∉ S := ba t r.1.2 (n + 1) w.1 hw
    obtain ⟨p, hp⟩ := ak hG (Ne.symm hne) S hS hrS hwS
    have hinside : dc t r.1.2 (n + 1) w.1 := by
      apply bg
        (S := fun x : W => x.1 ∉ F)
        (P := fun x : W => dc t r.1.2 (n + 1) x.1)
        (fun x y _ hy hadj hx => (bl hx (hcone y) hadj).resolve_right hy)
        p hp (cg t r.1.2 (n + 1))
    rcases hinside with ⟨_, hagree⟩ | ⟨c, m, _, _, hc⟩
    · exact hnotAgree hagree
    · have hlt := bw hc
      rw [hw] at hlt
      exact lt_irrefl t.1 hlt
  obtain ⟨u, hu, v, hv, huv⟩ := (ac hG r).nontrivial
  have hforward (w : W) (hw : (dm.induce W).Adj r w) : da r.1 w.1 := by
    change da r.1 w.1 ∨ da w.1 r.1 at hw
    rcases hw with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge (hmin w)) (bp h))
  obtain ⟨n, hchild⟩ := bu (hforward u hu)
  have hru : r ≠ u := (dm.induce W).ne_of_adj hu
  have hrv : r ≠ v := (dm.induce W).ne_of_adj hv
  obtain ⟨p, hp⟩ := ak hG huv {r} (Set.finite_singleton r)
    (fun h => hru (Set.mem_singleton_iff.mp h).symm)
    (fun h => hrv (Set.mem_singleton_iff.mp h).symm)
  have hchildv : di t (bv r.1.2 n) v.1.1 := by
    apply bg
      (S := fun x : W => x ≠ r)
      (P := fun x : W => di t (bv r.1.2 n) x.1.1)
      (fun x y _ hy hadj hx => am hx (hcone y)
        (fun hyt => hy (hbag y hyt)) hadj)
      p (fun x hx hxr => hp x hx (by simp [hxr])) hchild
  exact huv (Subtype.ext (ai (hforward u hu) (hforward v hv)
    hchild hchildv))

theorem av : dm.chromaticCardinal = Cardinal.aleph 1 := by
  classical
  have hupper : dm.chromaticCardinal ≤ Cardinal.aleph 1 := by
    rw [← cz]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨dl, rfl, ?_⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v : df => v.1.1)
      (fun h => af h)⟩
  have hlower : ¬ dm.chromaticCardinal ≤ Cardinal.aleph0 := by
    intro h
    have hnonempty : {κ : Cardinal | ∃ (C : Type) (_ : Cardinal.mk C = κ),
        Nonempty (dm.Coloring C)}.Nonempty :=
      ⟨Cardinal.mk df, df, rfl, ⟨dm.selfColoring⟩⟩
    obtain ⟨C, hC, hcolor⟩ := csInf_mem hnonempty
    have hsmall : Cardinal.mk C ≤ Cardinal.aleph0 := hC.trans_le h
    let _ : Countable C := Cardinal.mk_le_aleph0_iff.mp hsmall
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
    obtain ⟨color⟩ := hcolor
    let coloring : dm.Coloring ℕ := dm.recolorOfEmbedding ⟨f, hf⟩ color
    obtain ⟨u, v, huv, heq⟩ := ad coloring
    exact coloring.valid huv heq
  exact le_antisymm hupper (Cardinal.aleph_one_le_iff.mpr (lt_of_not_ge hlower))

end Erdos1068Counterexample

theorem OMA.disproof : ¬ (type_of% @Erdos1068.erdos_1068) := by
  intro h
  obtain ⟨s, _, hs⟩ := h Erdos1068Counterexample.df
    Erdos1068Counterexample.dm Erdos1068Counterexample.av
  exact Erdos1068Counterexample.aa s hs

end

