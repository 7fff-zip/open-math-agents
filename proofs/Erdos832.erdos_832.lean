import FormalConjectures.ErdosProblems.«832»
import Mathlib.Algebra.Ring.BooleanRing

/-!
# The counterexample to Erdős Problem 832

Copyright (c) 2026. All rights reserved.
Released under Apache 2.0. Authors of the source formalization: Aristotle,
OpenAI Codex and GPT-5.6 Sol. Adapted from plby/lean-proofs, file
src/latest/ErdosProblems/Erdos832.lean, revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos832.lean

Noga Alon disproved the proposed hypergraph bound. This formalization uses
a Giraud-type construction on two copies of a binary vector space. The
coordinate construction and edge counts below are adapted from the cited
source. We relabel the vertices and use the minimum number of colors of
the construction itself to obtain the formulation in formal-conjectures.
-/

namespace Erdos832.BinaryConstruction

open Finset
open scoped BigOperators

abbrev cc (d : ℕ) := Fin d → Bool

def cd {d : ℕ} (x y : cc d) : Bool := ∑ i, x i * y i

def bx {d : ℕ} (i : Fin d) (y : cc d) : cc d :=
  fun j => if j = i then !y j else y j

lemma bg {d : ℕ} (i : Fin d) (y : cc d) :
    bx i (bx i y) = y := by
  funext j
  by_cases h : j = i <;> simp [bx, h]

lemma bq {d : ℕ} (x y : cc d) (i : Fin d) :
    cd x (bx i y) = cd x y + x i := by
  have hb (b : Bool) : (!b : Bool) = b + true := by cases b <;> decide
  calc
    cd x (bx i y) = ∑ j, (x j * y j + if j = i then x i else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [bx, if_pos, hb]
        rw [mul_add]
        change x i * y i + x i * 1 = x i * y i + x i
        ring
      · simp [bx, hji]
    _ = (∑ j, x j * y j) + ∑ j, (if j = i then x i else false) :=
      Finset.sum_add_distrib
    _ = cd x y + x i := by
      have hz : (false : Bool) = 0 := by decide
      simp only [hz]
      have hs : (∑ j : Fin d, if j = i then x i else 0) = x i := by
        simp
      rw [hs]
      change cd x y + x i = cd x y + x i
      rfl

def cb (d : ℕ) : Finset (Finset (cc d)) :=
  (Finset.univ : Finset (cc d)).powersetCard 2

def bs {d : ℕ} (p : Finset (cc d)) (y : cc d) : Bool :=
  ∑ x ∈ p, cd x y

lemma ba {d : ℕ} {p : Finset (cc d)} (hp : p ∈ cb d) :
    ∃ i : Fin d, ∀ y, bs p (bx i y) = !bs p y := by
  have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  obtain ⟨x, x', hxx', rfl⟩ := Finset.card_eq_two.mp hpcard
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
    simpa [Function.ne_iff] using hxx'
  refine ⟨i, fun y ↦ ?_⟩
  simp only [bs, Finset.sum_pair hxx', bq]
  have diff_add_true (a b : Bool) (h : a ≠ b) : a + b = true := by
    cases a <;> cases b
    · exact (h rfl).elim
    · decide
    · decide
    · exact (h rfl).elim
  have hbits : x i + x' i = true := diff_add_true _ _ hi
  have hnot (b : Bool) : (!b : Bool) = b + true := by cases b <;> decide
  rw [hnot, ← hbits]
  ring

def bz {d : ℕ} (p : Finset (cc d)) (b : Bool) : Finset (cc d) :=
  Finset.univ.filter fun y ↦ bs p y = b

lemma az {d : ℕ} {p : Finset (cc d)} (_hp : p ∈ cb d)
    {i : Fin d} (hi : ∀ y, bs p (bx i y) = !bs p y)
    {b : Bool} {y : cc d} : y ∈ bz p b → bx i y ∈ bz p (!b) := by
  intro hy
  simp only [bz, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rw [hi, hy]

lemma bf {d : ℕ} {p : Finset (cc d)} (hp : p ∈ cb d) :
    (bz p false).card = (bz p true).card := by
  obtain ⟨i, hi⟩ := ba hp
  apply Finset.card_bij (fun y _ ↦ bx i y)
  · intro y hy
    simpa using az hp hi hy
  · intro a ha b hb hab
    have := congrArg (bx i) hab
    simpa only [bg] using this
  · intro y hy
    refine ⟨bx i y, ?_, ?_⟩
    · have hmem : bx i y ∈ bz p (!true) := az hp hi hy
      simpa using hmem
    · exact bg i y

lemma am (a b : Bool) : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide

def bm {d : ℕ} (p : Finset (cc d)) : Finset (Finset (cc d)) :=
  (cb d).filter fun cp ↦ (∑ y ∈ cp, bs p y) = false

lemma bc {d : ℕ} {p : Finset (cc d)} :
    bm p =
      (bz p false).powersetCard 2 ∪ (bz p true).powersetCard 2 := by
  ext cp
  simp only [bm, Finset.mem_filter, cb, Finset.mem_powersetCard,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hsum⟩
    obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.sum_pair hyz] at hsum
    have heq : bs p y = bs p z :=
      (am _ _).mp hsum
    cases hb : bs p y
    · left
      refine ⟨?_, Finset.card_pair hyz⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp [bz, hb]
      · simp [bz, ← heq, hb]
    · right
      refine ⟨?_, Finset.card_pair hyz⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp [bz, hb]
      · simp [bz, ← heq, hb]
  · rintro (hfalse | htrue)
    · obtain ⟨hsub, hcard⟩ := hfalse
      refine ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, ?_⟩
      obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hcard
      have hy : bs p y = false := (Finset.mem_filter.mp (hsub (by simp))).2
      have hz : bs p z = false := (Finset.mem_filter.mp (hsub (by simp))).2
      rw [Finset.sum_pair hyz, hy, hz]
      decide
    · obtain ⟨hsub, hcard⟩ := htrue
      refine ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, ?_⟩
      obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hcard
      have hy : bs p y = true := (Finset.mem_filter.mp (hsub (by simp))).2
      have hz : bs p z = true := (Finset.mem_filter.mp (hsub (by simp))).2
      rw [Finset.sum_pair hyz, hy, hz]
      decide

lemma au (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 2
  norm_num [Nat.descFactorial, Nat.factorial] at h
  calc
    2 * a.choose 2 = (a - 1) * a := h.symm
    _ = a * (a - 1) := Nat.mul_comm _ _

lemma aj {d : ℕ} {p : Finset (cc d)} (hp : p ∈ cb d) :
    4 * (bm p).card ≤ (Fintype.card (cc d)) ^ 2 := by
  rw [bc]
  calc
    4 * ((bz p false).powersetCard 2 ∪
        (bz p true).powersetCard 2).card
        ≤ 4 * ((bz p false).powersetCard 2).card +
          4 * ((bz p true).powersetCard 2).card := by
            have h := Finset.card_union_le ((bz p false).powersetCard 2)
              ((bz p true).powersetCard 2)
            omega
    _ = 8 * (bz p false).card.choose 2 := by
      simp only [Finset.card_powersetCard, bf hp]
      omega
    _ ≤ (Fintype.card (cc d)) ^ 2 := by
      have hpartition := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (cc d)))
        (fun y : cc d ↦ bs p y = false)
      have htrue : (Finset.univ.filter fun y : cc d ↦ ¬bs p y = false) =
          bz p true := by
        ext y
        simp [bz]
      have hsum : (bz p false).card + (bz p true).card =
          Fintype.card (cc d) := by
        simpa [bz, htrue] using hpartition
      have hbal := bf hp
      rw [← hsum, ← hbal]
      let t := (bz p false).card
      have hchoose := au t
      have hle := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      change 8 * t.choose 2 ≤ (t + t) ^ 2
      nlinarith only [hchoose, hle]

def bd (d : ℕ) : Finset (Sigma fun _ : Finset (cc d) ↦ Finset (cc d)) :=
  (cb d).sigma fun p ↦ bm p

lemma bp (d : ℕ) :
    (cb d).card = (Fintype.card (cc d)).choose 2 := by
  simp [cb]

lemma ab (a : ℕ) :
    24 * a.choose 4 = a * (a - 1) * (a - 2) * (a - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 4
  norm_num [Nat.descFactorial, Nat.factorial] at h
  calc
    24 * a.choose 4 = (a - 3) * ((a - 2) * ((a - 1) * a)) := h.symm
    _ = a * (a - 1) * (a - 2) * (a - 3) := by ac_rfl

lemma av (a : ℕ) : 24 * a.choose 4 ≤ a ^ 4 := by
  rw [ab]
  have h1 : a - 1 ≤ a := Nat.sub_le _ _
  have h2 : a - 2 ≤ a := Nat.sub_le _ _
  have h3 : a - 3 ≤ a := Nat.sub_le _ _
  calc
    a * (a - 1) * (a - 2) * (a - 3) ≤ a * a * a * a := by
      gcongr
    _ = a ^ 4 := by ring

lemma ac (d : ℕ) :
    8 * (bd d).card ≤ (Fintype.card (cc d)) ^ 4 := by
  let q := Fintype.card (cc d)
  have hsum : 4 * (bd d).card ≤ (cb d).card * q ^ 2 := by
    rw [bd, Finset.card_sigma]
    calc
      4 * ∑ p ∈ cb d, (bm p).card =
          ∑ p ∈ cb d, 4 * (bm p).card := by
            simp [Finset.mul_sum]
      _ ≤ ∑ _p ∈ cb d, q ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact aj hp
      _ = (cb d).card * q ^ 2 := by simp
  have hpairs : 2 * (cb d).card ≤ q ^ 2 := by
    rw [bp, au]
    exact calc
      q * (q - 1) ≤ q * q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = q ^ 2 := by ring
  calc
    8 * (bd d).card = 2 * (4 * (bd d).card) := by ring
    _ ≤ 2 * ((cb d).card * q ^ 2) := Nat.mul_le_mul_left _ hsum
    _ = (2 * (cb d).card) * q ^ 2 := by ring
    _ ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ hpairs
    _ = q ^ 4 := by ring

abbrev bw (d : ℕ) := Bool × cc d

def ca (d : ℕ) : Finset (Finset (cc d)) :=
  (Finset.univ : Finset (cc d)).powersetCard 4

def bv {d : ℕ} (b : Bool) (s : Finset (cc d)) : Finset (bw d) :=
  s.image fun x ↦ (b, x)

lemma bk {d : ℕ} (b : Bool) (s : Finset (cc d)) :
    (bv b s).card = s.card := by
  exact Finset.card_image_of_injective s fun _ _ h ↦ congrArg Prod.snd h

lemma bb {d : ℕ} (s t : Finset (cc d)) :
    Disjoint (bv false s) (bv true t) := by
  rw [Finset.disjoint_left]
  intro v hvf hvt
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvf
  obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hvt
  exact Bool.false_ne_true (congrArg Prod.fst hEq.symm)

def bu {d : ℕ}
    (z : Sigma fun _ : Finset (cc d) ↦ Finset (cc d)) : Finset (bw d) :=
  bv false z.1 ∪ bv true z.2

lemma bi {d : ℕ}
    {z : Sigma fun _ : Finset (cc d) ↦ Finset (cc d)}
    (hz : z ∈ bd d) : (bu z).card = 4 := by
  have hz' := Finset.mem_sigma.mp hz
  have hp : z.1.card = 2 := (Finset.mem_powersetCard.mp hz'.1).2
  have hcpairs : z.2 ∈ cb d := (Finset.mem_filter.mp hz'.2).1
  have hq : z.2.card = 2 := (Finset.mem_powersetCard.mp hcpairs).2
  rw [bu, Finset.card_union_of_disjoint (bb _ _),
    bk, bk, hp, hq]

def aw (d : ℕ) : Finset (Finset (bw d)) :=
  ((ca d).image (bv false) ∪ (ca d).image (bv true)) ∪
    (bd d).image bu

lemma ap (d : ℕ) :
    ∀ e ∈ aw d, e.card = 4 := by
  intro e he
  simp only [aw, Finset.mem_union, Finset.mem_image] at he
  rcases he with ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨z, hz, rfl⟩)
  · rw [bk]
    exact (Finset.mem_powersetCard.mp hs).2
  · rw [bk]
    exact (Finset.mem_powersetCard.mp hs).2
  · exact bi hz

lemma bo (d : ℕ) :
    (ca d).card = (Fintype.card (cc d)).choose 4 := by
  simp [ca]

lemma ao (d : ℕ) :
    (aw d).card ≤ 2 * (ca d).card + (bd d).card := by
  unfold aw
  calc
    (((ca d).image (bv false) ∪ (ca d).image (bv true)) ∪
      (bd d).image bu).card ≤
        ((ca d).image (bv false) ∪ (ca d).image (bv true)).card +
          ((bd d).image bu).card := Finset.card_union_le _ _
    _ ≤ ((ca d).image (bv false)).card +
          ((ca d).image (bv true)).card +
          ((bd d).image bu).card := by
      have h := Finset.card_union_le ((ca d).image (bv false))
        ((ca d).image (bv true))
      omega
    _ ≤ 2 * (ca d).card + (bd d).card := by
      have hrow := Finset.card_image_le (s := ca d) (f := bv false)
      have hcol := Finset.card_image_le (s := ca d) (f := bv true)
      have hrect := Finset.card_image_le (s := bd d) (f := bu)
      omega

lemma ah (d : ℕ) :
    24 * (aw d).card ≤ 5 * (Fintype.card (cc d)) ^ 4 := by
  let q := Fintype.card (cc d)
  have hedge := ao d
  have hfour : 24 * (ca d).card ≤ q ^ 4 := by
    rw [bo]
    exact av q
  have hrect := ac d
  have hmul : 24 * (aw d).card ≤
      48 * (ca d).card + 24 * (bd d).card := by omega
  calc
    24 * (aw d).card ≤
        48 * (ca d).card + 24 * (bd d).card := hmul
    _ = 2 * (24 * (ca d).card) + 3 * (8 * (bd d).card) := by ring
    _ ≤ 2 * q ^ 4 + 3 * q ^ 4 := by gcongr
    _ = 5 * q ^ 4 := by ring

/- Every five vertices contain an edge. -/

lemma al {α : Type} [Fintype α]
    (hcard : Fintype.card α = 3) (f : α → Bool) :
    ∃ x y : α, x ≠ y ∧ f x = f y := by
  by_contra h
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    exact h ⟨x, y, hne, hxy⟩
  have hle := Fintype.card_le_of_injective f hinj
  rw [hcard, Fintype.card_bool] at hle
  omega

lemma ai {α : Type}
    {s : Finset α} (hcard : s.card = 3) (f : α → Bool) :
    ∃ p ∈ s.powersetCard 2, (∑ x ∈ p, f x) = false := by
  classical
  let g : ↥s → Bool := fun x ↦ f x
  have hsubcard : Fintype.card ↥s = 3 := by simpa using hcard
  obtain ⟨x, y, hxy, heq⟩ := al hsubcard g
  refine ⟨{x.1, y.1}, ?_, ?_⟩
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair (fun h ↦ hxy (Subtype.ext h))⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2
  · rw [Finset.sum_pair (fun h ↦ hxy (Subtype.ext h))]
    have heq' : f x.1 = f y.1 := heq
    rw [am]
    exact heq'

def bt {d : ℕ} (b : Bool) (S : Finset (bw d)) : Finset (cc d) :=
  (S.filter fun v ↦ v.1 = b).image Prod.snd

lemma bn {d : ℕ} {b : Bool} {S : Finset (bw d)} {x : cc d} :
    x ∈ bt b S ↔ (b, x) ∈ S := by
  constructor
  · intro hx
    obtain ⟨v, hv, hsecond⟩ := Finset.mem_image.mp hx
    have hv' := Finset.mem_filter.mp hv
    have hfirst : v.1 = b := hv'.2
    have : v = (b, x) := by
      apply Prod.ext
      · exact hfirst
      · exact hsecond
    simpa [this] using hv'.1
  · intro hx
    exact Finset.mem_image.mpr ⟨(b, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

lemma ak {d : ℕ} (b : Bool) (S : Finset (bw d)) :
    bv b (bt b S) ⊆ S := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact bn.mp hx

lemma bh {d : ℕ} (b : Bool) (S : Finset (bw d)) :
    (bt b S).card = (S.filter fun v ↦ v.1 = b).card := by
  apply Finset.card_image_iff.mpr
  intro v hv w hw hsecond
  have hvb := (Finset.mem_filter.mp hv).2
  have hwb := (Finset.mem_filter.mp hw).2
  apply Prod.ext
  · exact hvb.trans hwb.symm
  · exact hsecond

lemma ay {d : ℕ} (S : Finset (bw d)) :
    (bt false S).card + (bt true S).card = S.card := by
  rw [bh, bh]
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := S) (fun v : bw d ↦ v.1 = false)
  have htrue : (S.filter fun v : bw d ↦ ¬v.1 = false) =
      S.filter fun v ↦ v.1 = true := by
    ext v
    simp
  simpa [htrue] using hpartition

lemma ax {d : ℕ} {b : Bool} {S : Finset (bw d)}
    (hfour : 4 ≤ (bt b S).card) :
    ∃ e ∈ aw d, e ⊆ S := by
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hfour
  refine ⟨bv b s, ?_, ?_⟩
  · have hs : s ∈ ca d := Finset.mem_powersetCard.mpr
      ⟨hsub.trans (by simp [bt]), hcard⟩
    cases b
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact bn.mp (hsub hx)

lemma be {d : ℕ} {rp cp : Finset (cc d)}
    (hrp : rp ∈ cb d) (hcp : cp ∈ cb d)
    (heven : (∑ y ∈ cp, bs rp y) = false) :
    (Sigma.mk rp cp) ∈ bd d := by
  exact Finset.mem_sigma.mpr ⟨hrp, Finset.mem_filter.mpr ⟨hcp, heven⟩⟩

lemma ae {d : ℕ} {S : Finset (bw d)}
    {rp cp : Finset (cc d)} (hr : rp ⊆ bt false S)
    (hc : cp ⊆ bt true S) : bu (Sigma.mk rp cp) ⊆ S := by
  intro v hv
  simp only [bu, Finset.mem_union] at hv
  rcases hv with hv | hv
  · exact ak false S (Finset.mem_image.mpr <|
      let ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv
      ⟨x, hr hx, hEq⟩)
  · exact ak true S (Finset.mem_image.mpr <|
      let ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv
      ⟨x, hc hx, hEq⟩)

lemma bj {d : ℕ} {z : Sigma fun _ : Finset (cc d) ↦ Finset (cc d)}
    (hz : z ∈ bd d) : bu z ∈ aw d := by
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

lemma ar {d : ℕ} {S : Finset (bw d)}
    (hr : (bt false S).card = 3) (hc : (bt true S).card = 2) :
    ∃ e ∈ aw d, e ⊆ S := by
  let R := bt false S
  let C := bt true S
  let f : cc d → Bool := fun x ↦ ∑ y ∈ C, cd x y
  obtain ⟨rp, hrpR, hsum⟩ := ai hr f
  have hrpData := Finset.mem_powersetCard.mp hrpR
  have hrp : rp ∈ cb d := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, hrpData.2⟩
  have hcp : C ∈ cb d := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, hc⟩
  have heven : (∑ y ∈ C, bs rp y) = false := by
    calc
      (∑ y ∈ C, bs rp y) = ∑ x ∈ rp, ∑ y ∈ C, cd x y := by
        simp only [bs]
        rw [Finset.sum_comm]
      _ = false := hsum
  have hz := be hrp hcp heven
  refine ⟨bu (Sigma.mk rp C), bj hz, ?_⟩
  exact ae hrpData.1 (by rfl)

lemma aq {d : ℕ} {S : Finset (bw d)}
    (hr : (bt false S).card = 2) (hc : (bt true S).card = 3) :
    ∃ e ∈ aw d, e ⊆ S := by
  let R := bt false S
  let C := bt true S
  obtain ⟨cp, hcpC, heven⟩ :=
    ai hc (bs R)
  have hcpData := Finset.mem_powersetCard.mp hcpC
  have hrp : R ∈ cb d := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, hr⟩
  have hcp : cp ∈ cb d := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, hcpData.2⟩
  have hz := be hrp hcp heven
  refine ⟨bu (Sigma.mk R cp), bj hz, ?_⟩
  exact ae (by rfl) hcpData.1

lemma af {d : ℕ} {S : Finset (bw d)}
    (hS : S.card = 5) : ∃ e ∈ aw d, e ⊆ S := by
  have hsum := ay S
  rw [hS] at hsum
  by_cases hr4 : 4 ≤ (bt false S).card
  · exact ax hr4
  by_cases hc4 : 4 ≤ (bt true S).card
  · exact ax hc4
  have hrle : (bt false S).card ≤ 3 := by omega
  have hcle : (bt true S).card ≤ 3 := by omega
  by_cases hr3 : (bt false S).card = 3
  · apply ar hr3
    omega
  · apply aq
    · omega
    · omega

/- The chromatic number and the edge bound. -/

lemma br (d : ℕ) : Fintype.card (cc d) = 2 ^ d := by
  simp [cc]

lemma bl (d : ℕ) : Fintype.card (bw d) = 2 * 2 ^ d := by
  simp [bw, cc, Fintype.card_prod]

lemma aa (n : ℕ)
    (c : bw (n + 1) → Fin (2 ^ n - 1)) :
    ∃ e ∈ aw (n + 1), ∃ a, ∀ x ∈ e, c x = a := by
  have hcard : Fintype.card (Fin (2 ^ n - 1)) * 4 <
      Fintype.card (bw (n + 1)) := by
    rw [Fintype.card_fin, bl]
    rw [pow_succ]
    have hk : 2 ^ n - 1 < 2 ^ n :=
      Nat.sub_lt (pow_pos (by decide : (0 : ℕ) < 2) n) (by decide)
    calc
      (2 ^ n - 1) * 4 < 2 ^ n * 4 :=
        (Nat.mul_lt_mul_right (a := 4) (by decide)).2 hk
      _ = 2 * (2 ^ n * 2) := by ring
  obtain ⟨a, ha⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (f := c) hcard
  let fiberA := Finset.univ.filter fun x ↦ c x = a
  have hfive : 5 ≤ fiberA.card := by
    change 5 ≤ (Finset.univ.filter fun x ↦ c x = a).card
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hfive
  obtain ⟨e, he, hesub⟩ := af hScard
  refine ⟨e, he, a, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp (hSsub (hesub hx))).2


lemma ag (k : ℕ) (hk : 512 ≤ k) :
    80 * k ^ 4 < 24 * (3 * (k - 1) + 1).choose 4 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [ab]
  simp only [show 512 + t - 1 = 511 + t by omega, Nat.mul_add]
  rw [show 3 * 511 + 3 * t + 1 - 1 = 1533 + 3*t by omega,
      show 3 * 511 + 3 * t + 1 - 2 = 1532 + 3*t by omega,
      show 3 * 511 + 3 * t + 1 - 3 = 1531 + 3*t by omega]
  ring_nf
  omega

lemma ad (n : ℕ) (hn : 9 ≤ n) :
    (aw (n + 1)).card < (3 * (2 ^ n - 1) + 1).choose 4 := by
  let k := 2 ^ n
  have hk : 512 ≤ k := by
    change 2 ^ 9 ≤ 2 ^ n
    exact Nat.pow_le_pow_right (by decide) hn
  have hedge := ah (n + 1)
  have hedge' : 24 * (aw (n + 1)).card ≤ 80 * k ^ 4 := by
    calc
      24 * (aw (n + 1)).card ≤
          5 * Fintype.card (cc (n + 1)) ^ 4 := hedge
      _ = 80 * k ^ 4 := by
        rw [br, pow_succ]
        dsimp [k]
        ring
  have hbenchmark := ag k hk
  have hscaled : 24 * (aw (n + 1)).card <
      24 * (3 * (k - 1) + 1).choose 4 := hedge'.trans_lt hbenchmark
  exact (Nat.mul_lt_mul_left (a := 24) (by decide)).1 hscaled


end Erdos832.BinaryConstruction

open Erdos832.BinaryConstruction

theorem OMA.solution : type_of% @Erdos832.erdos_832 := by
  classical
  intro h
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (h 4 (by decide))
  let n := K + 9
  let ι := Fintype.equivFin (bw (n + 1))
  let edges := aw (n + 1)
  let H := edges.map ι.finsetCongr.toEmbedding
  have hunif : H.IsUniform 4 := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 he
    change (s.map ι.toEmbedding).card = 4
    simpa using ap (n + 1) s hs
  have hex : ∃ j, H.HypergraphColorable j := by
    refine ⟨_, id, fun e he ↦ Finset.one_lt_card.1 ?_⟩
    rw [hunif e he]
    decide
  let k := Nat.find hex
  have hchi : H.HasHypergraphChromaticNumber k :=
    ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  have hlarge : 2 ^ n ≤ k := by
    by_contra! hlt
    obtain ⟨c, hc⟩ := hchi.1
    have hj : k ≤ 2 ^ n - 1 := by omega
    obtain ⟨s, hs, a, ha⟩ := aa n
      (fun v ↦ Fin.castLE hj (c (ι v)))
    have hm : s.map ι.toEmbedding ∈ H := Finset.mem_map.2 ⟨s, hs, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc _ hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
    exact hxy (Fin.castLE_injective hj ((ha v hv).trans (ha w hw).symm))
  have hKpow : K ≤ 2 ^ n := by
    have hpow := Nat.mul_le_pow (a := 2) (by decide) K
    exact (show K ≤ 2 ^ K by omega).trans (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))
  have hlower := (hK k (hKpow.trans hlarge) _ H hunif hchi).1
  have hstrict := ad n (by dsimp [n]; omega)
  have hcard : H.card = (aw (n + 1)).card := Finset.card_map _
  have hmono : (3 * (2 ^ n - 1) + 1).choose 4 ≤ (3 * (k - 1) + 1).choose 4 :=
    Nat.choose_le_choose 4 (by omega)
  rw [hcard] at hlower
  exact (Nat.not_le_of_lt hstrict) (hmono.trans hlower)
