import OMAStatements.S_arxiv_2505_17325

namespace Proof_S_arxiv_2505_17325

open OMA.S_arxiv_2505_17325
open Function

structure Frame (B C : Type) where
  V : Type
  finite : Finite V
  label : V → B
  edge : V → V → C → Prop
  apart : ∀ {x y c}, edge x y c → label x ≠ label y
  flip : ∀ {x y c}, edge x y c → edge y x c
  unique : ∀ {x y c d}, edge x y c → edge x y d → c = d

structure Copy {B C : Type} (G H : Frame B C) where
  map : G.V → H.V
  label : ∀ x, H.label (map x) = G.label x
  edge : ∀ {x y c}, G.edge x y c → H.edge (map x) (map y) c

def Copy.id {B C} (G : Frame B C) : Copy G G :=
  {map := fun x => x, label := fun _ => rfl, edge := fun h => h}

def Copy.comp {B C} {G H J : Frame B C} (f : Copy G H) (g : Copy H J) : Copy G J :=
  ⟨g.map ∘ f.map, fun x => (g.label _).trans (f.label x), fun h => g.edge (f.edge h)⟩

def Uniform {B C K} (G : Frame B C) (f : G.V → G.V → K) (a b : B) (c : C) : Prop :=
  ∀ x y x' y', G.label x = a → G.label y = b → G.label x' = a → G.label y' = b →
    G.edge x y c → G.edge x' y' c → f x y = f x' y'

-- Amplify one class of edges between two parts with Hales–Jewett.
-- Line copies share the word vertices in those parts and have private vertices elsewhere.
set_option maxHeartbeats 1800000 in
lemma uniformStep {B C K : Type} [Finite B] [Finite K]
    (G : Frame B C) (a b : B) (c : C) :
    ∃ H : Frame B C, ∀ g : H.V → H.V → K, ∃ f : Copy G H,
      Uniform G (fun x y => g (f.map x) (f.map y)) a b c := by
  classical
  let := G.finite
  by_cases hab : a = b
  · refine ⟨G, fun g => ⟨Copy.id G, ?_⟩⟩
    intro x y x' y' hx hy _ _ he _
    exact (G.apart he (hx.trans (hab.trans hy.symm))).elim
  let A := {xy : G.V × G.V // G.label xy.1 = a ∧ G.label xy.2 = b ∧ G.edge xy.1 xy.2 c}
  obtain ⟨I, hI, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension A K
  let L := Combinatorics.Line A I
  have : Finite L := Finite.of_injective (fun l : L => l.idxFun)
    (fun l m h => by cases l; cases m; cases h; rfl)
  let W := (B × (I → G.V)) ⊕ (L × G.V)
  let tag : W → B := Sum.elim Prod.fst (fun z => G.label z.2)
  let pa (w : I → A) : W := .inl (a, fun i => (w i).val.1)
  let pb (w : I → A) : W := .inl (b, fun i => (w i).val.2)
  let emb (l : L) (x : G.V) : W :=
    if G.label x = a then .inl (a, fun i => ((l.idxFun i).map (fun t => t.val.1)).getD x)
    else if G.label x = b then .inl (b, fun i => ((l.idxFun i).map (fun t => t.val.2)).getD x)
    else .inr (l, x)
  have htag (l : L) (x : G.V) : tag (emb l x) = G.label x := by
    by_cases ha : G.label x = a
    · simp [emb, ha, tag]
    · by_cases hb : G.label x = b <;> simp [emb, ha, hb, tag, Ne.symm hab]
  have haemb (l : L) (x : G.V) (hx : G.label x = a) :
      emb l x = .inl (a, fun i => ((l.idxFun i).map (fun t => t.val.1)).getD x) := by
    simp [emb, hx]
  have hbemb (l : L) (x : G.V) (hx : G.label x = b) :
      emb l x = .inl (b, fun i => ((l.idxFun i).map (fun t => t.val.2)).getD x) := by
    simp [emb, hx, Ne.symm hab]
  have hiemb (l : L) : Injective (emb l) := by
    intro x y h
    have ht : G.label x = G.label y := by simpa only [htag] using congrArg tag h
    obtain ⟨i, hi⟩ := l.proper
    by_cases hx : G.label x = a
    · rw [haemb l x hx, haemb l y (ht.symm.trans hx)] at h
      injection h with h
      injection h with _ h
      simpa [hi] using congrFun h i
    · by_cases hy : G.label x = b
      · rw [hbemb l x hy, hbemb l y (ht.symm.trans hy)] at h
        injection h with h
        injection h with _ h
        simpa [hi] using congrFun h i
      · have h' : (Sum.inr (l,x) : W) = Sum.inr (l,y) := by
          simpa only [emb, hx, hy, ← ht, if_false] using h
        exact congrArg (fun w : W => w.elim (fun _ => x) Prod.snd) h'
  let edge (u v : W) (d : C) : Prop :=
    ∃ (l : L) (x y : G.V), emb l x = u ∧ emb l y = v ∧ G.edge x y d
  -- Any edge shared by two line copies has the same color in both copies.
  have huniq (l m : L) (x y x' y' : G.V) (d e : C)
      (hx : emb l x = emb m x') (hy : emb l y = emb m y')
      (hd : G.edge x y d) (he : G.edge x' y' e) : d = e := by
    by_cases hl : l = m
    · subst m
      exact G.unique hd (by rwa [hiemb l hx, hiemb l hy])
    have htx : G.label x = G.label x' := by simpa only [htag] using congrArg tag hx
    have hty : G.label y = G.label y' := by simpa only [htag] using congrArg tag hy
    have pub (z z' : G.V) (h : emb l z = emb m z') :
        G.label z = a ∨ G.label z = b := by
      have ht : G.label z = G.label z' := by simpa only [htag] using congrArg tag h
      by_contra hn
      push Not at hn
      have hh : l = m := by
        simpa [emb, hn.1, hn.2, ← ht] using congrArg
          (fun w : W => w.elim (fun _ => l) Prod.fst) h
      exact hl hh
    have compare (u v u' v' : G.V) (d e : C)
        (hu : emb l u = emb m u') (hv : emb l v = emb m v')
        (hua : G.label u = a) (hvb : G.label v = b)
        (hu'a : G.label u' = a) (hv'b : G.label v' = b)
        (hd : G.edge u v d) (he : G.edge u' v' e) : d = e := by
      rw [haemb l u hua, haemb m u' hu'a] at hu
      rw [hbemb l v hvb, hbemb m v' hv'b] at hv
      injection hu with hu
      injection hu with _ hu
      injection hv with hv
      injection hv with _ hv
      obtain ⟨i, hi⟩ := l.proper
      obtain ⟨j, hj⟩ := m.proper
      cases hm : m.idxFun i with
      | none =>
        have hu0 : u = u' := by simpa [hi, hm] using congrFun hu i
        have hv0 : v = v' := by simpa [hi, hm] using congrFun hv i
        exact G.unique hd (by rwa [hu0, hv0])
      | some t =>
        have hu0 : u = t.val.1 := by simpa [hi, hm] using congrFun hu i
        have hv0 : v = t.val.2 := by simpa [hi, hm] using congrFun hv i
        have hdc : d = c := G.unique hd (by simpa [hu0, hv0] using t.property.2.2)
        cases hn : l.idxFun j with
        | none =>
          have hu1 : u = u' := by simpa [hn, hj] using congrFun hu j
          have hv1 : v = v' := by simpa [hn, hj] using congrFun hv j
          exact G.unique hd (by rwa [hu1, hv1])
        | some t' =>
          have hu1 : t'.val.1 = u' := by simpa [hn, hj] using congrFun hu j
          have hv1 : t'.val.2 = v' := by simpa [hn, hj] using congrFun hv j
          exact hdc.trans (G.unique (by simpa [hu1, hv1] using t'.property.2.2) he)
    rcases pub x x' hx with hxa | hxb <;> rcases pub y y' hy with hya | hyb
    · exact (G.apart hd (hxa.trans hya.symm)).elim
    · exact compare x y x' y' d e hx hy hxa hyb (htx.symm.trans hxa) (hty.symm.trans hyb) hd he
    · exact compare y x y' x' d e hy hx hya hxb (hty.symm.trans hya) (htx.symm.trans hxb)
        (G.flip hd) (G.flip he)
    · exact (G.apart hd (hxb.trans hyb.symm)).elim
  let H : Frame B C :=
    ⟨W, inferInstance, tag, edge, by
      rintro u v d ⟨l, x, y, rfl, rfl, h⟩
      simpa only [htag] using G.apart h, by
      rintro u v d ⟨l, x, y, rfl, rfl, h⟩
      exact ⟨l, y, x, rfl, rfl, G.flip h⟩, by
      rintro u v d e ⟨l, x, y, rfl, rfl, hd⟩ ⟨m, x', y', hx, hy, he⟩
      exact huniq l m x y x' y' d e hx.symm hy.symm hd he⟩
  refine ⟨H, fun g => ?_⟩
  obtain ⟨l, k, hk⟩ := hHJ (fun w => g (pa w) (pb w))
  refine ⟨⟨emb l, htag l, fun {x y d} hd => ⟨l, x, y, rfl, rfl, hd⟩⟩, ?_⟩
  have val (x y : G.V) (hx : G.label x = a) (hy : G.label y = b) (h : G.edge x y c) :
      g (emb l x) (emb l y) = k := by
    have h' := hk (⟨(x,y), hx, hy, h⟩ : A)
    convert h' using 2
    · rw [haemb l x hx]
      congr 2
      funext i
      cases hi : l.idxFun i <;> simp [hi, Combinatorics.Line.coe_apply]
    · rw [hbemb l y hy]
      congr 2
      funext i
      cases hi : l.idxFun i <;> simp [hi, Combinatorics.Line.coe_apply]
  exact fun x y x' y' hx hy hx' hy' h h' => (val x y hx hy h).trans (val x' y' hx' hy' h').symm

lemma canonicalCopy {B C K : Type} [Finite B] [Finite C] [Finite K] [Nonempty K]
    (G : Frame B C) :
    ∃ H : Frame B C, ∀ g : H.V → H.V → K, ∃ (f : Copy G H) (F : B → B → C → K),
      ∀ x y c, G.edge x y c → g (f.map x) (f.map y) = F (G.label x) (G.label y) c := by
  classical
  let := Fintype.ofFinite (B × B × C)
  have aux (S : Finset (B × B × C)) :
      ∃ H : Frame B C, ∀ g : H.V → H.V → K, ∃ f : Copy G H,
        ∀ p ∈ S, Uniform G (fun x y => g (f.map x) (f.map y)) p.1 p.2.1 p.2.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨G, fun _ => ⟨Copy.id G, by simp⟩⟩
    | @insert p S hp ih =>
      obtain ⟨H, hH⟩ := ih
      obtain ⟨J, hJ⟩ := uniformStep (K := K) H p.1 p.2.1 p.2.2
      refine ⟨J, fun g => ?_⟩
      obtain ⟨j, hj⟩ := hJ g
      obtain ⟨f, hf⟩ := hH (fun x y => g (j.map x) (j.map y))
      refine ⟨f.comp j, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · intro x y x' y' hx hy hx' hy' he he'
        exact hj _ _ _ _ ((f.label _).trans hx) ((f.label _).trans hy)
          ((f.label _).trans hx') ((f.label _).trans hy') (f.edge he) (f.edge he')
      · exact hf _ ht
  obtain ⟨H, hH⟩ := aux Finset.univ
  refine ⟨H, fun g => ?_⟩
  obtain ⟨f, hf⟩ := hH g
  have hv (a b : B) (c : C) :
      ∃ k : K, ∀ x y, G.label x = a → G.label y = b → G.edge x y c →
        g (f.map x) (f.map y) = k := by
    by_cases h : ∃ x y, G.label x = a ∧ G.label y = b ∧ G.edge x y c
    · obtain ⟨x, y, hx, hy, he⟩ := h
      exact ⟨_, fun u v hu hv h => hf (a,b,c) (Finset.mem_univ _) u v x y hu hv hx hy h he⟩
    · exact ⟨Classical.arbitrary K, fun x y hx hy he => (h ⟨x,y,hx,hy,he⟩).elim⟩
  choose F hF using hv
  exact ⟨f, F, fun x y c h => hF _ _ _ x y rfl rfl h⟩


lemma endHomogeneous (K : Type) [Fintype K] [Nonempty K] (m : ℕ) :
    ∃ N : ℕ, ∀ (g : ℕ → ℕ → K) (S : Finset ℕ), N ≤ S.card →
      ∃ (T : Finset ℕ) (k : ℕ → K), T ⊆ S ∧ T.card = m ∧
        ∀ x ∈ T, ∀ y ∈ T, x < y → g x y = k x := by
  classical
  induction m with
  | zero =>
    exact ⟨0, fun g S _ => ⟨∅, fun n => g n n, by simp⟩⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨Fintype.card K * N + 1, fun g S hS => ?_⟩
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hn
    have ha : a ∈ S := S.min'_mem hn
    let U := S.erase a
    have hU : Fintype.card K * N ≤ U.card := by
      have := Finset.card_erase_of_mem ha
      dsimp [U]
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := g a) (s := U) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      Finset.univ_nonempty (by simpa using hU)
    obtain ⟨T, k, hTU, hm, hk⟩ := hN g (U.filter (fun y => g a y = c)) hc
    have hTS : T ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTU hx)).1
    have haT : a ∉ T := fun h => (Finset.notMem_erase a S) (Finset.mem_filter.mp (hTU h)).1
    refine ⟨insert a T, Function.update k a c, Finset.insert_subset ha hTS,
      by simp [haT, hm], ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hyT := (Finset.mem_insert.mp hy).resolve_left (ne_of_gt hxy)
      simpa using (Finset.mem_filter.mp (hTU hyT)).2
    · have hxa : x ≠ a := fun he => haT (he ▸ hx)
      have hyT : y ∈ T := (Finset.mem_insert.mp hy).resolve_left (by
        rintro rfl
        exact (not_lt_of_ge (S.min'_le x (hTS hx))) hxy)
      simpa [Function.update_of_ne hxa] using hk x hx y hyT hxy

abbrev UpPair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

def UpPair.map {M N : ℕ} (e : Fin M ↪o Fin N) (p : UpPair M) : UpPair N :=
  ⟨(e p.val.1, e p.val.2), e.strictMono p.property⟩

lemma pairRamsey (K : Type) [Finite K] [Nonempty K] :
    ∃ N : ℕ, ∀ g : UpPair N → K, ∃ (e : Fin 3 ↪o Fin N) (k : K),
      ∀ p : UpPair 3, g (p.map e) = k := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨N, hN⟩ := endHomogeneous K (Fintype.card K * 3)
  refine ⟨N, fun g => ?_⟩
  let g' (x y : ℕ) : K :=
    if h : x < N ∧ y < N ∧ x < y then g ⟨(⟨x,h.1⟩,⟨y,h.2.1⟩),h.2.2⟩
    else Classical.arbitrary K
  obtain ⟨T, k, hT, hm, hk⟩ := hN g' (Finset.range N) (by simp)
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := k) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty (by simpa using hm.ge)
  obtain ⟨U, hU, h3⟩ := Finset.exists_subset_card_eq hc
  let d := U.orderEmbOfFin h3
  have hd (i : Fin 3) : d i ∈ T.filter (fun x => k x = c) := hU (U.orderEmbOfFin_mem h3 i)
  have hb (i : Fin 3) : d i < N := Finset.mem_range.mp (hT (Finset.mem_filter.mp (hd i)).1)
  let e : Fin 3 ↪o Fin N :=
    OrderEmbedding.ofStrictMono (fun i => ⟨d i, hb i⟩) d.strictMono
  refine ⟨e, c, fun p => ?_⟩
  have h₁ := Finset.mem_filter.mp (hd p.val.1)
  have h₂ := Finset.mem_filter.mp (hd p.val.2)
  have hlt := d.strictMono p.property
  have h := (hk _ h₁.1 _ h₂.1 hlt).trans h₁.2
  have hcond : d p.val.1 < N ∧ d p.val.2 < N ∧ d p.val.1 < d p.val.2 := ⟨hb _, hb _, hlt⟩
  dsimp only [g'] at h
  rw [dif_pos hcond] at h
  exact h

-- Iterate pair Ramsey by treating a full table on the remaining coordinates as a color.
lemma gridRamsey (r : ℕ) (K : Type) [Finite K] [Nonempty K] :
    ∃ N : ℕ, ∀ f : (Fin r → UpPair N) → K, ∃ (J : Fin r → Fin 3 ↪o Fin N) (k : K),
      ∀ p : Fin r → UpPair 3, f (fun i => (p i).map (J i)) = k := by
  classical
  induction r with
  | zero =>
    exact ⟨3, fun f => ⟨fun i => Fin.elim0 i, f (fun i => Fin.elim0 i),
      fun p => congrArg f (Subsingleton.elim _ _)⟩⟩
  | succ r ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨M, hM⟩ := pairRamsey ((Fin r → UpPair R) → K)
    let N := max M R
    let em : Fin M ↪o Fin N := OrderEmbedding.ofStrictMono
      (Fin.castLE (le_max_left M R)) (fun _ _ h => h)
    let er : Fin R ↪o Fin N := OrderEmbedding.ofStrictMono
      (Fin.castLE (le_max_right M R)) (fun _ _ h => h)
    refine ⟨N, fun f => ?_⟩
    obtain ⟨e, g, hg⟩ := hM (fun p t => f (Fin.cons (p.map em) (fun i => (t i).map er)))
    obtain ⟨J, k, hk⟩ := hR g
    refine ⟨Fin.cons (e.trans em) (fun i => (J i).trans er), k, fun p => ?_⟩
    have h := congrFun (hg (p 0)) (fun i => (p i.succ).map (J i))
    rw [← hk (fun i => p i.succ), ← h]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def revSign {ι : Type} (x : ι → Bool) : ι → Bool := fun i => !(x i)

def sign {ι α : Type} [LinearOrder α] [DecidableLT α] (x y : ι → α) : ι → Bool :=
  fun i => decide (y i < x i)

def Between {ι : Type} (a b c : ι → Bool) : Prop :=
  ∀ i, c i = a i ∨ c i = b i

lemma signs_realized {ι : Type} (a b c : ι → Bool) (h : Between a b c) :
    ∃ u v w : ι → Fin 3,
      (∀ i, u i ≠ v i ∧ u i ≠ w i ∧ v i ≠ w i) ∧
      sign u v = a ∧ sign v w = b ∧ sign u w = c := by
  classical
  have aux (i : ι) : ∃ u v w : Fin 3, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      decide (v < u) = a i ∧ decide (w < v) = b i ∧ decide (w < u) = c i := by
    have hi := h i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp only [ha, hb, hc] at hi ⊢ <;> first | contradiction | decide
  choose u v w h using aux
  exact ⟨u,v,w,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,
    funext (fun i => (h i).2.2.2.1), funext (fun i => (h i).2.2.2.2.1),
    funext (fun i => (h i).2.2.2.2.2)⟩

-- Each fiber of a transitive comparison is closed under coordinatewise interpolation.
-- Complementation and this closure force the comparison to depend on one coordinate.
lemma signedProjection {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool)
    (hneg : ∀ a, f (revSign a) = !(f a))
    (hbetween : ∀ a b c, Between a b c → f a = f b → f c = f a) :
    ∃ q : ι, ∀ a : ι → Bool, f a = (a q ^^ f (fun _ => false)) := by
  classical
  let z : ι → Bool := fun _ => false
  let χ (s : Finset ι) : ι → Bool := fun i => decide (i ∈ s)
  have empty : χ ∅ = z := by funext i; simp [χ, z]
  have exists_q : ∃ q : ι, f (χ {q}) ≠ f z := by
    by_contra! h
    have aux (s : Finset ι) : f (χ s) = f z := by
      induction s using Finset.induction_on with
      | empty => rw [empty]
      | @insert q s hqs ih =>
        apply (hbetween (χ {q}) (χ s) (χ (insert q s)) ?_ ((h q).trans ih.symm)).trans (h q)
        intro i
        by_cases hi : i = q
        · left; simp [χ, hi]
        · right; simp [χ, hi]
    have hu : χ Finset.univ = revSign z := by funext i; simp [χ, revSign, z]
    have hbad := aux Finset.univ
    rw [hu, hneg] at hbad
    cases hf : f z <;> simp [hf] at hbad
  obtain ⟨q, hq⟩ := exists_q
  have pos (a : ι → Bool) (ha : a q = true) : f a ≠ f z := by
    intro hfa
    apply hq
    refine hbetween a z (χ {q}) ?_ hfa |>.trans hfa
    intro i
    by_cases hi : i = q
    · left; simpa [χ, hi] using ha.symm
    · right; simp [χ, hi, z]
  refine ⟨q, fun a => ?_⟩
  cases ha : a q with
  | false =>
    have hp := pos (revSign a) (by simp [revSign, ha])
    rw [hneg] at hp
    cases hf : f a <;> cases hz : f z <;> simp_all
  | true =>
    have hp := pos a ha
    cases hf : f a <;> cases hz : f z <;> simp_all

def test (P : Palette) (a b c : P.Color) : Bool → Bool → Bool → Prop
  | false, false, false => P.allowed a b c
  | true, false, false => P.allowed a c b
  | false, false, true => P.allowed b a c
  | false, true, true => P.allowed b c a
  | true, true, false => P.allowed c a b
  | true, true, true => P.allowed c b a
  | _, _, _ => False

lemma test_iff (P : Palette) (a b c : P.Color) (u v w : Bool) :
    SymmetricAllowed P (a,u) (b,v) (c,w) ↔ test P a b c u v w := by
  cases u <;> cases v <;> cases w
  all_goals constructor
  all_goals
    first
    | rintro ⟨i,j,k,h,e | e | e | e | e | e⟩ <;>
        simp_all [test, Prod.mk.injEq]
    | intro h
      first
      | exact h.elim
      | exact ⟨a,b,c,h,Or.inl rfl⟩
      | exact ⟨a,c,b,h,Or.inr (Or.inl rfl)⟩
      | exact ⟨b,a,c,h,Or.inr (Or.inr (Or.inl rfl))⟩
      | exact ⟨c,a,b,h,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | exact ⟨b,c,a,h,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      | exact ⟨c,b,a,h,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

lemma test_swap12 (P : Palette) (a b c : P.Color) (u v w : Bool) :
    test P a b c u v w ↔ test P a c b (!u) w v := by
  cases u <;> cases v <;> cases w <;> rfl

lemma test_swap23 (P : Palette) (a b c : P.Color) (u v w : Bool) :
    test P a b c u v w ↔ test P b a c v u (!w) := by
  cases u <;> cases v <;> cases w <;> rfl

lemma test_between {P : Palette} {a b c : P.Color} {u v w : Bool}
    (h : test P a b c u v w) : v = u ∨ v = w := by
  cases u <;> cases v <;> cases w <;> simp_all [test]

lemma decide_lt_flip {α : Type} [LinearOrder α] {x y : α} (h : x ≠ y) :
    decide (x < y) = !(decide (y < x)) := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt_of_gt h]

lemma decide_between {α : Type} [LinearOrder α] {x y z : α}
    (h : decide (y < x) = decide (z < y)) :
    decide (z < x) = decide (y < x) := by
  by_cases hxy : y < x
  · have hyz : z < y := by simpa [hxy, eq_comm] using h
    simp [hxy, hyz.trans hxy]
  · have hyz : ¬ z < y := by simpa [hxy, eq_comm] using h
    simp [hxy, not_lt_of_ge ((le_of_not_gt hxy).trans (le_of_not_gt hyz))]

def orient {V : Type} {n : ℕ} {K : Type} (rank : V → Fin n)
    (c : V → V → K) (x y : V) : K × Bool :=
  (if rank y < rank x then c y x else c x y, decide (rank y < rank x))

lemma orient_test {V : Type} {n : ℕ} {P : Palette} (rank : V → Fin n) (c : V → V → P.Color)
    {x y z : V} (hxy : rank x ≠ rank y) (hxz : rank x ≠ rank z) (hyz : rank y ≠ rank z)
    (R : V → V → V → Prop) (hR : R x y z)
    (s12 : ∀ {a b c}, R a b c → R b a c) (s23 : ∀ {a b c}, R a b c → R a c b)
    (hc : ∀ a b d, rank a < rank b → rank b < rank d → R a b d →
      P.allowed (c a b) (c a d) (c b d)) :
    SymmetricAllowed P (orient rank c x y) (orient rank c x z) (orient rank c y z) := by
  rcases lt_or_gt_of_ne hxy with h₁ | h₁
  · rcases lt_or_gt_of_ne hyz with h₂ | h₂
    · have h₃ := h₁.trans h₂
      simpa [orient, h₁.not_gt, h₂.not_gt, h₃.not_gt, test_iff, test] using hc x y z h₁ h₂ hR
    · rcases lt_or_gt_of_ne hxz with h₃ | h₃
      · simpa [orient, h₁.not_gt, h₂, h₃.not_gt, test_iff, test] using hc x z y h₃ h₂ (s23 hR)
      · simpa [orient, h₁.not_gt, h₂, h₃, test_iff, test] using hc z x y h₃ h₁ (s12 (s23 hR))
  · rcases lt_or_gt_of_ne hxz with h₃ | h₃
    · have h₂ := h₁.trans h₃
      simpa [orient, h₁, h₂.not_gt, h₃.not_gt, test_iff, test] using hc y x z h₁ h₃ (s12 hR)
    · rcases lt_or_gt_of_ne hyz with h₂ | h₂
      · simpa [orient, h₁, h₂.not_gt, h₃, test_iff, test] using hc y z x h₂ h₃ (s23 (s12 hR))
      · simpa [orient, h₁, h₂, h₃, test_iff, test] using hc z y x h₂ h₁ (s12 (s23 (s12 hR)))

lemma colorable_of_hom {n r : ℕ} {E : Finset (Finset (Fin n))}
    (P : Fin r → Palette) (Q : Palette) (q : Fin r) (reverse : Bool)
    (hP : ∀ i, Colorable E (P i)) (hQ : HasHom P q Q reverse) : Colorable E Q := by
  classical
  choose order color hc using hP
  obtain ⟨h, hh⟩ := hQ
  let rank (i : Fin r) (x : Fin n) := (order i).symm x
  let paint (i : Fin r) (x y : Fin n) := color i (rank i x) (rank i y)
  let R (x y z : Fin n) : Prop := {x,y,z} ∈ E
  have s12 {x y z} (h : R x y z) : R y x z := by simpa [R, Finset.insert_comm] using h
  have s23 {x y z} (h : R x y z) : R x z y := by
    dsimp [R] at h ⊢
    rwa [Finset.pair_comm z y]
  have paint_ok (i : Fin r) (x y z : Fin n) (hxy : rank i x < rank i y) (hyz : rank i y < rank i z)
      (he : R x y z) : (P i).allowed (paint i x y) (paint i x z) (paint i y z) := by
    apply hc i _ _ _ hxy hyz
    simpa [rank] using he
  let pc (x y : Fin n) (hxy : rank q x < rank q y) : ProductColor P q :=
    ⟨fun i => orient (rank i) (paint i) x y, by simp [orient, hxy.not_gt]⟩
  have allows (x y z : Fin n) (hxy : rank q x < rank q y) (hyz : rank q y < rank q z)
      (he : R x y z) : ProductAllowed P q (pc x y hxy) (pc x z (hxy.trans hyz)) (pc y z hyz) := by
    refine ⟨?_, fun i _ => ?_⟩
    · simpa [pc, orient, hxy.not_gt, hyz.not_gt, (hxy.trans hyz).not_gt] using
        paint_ok q x y z hxy hyz he
    · have inj (a b : Fin n) (hne : a ≠ b) : rank i a ≠ rank i b :=
        fun h => hne ((order i).symm.injective h)
      exact orient_test (rank i) (paint i) (inj x y (ne_of_apply_ne _ hxy.ne))
        (inj x z (ne_of_apply_ne _ (hxy.trans hyz).ne)) (inj y z (ne_of_apply_ne _ hyz.ne))
        R he s12 s23 (paint_ok i)
  cases reverse
  · let col (i j : Fin n) : Q.Color :=
      if hij : i < j then h (pc (order q i) (order q j) (by simpa [rank] using hij))
      else ⟨0, Q.positive⟩
    refine ⟨order q, col, fun i j k hij hjk he => ?_⟩
    have h₁ : rank q (order q i) < rank q (order q j) := by simpa [rank] using hij
    have h₂ : rank q (order q j) < rank q (order q k) := by simpa [rank] using hjk
    simpa [col, hij, hjk, hij.trans hjk] using hh _ _ _ (allows _ _ _ h₁ h₂ he)
  · let col (i j : Fin n) : Q.Color :=
      if hij : i < j then h (pc (order q j.rev) (order q i.rev)
        (by simpa [rank] using (Fin.rev_lt_rev.mpr hij)))
      else ⟨0, Q.positive⟩
    refine ⟨Fin.revPerm.trans (order q), col, fun i j k hij hjk he => ?_⟩
    have h₁ : rank q (order q k.rev) < rank q (order q j.rev) := by
      simpa [rank] using Fin.rev_lt_rev.mpr hjk
    have h₂ : rank q (order q j.rev) < rank q (order q i.rev) := by
      simpa [rank] using Fin.rev_lt_rev.mpr hij
    have he' : R (order q k.rev) (order q j.rev) (order q i.rev) := s12 (s23 (s12 he))
    simpa [col, hij, hjk, hij.trans hjk] using hh _ _ _ (allows _ _ _ h₁ h₂ he')

structure Triangles (V : Type) where
  rel : V → V → V → Prop
  distinct : ∀ {x y z}, rel x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z
  swap12 : ∀ {x y z}, rel x y z → rel y x z
  swap23 : ∀ {x y z}, rel x y z → rel x z y

def Paint {V : Type} (T : Triangles V) (P : Palette) : Prop :=
  ∃ (n : ℕ) (rank : V ≃ Fin n) (c : V → V → P.Color),
    ∀ x y z, rank x < rank y → rank y < rank z → T.rel x y z →
      P.allowed (c x y) (c x z) (c y z)

noncomputable def Triangles.finset {V : Type} {n : ℕ} (T : Triangles V) (e : V ≃ Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun s => ∃ x y z, T.rel x y z ∧ s = {e x,e y,e z}

lemma Triangles.mem_finset {V : Type} {n : ℕ} (T : Triangles V) (e : V ≃ Fin n)
    (x y z : V) :
    {e x,e y,e z} ∈ T.finset e ↔ T.rel x y z := by
  classical
  constructor
  · intro h
    obtain ⟨a,b,c,hr,he⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hab,hac,hbc⟩ := T.distinct hr
    have hba := Ne.symm hab
    have hca := Ne.symm hac
    have hcb := Ne.symm hbc
    have ht (w : V) (hw : e w ∈ ({e a,e b,e c} : Finset (Fin n))) :
        w = a ∨ w = b ∨ w = c := by simpa [e.apply_eq_iff_eq] using hw
    have hx := ht x (by rw [← he]; simp)
    have hy := ht y (by rw [← he]; simp)
    have hz := ht z (by rw [← he]; simp)
    have hc (w : V) (hw : e w ∈ ({e x,e y,e z} : Finset (Fin n))) :
        w = x ∨ w = y ∨ w = z := by simpa [e.apply_eq_iff_eq] using hw
    have ha := hc a (by rw [he]; simp)
    have hb := hc b (by rw [he]; simp)
    have hc' := hc c (by rw [he]; simp)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl
    all_goals first
      | exact hr
      | exact T.swap12 hr
      | exact T.swap23 hr
      | exact T.swap12 (T.swap23 hr)
      | exact T.swap23 (T.swap12 hr)
      | exact T.swap12 (T.swap23 (T.swap12 hr))
      | simp_all
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,y,z,h,rfl⟩

lemma Triangles.card_finset {V : Type} {n : ℕ} (T : Triangles V) (e : V ≃ Fin n)
    {s : Finset (Fin n)} (h : s ∈ T.finset e) : s.card = 3 := by
  classical
  obtain ⟨a,b,c,hr,rfl⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨hab,hac,hbc⟩ := T.distinct hr
  have hab' : e a ≠ e b := fun h => hab (e.injective h)
  have hac' : e a ≠ e c := fun h => hac (e.injective h)
  have hbc' : e b ≠ e c := fun h => hbc (e.injective h)
  have h : e a ∉ ({e b,e c} : Finset (Fin n)) := by simp [hab', hac']
  rw [Finset.card_insert_of_notMem h, Finset.card_insert_of_notMem (by simpa using hbc')]
  simp

lemma colorable_iff_paint {V : Type} {n : ℕ} (T : Triangles V) (e : V ≃ Fin n) (P : Palette) :
    Colorable (T.finset e) P ↔ Paint T P := by
  constructor
  · rintro ⟨o,c,h⟩
    let rank := e.trans o.symm
    refine ⟨n, rank, fun x y => c (rank x) (rank y), fun x y z hxy hyz hr => ?_⟩
    apply h _ _ _ hxy hyz
    simpa [rank] using (T.mem_finset e x y z).mpr hr
  · rintro ⟨m,rank,c,h⟩
    let e' : Fin m ≃ Fin n := rank.symm.trans e
    have hm : m = n := by simpa using Fintype.card_congr e'
    subst m
    refine ⟨e', fun i j => c (rank.symm i) (rank.symm j), fun i j k hij hjk he => ?_⟩
    apply h <;> first
    | simpa using hij
    | simpa using hjk
    | exact (T.mem_finset e _ _ _).mp he

noncomputable def fullFrame (B C : Type) [Finite B] [Finite C] : Frame B C := by
  classical
  let := Fintype.ofFinite B
  let edge (x y : (Sym2 B → C) × B) (c : C) :=
    x.2 ≠ y.2 ∧ x.1 = y.1 ∧ x.1 (Sym2.mk x.2 y.2) = c
  exact ⟨_, inferInstance, Prod.snd, edge, fun h => h.1,
    fun h => ⟨Ne.symm h.1, h.2.1.symm, by rw [← h.2.1, Sym2.eq_swap]; exact h.2.2⟩,
    fun h k => h.2.2.symm.trans k.2.2⟩

lemma fullFrame_triangle {B C : Type} [Finite B] [Finite C] (u v w : B)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b c : C) :
    let G := fullFrame B C
    ∃ x y z : G.V, G.label x = u ∧ G.label y = v ∧ G.label z = w ∧
      G.edge x y a ∧ G.edge x z b ∧ G.edge y z c := by
  classical
  let uv := Sym2.mk u v
  let uw := Sym2.mk u w
  let vw := Sym2.mk v w
  have ha : uw ≠ uv := by
    simp [uv, uw, huv, Ne.symm hvw]
  have hb : vw ≠ uv := by
    simp [uv, vw, Ne.symm huv, Ne.symm huw]
  have hc : vw ≠ uw := by
    simp [uw, vw, Ne.symm huv, hvw, Ne.symm huw]
  let t (p : Sym2 B) := if p = uv then a else if p = uw then b else c
  exact ⟨(t,u),(t,v),(t,w),rfl,rfl,rfl,⟨huv,rfl,by change t uv = a; simp [t]⟩,
    ⟨huw,rfl,by change t uw = b; simp [t, ha]⟩,
    ⟨hvw,rfl,by change t vw = c; simp [t, hb, hc]⟩⟩

def Separate {r N : ℕ} (u v w : Fin r → Fin N) : Prop :=
  ∀ i, u i ≠ v i ∧ u i ≠ w i ∧ v i ≠ w i

def Frame.Rel {r N : ℕ} (P : Fin r → Palette)
    (G : Frame (Fin r → Fin N) (∀ i, (P i).Color)) (x y z : G.V) : Prop :=
  ∃ a b c, G.edge x y a ∧ G.edge x z b ∧ G.edge y z c ∧
    Separate (G.label x) (G.label y) (G.label z) ∧
    ∀ i, test (P i) (a i) (b i) (c i)
      (sign (G.label x) (G.label y) i) (sign (G.label x) (G.label z) i)
      (sign (G.label y) (G.label z) i)

def Frame.triangles {r N : ℕ} (P : Fin r → Palette)
    (G : Frame (Fin r → Fin N) (∀ i, (P i).Color)) : Triangles G.V where
  rel := G.Rel P
  distinct := by
    rintro x y z ⟨a,b,c,ha,hb,hc,_,_⟩
    exact ⟨ne_of_apply_ne _ (G.apart ha), ne_of_apply_ne _ (G.apart hb), ne_of_apply_ne _ (G.apart hc)⟩
  swap12 := by
    rintro x y z ⟨a,b,c,ha,hb,hc,hs,ht⟩
    refine ⟨a,c,b,G.flip ha,hc,hb,fun i => ⟨(hs i).1.symm,(hs i).2.2,(hs i).2.1⟩,fun i => ?_⟩
    rw [show sign (G.label y) (G.label x) i = !(sign (G.label x) (G.label y) i) from
      decide_lt_flip (hs i).1]
    exact (test_swap12 _ _ _ _ _ _ _).mp (ht i)
  swap23 := by
    rintro x y z ⟨a,b,c,ha,hb,hc,hs,ht⟩
    refine ⟨b,a,c,hb,ha,G.flip hc,fun i => ⟨(hs i).2.1,(hs i).1,(hs i).2.2.symm⟩,fun i => ?_⟩
    rw [show sign (G.label z) (G.label y) i = !(sign (G.label y) (G.label z) i) from
      decide_lt_flip (hs i).2.2]
    exact (test_swap23 _ _ _ _ _ _ _).mp (ht i)

lemma rankBy {V : Type} [Finite V] {N : ℕ} (label : V → Fin N) :
    ∃ (n : ℕ) (rank : V ≃ Fin n), ∀ {x y}, label x < label y → rank x < rank y := by
  classical
  let := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let f (x : V) : Fin N ×ₗ Fin (Fintype.card V) := toLex (label x, e x)
  have hf : Injective f := fun x y h => e.injective (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder V := LinearOrder.lift' f hf
  let rank := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine ⟨_,rank.toEquiv,fun {x y} h => rank.strictMono ?_⟩
  change f x < f y
  exact Prod.Lex.left _ _ h

lemma Frame.paint {r N : ℕ} (P : Fin r → Palette)
    (G : Frame (Fin r → Fin N) (∀ i, (P i).Color)) (i : Fin r) :
    Paint (G.triangles P) (P i) := by
  classical
  let := G.finite
  obtain ⟨n, rank, hrank⟩ := rankBy (fun x => G.label x i)
  let col (x y : G.V) : (P i).Color :=
    if h : ∃ c, G.edge x y c then (Classical.choose h) i else ⟨0, (P i).positive⟩
  have col_eq {x y c} (h : G.edge x y c) : col x y = c i := by
    unfold col
    rw [dif_pos ⟨c,h⟩, G.unique (Classical.choose_spec ⟨c,h⟩) h]
  refine ⟨n,rank,col,fun x y z hxy hyz h => ?_⟩
  obtain ⟨a,b,c,ha,hb,hc,hs,ht⟩ := h
  have h₁ : ¬ G.label y i < G.label x i := fun h => hxy.not_gt (hrank h)
  have h₂ : ¬ G.label z i < G.label x i := fun h => (hxy.trans hyz).not_gt (hrank h)
  have h₃ : ¬ G.label z i < G.label y i := fun h => hyz.not_gt (hrank h)
  simpa [sign, h₁,h₂,h₃,test,col_eq ha,col_eq hb,col_eq hc] using ht i

lemma canonicalGrid {r : ℕ} (C K : Type) [Finite C] [Finite K] [Nonempty K] :
    ∃ N : ℕ, ∀ F : (Fin r → Fin N) → (Fin r → Fin N) → C → K,
      ∃ (J : Fin r → Fin 3 ↪o Fin N) (k : (Fin r → Bool) → C → K),
        ∀ (u v : Fin r → Fin 3), (∀ i, u i ≠ v i) → ∀ c,
          F (fun i => J i (u i)) (fun i => J i (v i)) c = k (sign u v) c := by
  classical
  obtain ⟨N,hN⟩ := gridRamsey r ((Fin r → Bool) → C → K)
  refine ⟨N,fun F => ?_⟩
  let f (p : Fin r → UpPair N) (s : Fin r → Bool) (c : C) :=
    F (fun i => if s i then (p i).val.2 else (p i).val.1)
      (fun i => if s i then (p i).val.1 else (p i).val.2) c
  obtain ⟨J,k,hk⟩ := hN f
  refine ⟨J,k,fun u v hn c => ?_⟩
  let p (i : Fin r) : UpPair 3 :=
    if h : v i < u i then ⟨(v i,u i), h⟩ else
      ⟨(u i,v i), lt_of_le_of_ne (le_of_not_gt h) (hn i)⟩
  have h := congrFun (congrFun (hk p) (sign u v)) c
  have hu : (fun i => if sign u v i then ((p i).map (J i)).val.2 else
      ((p i).map (J i)).val.1) = fun i => J i (u i) := by
    funext i
    by_cases hi : v i < u i <;> simp [sign,p,hi,UpPair.map]
  have hv : (fun i => if sign u v i then ((p i).map (J i)).val.1 else
      ((p i).map (J i)).val.2) = fun i => J i (v i) := by
    funext i
    by_cases hi : v i < u i <;> simp [sign,p,hi,UpPair.map]
  dsimp only [f] at h
  rw [hu,hv] at h
  exact h

lemma sign_lift {r N : ℕ} (J : Fin r → Fin 3 ↪o Fin N) (u v : Fin r → Fin 3) :
    sign (fun i => J i (u i)) (fun i => J i (v i)) = sign u v := by
  funext i
  simp [sign]

lemma sign_flip {r : ℕ} (u v : Fin r → Fin 3) (h : ∀ i, u i ≠ v i) :
    sign v u = revSign (sign u v) :=
  funext fun i => decide_lt_flip (h i)

set_option maxHeartbeats 2500000 in
lemma separation {r s : ℕ} (hr : 0 < r) (P : Fin r → Palette) (Q : Fin s → Palette)
    (noHom : ∀ q j, ¬ HasHom P q (Q j) false ∧ ¬ HasHom P q (Q j) true) :
    ∃ (n : ℕ) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.card = 3) ∧
      (∀ i, Colorable E (P i)) ∧ (∀ j, ¬ Colorable E (Q j)) := by
  classical
  let C := ∀ i, (P i).Color
  let K := (∀ j, (Q j).Color) × Bool
  let dC : C := fun i => ⟨0,(P i).positive⟩
  let dQ : ∀ j, (Q j).Color := fun j => ⟨0,(Q j).positive⟩
  let : Nonempty K := ⟨dQ,false⟩
  obtain ⟨N, hN⟩ := canonicalGrid (r := r) C K
  let B := Fin r → Fin N
  let G := fullFrame B C
  obtain ⟨H, hH⟩ := canonicalCopy (K := K) G
  let := H.finite
  let := Fintype.ofFinite H.V
  let enc := Fintype.equivFin H.V
  let T := H.triangles P
  refine ⟨_, T.finset enc, fun e he => T.card_finset enc he,
    fun i => (colorable_iff_paint T enc _).mpr (H.paint P i), ?_⟩
  intro j hj
  obtain ⟨n,rank,col,hcol⟩ := (colorable_iff_paint T enc (Q j)).mp hj
  let g (x y : H.V) : K :=
    (Function.update dQ j (orient rank col x y).1, (orient rank col x y).2)
  have proj (x y : H.V) : ((g x y).1 j, (g x y).2) = orient rank col x y := by
    simp [g]
  obtain ⟨e,F,hF⟩ := hH g
  obtain ⟨J,k,hJ⟩ := hN F
  let lift (u : Fin r → Fin 3) : B := fun i => J i (u i)
  let i₀ : Fin r := ⟨0,hr⟩
  have ne_lift (u v : Fin r → Fin 3) (hs : ∀ i, u i ≠ v i) : lift u ≠ lift v :=
    fun h => hs i₀ ((J i₀).injective (congrFun h i₀))
  have real (u v w : Fin r → Fin 3) (hs : Separate u v w) (a b c : C) :
      ∃ x y z : H.V, H.label x = lift u ∧ H.label y = lift v ∧ H.label z = lift w ∧
        H.edge x y a ∧ H.edge x z b ∧ H.edge y z c ∧
        g x y = k (sign u v) a ∧ g x z = k (sign u w) b ∧ g y z = k (sign v w) c ∧
        g y x = k (sign v u) a := by
    obtain ⟨x,y,z,hx,hy,hz,ha,hb,hc⟩ := fullFrame_triangle (lift u) (lift v) (lift w)
      (ne_lift _ _ (fun i => (hs i).1)) (ne_lift _ _ (fun i => (hs i).2.1))
      (ne_lift _ _ (fun i => (hs i).2.2)) a b c
    refine ⟨e.map x,e.map y,e.map z,(e.label x).trans hx,(e.label y).trans hy,(e.label z).trans hz,
      e.edge ha,e.edge hb,e.edge hc,?_⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [hF _ _ _ ha,hx,hy]; exact hJ u v (fun i => (hs i).1) a
    · rw [hF _ _ _ hb,hx,hz]; exact hJ u w (fun i => (hs i).2.1) b
    · rw [hF _ _ _ hc,hy,hz]; exact hJ v w (fun i => (hs i).2.2) c
    · rw [hF _ _ _ (G.flip ha),hy,hx]; exact hJ v u (fun i => (hs i).1.symm) a
  -- Realizing all input colors on each triangle forces the comparison to ignore those colors.
  have transitive (u v w : Fin r → Bool) (hs : Between u v w) (a b c : C)
      (he : (k u a).2 = (k v c).2) : (k w b).2 = (k u a).2 := by
    obtain ⟨u',v',w',hsep,hu,hv,hw⟩ := signs_realized u v w hs
    obtain ⟨x,y,z,_,_,_,_,_,_,hxy,hxz,hyz,_⟩ := real u' v' w' hsep a b c
    rw [hu] at hxy
    rw [hv] at hyz
    rw [hw] at hxz
    rw [← hxy, ← hxz]
    rw [← hxy, ← hyz] at he
    exact decide_between he
  let f (u : Fin r → Bool) := (k u dC).2
  have kind (u : Fin r → Bool) (c : C) : (k u c).2 = f u :=
    transitive u u u (fun _ => Or.inl rfl) dC c dC rfl
  have neg (u : Fin r → Bool) : f (revSign u) = !(f u) := by
    obtain ⟨u',v',w',hs,hu,_,_⟩ := signs_realized u u u (fun _ => Or.inl rfl)
    obtain ⟨x,y,z,_,_,_,ha,_,_,hxy,_,_,hyx⟩ := real u' v' w' hs dC dC dC
    rw [sign_flip _ _ (fun i => (hs i).1), hu] at hyx
    rw [hu] at hxy
    have hne : rank x ≠ rank y := fun h => H.apart ha (congrArg H.label (rank.injective h))
    change (k (revSign u) dC).2 = !(k u dC).2
    rw [← hyx, ← hxy]
    exact decide_lt_flip hne
  obtain ⟨q,hq⟩ := signedProjection f neg (fun u v w hs he => transitive u v w hs dC dC dC he)
  let reverse := f (fun _ => false)
  have hh : HasHom P q (Q j) reverse := by
    let signOf (x : ProductColor P q) : Fin r → Bool := fun i => (x.val i).2
    let colorOf (x : ProductColor P q) : C := fun i => (x.val i).1
    let hom (x : ProductColor P q) : (Q j).Color := (k (signOf x) (colorOf x)).1 j
    refine ⟨hom,fun a b c h => ?_⟩
    have hall (i : Fin r) : test (P i) (colorOf a i) (colorOf b i) (colorOf c i)
        (signOf a i) (signOf b i) (signOf c i) := by
      by_cases he : i = q
      · subst i
        simpa [signOf,colorOf,a.property,b.property,c.property,test] using h.1
      · exact (test_iff _ _ _ _ _ _ _).mp (h.2 i he)
    obtain ⟨u,v,w,hs,hu,hv,hw⟩ :=
      signs_realized (signOf a) (signOf c) (signOf b) (fun i => test_between (hall i))
    obtain ⟨x,y,z,hx,hy,hz,ha,hb,hc,hxy,hxz,hyz,_⟩ :=
      real u v w hs (colorOf a) (colorOf b) (colorOf c)
    have he : T.rel x y z := by
      refine ⟨colorOf a,colorOf b,colorOf c,ha,hb,hc,?_,fun i => ?_⟩
      · rw [hx,hy,hz]
        exact fun i => ⟨fun e => (hs i).1 ((J i).injective e),
          fun e => (hs i).2.1 ((J i).injective e), fun e => (hs i).2.2 ((J i).injective e)⟩
      · rw [hx,hy,hz]
        change test _ _ _ _ (sign (fun i => J i (u i)) (fun i => J i (v i)) i)
          (sign (fun i => J i (u i)) (fun i => J i (w i)) i)
          (sign (fun i => J i (v i)) (fun i => J i (w i)) i)
        rw [sign_lift,sign_lift,sign_lift,hu,hv,hw]
        exact hall i
    have ⟨hxy',hxz',hyz'⟩ := T.distinct he
    have Hallow := orient_test rank col (fun h => hxy' (rank.injective h))
      (fun h => hxz' (rank.injective h)) (fun h => hyz' (rank.injective h))
      T.rel he T.swap12 T.swap23 hcol
    have hsign (d : ProductColor P q) : (k (signOf d) (colorOf d)).2 = reverse := by
      rw [kind,hq]
      simp [signOf, d.property, reverse]
    have ha' : orient rank col x y = (hom a, reverse) := by rw [← proj,hxy,hu,hsign]
    have hb' : orient rank col x z = (hom b, reverse) := by rw [← proj,hxz,hw,hsign]
    have hc' : orient rank col y z = (hom c, reverse) := by rw [← proj,hyz,hv,hsign]
    rw [ha',hb',hc',test_iff] at Hallow
    cases hr : reverse <;> simpa only [hr, test, Bool.false_eq_true, ↓reduceIte, ite_true] using Hallow
  cases hrev : reverse
  · exact (noHom q j).1 (hrev ▸ hh)
  · exact (noHom q j).2 (hrev ▸ hh)

end Proof_S_arxiv_2505_17325

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_17325.main := by
  intro r s hr P Q
  constructor
  · rintro ⟨n,E,_,hP,hQ⟩ q j
    exact ⟨fun h => hQ j (Proof_S_arxiv_2505_17325.colorable_of_hom P (Q j) q false hP h),
      fun h => hQ j (Proof_S_arxiv_2505_17325.colorable_of_hom P (Q j) q true hP h)⟩
  · exact Proof_S_arxiv_2505_17325.separation hr P Q
