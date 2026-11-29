import OMAStatements.S_oeis_a324018
import Mathlib

/-! Proof by two edge-disjoint planar `K₄`s. The faces `K₁ = {x₂ = 0}` and `K₂ = {x₂ = 1}` of the
cube spanned by the first three coordinates (all other coordinates `0`) are coplanar 4-sets with
disjoint vertex sets, so their edge sets `E₁`, `E₂` (6 edges each) are disjoint. By
inclusion–exclusion, with `N = C(2ⁿ, 2)`, the colourings with neither `E₁` nor `E₂`
monochromatic number at most `2^N - 4 · 2^(N-6) + 4 · 2^(N-12) = 3844 · 2^(N-12)`, which equals
`31 · (2^(N-5) - 2^(N-10))`. Every colouring counted by `a324018` is among them, and the colouring
"colour an edge iff it lies in the face `K₃ = {x₀ = 0}`" is among them but makes `K₃`
monochromatic, so the inequality is strict. -/

namespace OMA.P_a324018
open OMA.S_oeis_a324018 Finset
open scoped Classical

/-! ### Counting colourings -/

section Count
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma card_fix (s : Finset α) (g : α → Bool) :
    #(univ.filter (fun c : α → Bool => ∀ x ∈ s, c x = g x)) = 2 ^ (Fintype.card α - #s) := by
  have h : univ.filter (fun c : α → Bool => ∀ x ∈ s, c x = g x) =
      Fintype.piFinset (fun x => if x ∈ s then {g x} else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      split_ifs with hx
      · simp [h x hx]
      · simp
    · intro h x hx
      have := h x
      rw [if_pos hx] at this
      simpa using this
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, card_univ, Fintype.card_bool]
  rw [prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  have hc : univ.filter (fun x => x ∉ s) = sᶜ := by ext; simp
  rw [hc, card_compl]

def Mono (E : Finset α) (c : α → Bool) : Prop := ∃ b, ∀ x ∈ E, c x = b

lemma card_mono (E : Finset α) (hE : E.Nonempty) :
    #(univ.filter (Mono E)) = 2 * 2 ^ (Fintype.card α - #E) := by
  have h : univ.filter (Mono E) = univ.filter (fun c : α → Bool => ∀ x ∈ E, c x = (fun _ => false) x) ∪
      univ.filter (fun c : α → Bool => ∀ x ∈ E, c x = (fun _ => true) x) := by
    ext c
    simp [Mono, Bool.exists_bool]
  rw [h, card_union_of_disjoint, card_fix, card_fix]
  · ring
  · rw [disjoint_filter]
    intro c _ h1 h2
    obtain ⟨x, hx⟩ := hE
    have := (h1 x hx).symm.trans (h2 x hx)
    simp at this

lemma card_two_fix (E F : Finset α) (hEF : Disjoint E F) (b b' : Bool) :
    #(univ.filter (fun c : α → Bool => (∀ x ∈ E, c x = b) ∧ (∀ x ∈ F, c x = b'))) =
      2 ^ (Fintype.card α - (#E + #F)) := by
  have h : univ.filter (fun c : α → Bool => (∀ x ∈ E, c x = b) ∧ (∀ x ∈ F, c x = b')) =
      univ.filter (fun c : α → Bool => ∀ x ∈ E ∪ F, c x = (fun x => if x ∈ E then b else b') x) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩ x (hx | hx)
      · simp [hx, h1 x hx]
      · have : x ∉ E := fun h => Finset.disjoint_left.mp hEF h hx
        simp [this, h2 x hx]
    · intro h
      refine ⟨fun x hx => by simpa [hx] using h x (Or.inl hx), fun x hx => ?_⟩
      have : x ∉ E := fun h => Finset.disjoint_left.mp hEF h hx
      simpa [this] using h x (Or.inr hx)
  rw [h, card_fix, card_union_of_disjoint hEF]

lemma card_mono2_le (E F : Finset α) (hEF : Disjoint E F) :
    #(univ.filter (fun c => Mono E c ∧ Mono F c)) ≤ 4 * 2 ^ (Fintype.card α - (#E + #F)) := by
  have h : univ.filter (fun c => Mono E c ∧ Mono F c) ⊆ (univ : Finset (Bool × Bool)).biUnion
      (fun p => univ.filter (fun c : α → Bool => (∀ x ∈ E, c x = p.1) ∧ (∀ x ∈ F, c x = p.2))) := by
    rw [Finset.subset_iff]
    intro c hc
    obtain ⟨_, hm1, hm2⟩ := mem_filter.mp hc
    obtain ⟨b, hb⟩ := hm1
    obtain ⟨b', hb'⟩ := hm2
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨(b, b'), hb, hb'⟩
  calc _ ≤ _ := card_le_card h
    _ ≤ ∑ p : Bool × Bool, #(univ.filter
          (fun c : α → Bool => (∀ x ∈ E, c x = p.1) ∧ (∀ x ∈ F, c x = p.2))) := card_biUnion_le
    _ = 4 * 2 ^ (Fintype.card α - (#E + #F)) := by
      simp only [card_two_fix E F hEF, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        smul_eq_mul]

lemma card_nonmono (E F : Finset α) (hEF : Disjoint E F) (hE : E.Nonempty) (hF : F.Nonempty) :
    #(univ.filter (fun c => ¬ Mono E c ∧ ¬ Mono F c)) + 2 * 2 ^ (Fintype.card α - #E) +
      2 * 2 ^ (Fintype.card α - #F) ≤ 2 ^ Fintype.card α + 4 * 2 ^ (Fintype.card α - (#E + #F)) := by
  have hu := card_union_add_card_inter (univ.filter (Mono E)) (univ.filter (Mono F))
  have hc : univ.filter (fun c => ¬ Mono E c ∧ ¬ Mono F c) =
      (univ.filter (Mono E) ∪ univ.filter (Mono F))ᶜ := by
    ext c; simp
  have hcard := card_compl (univ.filter (Mono E) ∪ univ.filter (Mono F))
  rw [← hc] at hcard
  have hi : univ.filter (Mono E) ∩ univ.filter (Mono F) =
      univ.filter (fun c => Mono E c ∧ Mono F c) := by
    ext c; simp
  rw [hi, card_mono E hE, card_mono F hF] at hu
  have h4 := card_mono2_le E F hEF
  have hle := card_le_univ (univ.filter (Mono E) ∪ univ.filter (Mono F))
  rw [Fintype.card_fun, Fintype.card_bool] at hcard hle
  omega

end Count

/-! ### Three faces of the cube -/

variable {n : ℕ}

def vtx (n : ℕ) (a b c : Bool) : Fin n → Bool := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else false

lemma vtx_inj (hn : 3 ≤ n) {a b c a' b' c' : Bool} (h : vtx n a b c = vtx n a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2, by omega⟩
  simp [vtx] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

def face (f : Bool → Bool → Fin n → Bool) : Finset (Fin n → Bool) :=
  (univ : Finset (Bool × Bool)).image (fun p => f p.1 p.2)

lemma mem_face (f : Bool → Bool → Fin n → Bool) (y : Fin n → Bool) :
    y ∈ face f ↔ ∃ a b, y = f a b := by
  simp only [face, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl⟩

lemma card_face (f : Bool → Bool → Fin n → Bool) (hf : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') :
    #(face f) = 4 := by
  unfold face
  rw [card_image_of_injective]
  · rfl
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := hf a b a' b' h
    rw [h1, h2]

lemma coplanar_of (S : Finset (Fin n → Bool)) (j k : Fin n) (hjk : j ≠ k) (x0 : Fin n → Bool)
    (h : ∀ x ∈ S, ∀ i, i ≠ j → i ≠ k → x i = x0 i) : IsCoplanar n S := by
  refine ⟨fun i => if i = j ∨ i = k then 0 else cubeEmbed x0 i, Pi.single j 1, Pi.single k 1,
    fun x hx => ⟨cubeEmbed x j, cubeEmbed x k, ?_⟩⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_apply, hjk]
  · by_cases hik : i = k
    · subst hik
      simp [Pi.single_apply, hij]
    · simp [Pi.single_apply, hij, hik, cubeEmbed, h x hx i hij hik]

def K1 (n : ℕ) : Finset (Fin n → Bool) := face (fun a b => vtx n a b false)
def K2 (n : ℕ) : Finset (Fin n → Bool) := face (fun a b => vtx n a b true)
def K3 (n : ℕ) : Finset (Fin n → Bool) := face (fun b c => vtx n false b c)

lemma card_K1 (hn : 3 ≤ n) : #(K1 n) = 4 :=
  card_face _ fun _ _ _ _ h => ⟨(vtx_inj hn h).1, (vtx_inj hn h).2.1⟩
lemma card_K2 (hn : 3 ≤ n) : #(K2 n) = 4 :=
  card_face _ fun _ _ _ _ h => ⟨(vtx_inj hn h).1, (vtx_inj hn h).2.1⟩
lemma card_K3 (hn : 3 ≤ n) : #(K3 n) = 4 :=
  card_face _ fun _ _ _ _ h => ⟨(vtx_inj hn h).2.1, (vtx_inj hn h).2.2⟩

lemma ne01 (hn : 3 ≤ n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
lemma ne12 (hn : 3 ≤ n) : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp

lemma cop_K1 (hn : 3 ≤ n) : IsCoplanar n (K1 n) := by
  refine coplanar_of _ _ _ (ne01 hn) (vtx n false false false) fun x hx i hi hj => ?_
  obtain ⟨a, b, rfl⟩ := (mem_face _ x).mp hx
  have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have h1 : i.val ≠ 1 := fun h => hj (Fin.ext h)
  simp [vtx, h0, h1]

lemma cop_K2 (hn : 3 ≤ n) : IsCoplanar n (K2 n) := by
  refine coplanar_of _ _ _ (ne01 hn) (vtx n false false true) fun x hx i hi hj => ?_
  obtain ⟨a, b, rfl⟩ := (mem_face _ x).mp hx
  have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have h1 : i.val ≠ 1 := fun h => hj (Fin.ext h)
  simp [vtx, h0, h1]

lemma cop_K3 (hn : 3 ≤ n) : IsCoplanar n (K3 n) := by
  refine coplanar_of _ _ _ (ne12 hn) (vtx n false false false) fun x hx i hi hj => ?_
  obtain ⟨b, c, rfl⟩ := (mem_face _ x).mp hx
  have h1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
  have h2 : i.val ≠ 2 := fun h => hj (Fin.ext h)
  simp [vtx, h1, h2]

/-! ### Edge sets -/

/-- The edges inside a vertex set. -/
def E (S : Finset (Fin n → Bool)) : Finset (Edge n) := univ.filter (fun e : Edge n => e.val ⊆ S)

lemma card_E (S : Finset (Fin n → Bool)) (hS : #S = 4) : #(E S) = 6 := by
  have : (E S).map ⟨Subtype.val, Subtype.val_injective⟩ = S.powersetCard 2 := by
    ext x
    simp only [E, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
      mem_powersetCard]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨he, e.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map, this, card_powersetCard, hS]
  rfl

lemma disj_E12 (hn : 3 ≤ n) : Disjoint (E (K1 n)) (E (K2 n)) := by
  unfold E
  rw [disjoint_filter]
  intro e _ h1 h2
  obtain ⟨y, hy⟩ : (e.val).Nonempty := Finset.card_pos.mp (by rw [e.2]; omega)
  obtain ⟨a, b, rfl⟩ := (mem_face _ y).mp (h1 hy)
  obtain ⟨a', b', h⟩ := (mem_face _ _).mp (h2 hy)
  exact absurd (vtx_inj hn h).2.2 (by simp)

def mkEdge (x y : Fin n → Bool) (h : x ≠ y) : Edge n := ⟨{x, y}, Finset.card_pair h⟩

lemma vne (hn : 3 ≤ n) {a b c a' b' c' : Bool} (h : ¬ (a = a' ∧ b = b' ∧ c = c')) :
    vtx n a b c ≠ vtx n a' b' c' := fun e => h (vtx_inj hn e)

lemma mkEdge_mem (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) (h : x ≠ y) (hx : x ∈ S)
    (hy : y ∈ S) : mkEdge x y h ∈ E S := by
  simp only [E, mem_filter, mem_univ, true_and, mkEdge]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hx, hy⟩

lemma mem_K1 (a b : Bool) : vtx n a b false ∈ K1 n := (mem_face _ _).mpr ⟨a, b, rfl⟩
lemma mem_K2 (a b : Bool) : vtx n a b true ∈ K2 n := (mem_face _ _).mpr ⟨a, b, rfl⟩
lemma mem_K3 (b c : Bool) : vtx n false b c ∈ K3 n := (mem_face _ _).mpr ⟨b, c, rfl⟩

lemma not_mem_K3 (hn : 3 ≤ n) (b c : Bool) : vtx n true b c ∉ K3 n := by
  intro h
  obtain ⟨b', c', h'⟩ := (mem_face _ _).mp h
  exact absurd (vtx_inj hn h').1 (by simp)

/-- Colour an edge `true` iff it lies in the face `K₃`. -/
def c0 (n : ℕ) (e : Edge n) : Bool := decide (e.val ⊆ K3 n)

lemma c0_true (x y : Fin n → Bool) (h : x ≠ y) (hx : x ∈ K3 n)
    (hy : y ∈ K3 n) : c0 n (mkEdge x y h) = true := by
  show decide ({x, y} ⊆ K3 n) = true
  rw [decide_eq_true_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hx, hy⟩

lemma c0_false (x y : Fin n → Bool) (h : x ≠ y) (hx : x ∉ K3 n) :
    c0 n (mkEdge x y h) = false := by
  show decide ({x, y} ⊆ K3 n) = false
  rw [decide_eq_false_iff_not]
  intro hs
  exact hx (hs (Finset.mem_insert_self _ _))

lemma c0_nonmono1 (hn : 3 ≤ n) : ¬ Mono (E (K1 n)) (c0 n) := by
  rintro ⟨b, hb⟩
  have h1 := hb _ (mkEdge_mem _ _ _ (vne hn (a := false) (b := false) (c := false) (a' := false)
    (b' := true) (c' := false) (by simp)) (mem_K1 false false) (mem_K1 false true))
  have h2 := hb _ (mkEdge_mem _ _ _ (vne hn (a := true) (b := false) (c := false) (a' := true)
    (b' := true) (c' := false) (by simp)) (mem_K1 true false) (mem_K1 true true))
  rw [c0_true _ _ _ (mem_K3 false false) (mem_K3 true false)] at h1
  rw [c0_false _ _ _ (not_mem_K3 hn false false)] at h2
  rw [← h1] at h2
  exact absurd h2 (by simp)

lemma c0_nonmono2 (hn : 3 ≤ n) : ¬ Mono (E (K2 n)) (c0 n) := by
  rintro ⟨b, hb⟩
  have h1 := hb _ (mkEdge_mem _ _ _ (vne hn (a := false) (b := false) (c := true) (a' := false)
    (b' := true) (c' := true) (by simp)) (mem_K2 false false) (mem_K2 false true))
  have h2 := hb _ (mkEdge_mem _ _ _ (vne hn (a := true) (b := false) (c := true) (a' := true)
    (b' := true) (c' := true) (by simp)) (mem_K2 true false) (mem_K2 true true))
  rw [c0_true _ _ _ (mem_K3 false true) (mem_K3 true true)] at h1
  rw [c0_false _ _ _ (not_mem_K3 hn false true)] at h2
  rw [← h1] at h2
  exact absurd h2 (by simp)

lemma mono_of (S : Finset (Fin n → Bool)) (c : Edge n → Bool) (hS : #S = 4) (hc : IsCoplanar n S)
    (hm : Mono (E S) c) : IsMonoPlanarK4 n c S := by
  obtain ⟨b, hb⟩ := hm
  exact ⟨hS, hc, b, fun e he => hb e (by simp [E, he])⟩

/-! ### The bound -/

theorem result : type_of% @OMA.S_oeis_a324018.main := by
  intro n hn
  have hcard : Fintype.card (Edge n) = (2 ^ n).choose 2 := by
    rw [Fintype.card_finset_len, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hN : 28 ≤ (2 ^ n).choose 2 := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact le_trans (by decide : 28 ≤ (2 ^ 3).choose 2) (Nat.choose_le_choose 2 this)
  have hE1 : (E (K1 n)).Nonempty := Finset.card_pos.mp (by rw [card_E _ (card_K1 hn)]; norm_num)
  have hE2 : (E (K2 n)).Nonempty := Finset.card_pos.mp (by rw [card_E _ (card_K2 hn)]; norm_num)
  have key := card_nonmono (E (K1 n)) (E (K2 n)) (disj_E12 hn) hE1 hE2
  rw [card_E _ (card_K1 hn), card_E _ (card_K2 hn), hcard] at key
  have hsub : univ.filter (fun c : Edge n → Bool => ∀ S, ¬ IsMonoPlanarK4 n c S) ⊂
      univ.filter (fun c => ¬ Mono (E (K1 n)) c ∧ ¬ Mono (E (K2 n)) c) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c0 n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨c0_nonmono1 hn, c0_nonmono2 hn⟩
      · simp only [mem_filter, mem_univ, true_and, not_forall, not_not]
        refine ⟨K3 n, mono_of _ _ (card_K3 hn) (cop_K3 hn) ⟨true, fun e he => ?_⟩⟩
        simp only [E, mem_filter, mem_univ, true_and] at he
        simp [c0, he]
    · rw [Finset.subset_iff]
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact ⟨fun hm => hc _ (mono_of _ _ (card_K1 hn) (cop_K1 hn) hm),
        fun hm => hc _ (mono_of _ _ (card_K2 hn) (cop_K2 hn) hm)⟩
  have hlt := card_lt_card hsub
  unfold a324018
  obtain ⟨K, hK⟩ : ∃ K, (2 ^ n).choose 2 = K + 12 := ⟨(2 ^ n).choose 2 - 12, by omega⟩
  rw [hK] at key ⊢
  have e6 : 2 ^ (K + 12 - 6) = 64 * 2 ^ K := by
    rw [show K + 12 - 6 = K + 6 by omega, pow_add]; ring
  have e12 : 2 ^ (K + 12 - (6 + 6)) = 2 ^ K := by rw [show K + 12 - (6 + 6) = K by omega]
  have e0 : 2 ^ (K + 12) = 4096 * 2 ^ K := by rw [pow_add]; ring
  have e5 : 2 ^ (K + 12 - 5) = 128 * 2 ^ K := by
    rw [show K + 12 - 5 = K + 7 by omega, pow_add]; ring
  have e10 : 2 ^ (K + 12 - 10) = 4 * 2 ^ K := by
    rw [show K + 12 - 10 = K + 2 by omega, pow_add]; ring
  rw [e6, e12, e0] at key
  rw [e5, e10]
  omega

end OMA.P_a324018

theorem OMA.solution : type_of% @OMA.S_oeis_a324018.main := OMA.P_a324018.result
