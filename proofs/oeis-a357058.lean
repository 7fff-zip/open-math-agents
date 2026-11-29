import OMAStatements.S_oeis_a357058

open Finset OMA.S_oeis_a357058
namespace OMA.P_oeis_a357058

lemma alternating_iff (n : ℕ) (i j : Fin 4) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 8 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ univ).filter (fun p => p.1<p.2) := by
    ext c
    simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
    by_cases h : c.2.1 < c.2.2
    · simp [h, alternating_iff n c.1.1 c.1.2 c.2.1 c.2.2 h, and_comm]
    · simp [h]
  rw [he, card_product, card_product_filter_lt]
  have hc : ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1=p.2 ∨ p.1=p.2+1).card = 8 := by decide
  simp [hc]

lemma choose_two_rat (m : ℕ) : (m.choose 2 : ℚ) = (m:ℚ)*((m:ℚ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    rw [ih]
    ring


lemma cuts_card (n : ℕ) (h : simple n) (e : Label n) :
    (cuts n e).card = ((crossPairs n).filter (incident e)).card := by
  apply card_image_iff.mpr
  exact h.mono (filter_subset _ _)

lemma incidences (n : ℕ) :
    (∑ e : Label n, ((crossPairs n).filter (incident e)).card) = 2*(crossPairs n).card := by
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Label n)))
    (t := crossPairs n) (r := fun e c => incident e c)
  change (∑ e : Label n, ((crossPairs n).filter (incident e)).card) =
    ∑ c ∈ crossPairs n, ((univ : Finset (Label n)).filter (fun e => incident e c)).card at hd
  rw [hd]
  have hc : ∀ c ∈ crossPairs n,
      ((univ : Finset (Label n)).filter (fun e => incident e c)).card = 2 := by
    intro c hc
    have hk : c.2.1 < c.2.2 := (mem_filter.mp hc).2.1
    have hn : (c.1.1,c.2.1) ≠ (c.1.2,c.2.2) := by
      intro hh
      exact (ne_of_lt hk) (congrArg Prod.snd hh)
    have he : ((univ : Finset (Label n)).filter (fun e => incident e c)) =
        {(c.1.1,c.2.1), (c.1.2,c.2.2)} := by
      apply Finset.ext
      intro e
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
    simp [he, hn]
  calc
    _ = ∑ c ∈ crossPairs n, 2 := sum_congr rfl hc
    _ = _ := by simp [mul_comm]

lemma edges_count (n : ℕ) (h : simple n) : numEdges n = 8*n^2+4 := by
  simp only [numEdges, cuts_card n h, sum_add_distrib]
  rw [incidences, crossPairs_card]
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  have hh := choose_two_rat n
  have hr : (4 + 4*n + (4*n + 2*(8*n.choose 2)) : ℚ) = 8*(n:ℚ)^2+4 := by
    nlinarith
  exact_mod_cast hr

lemma vertices_count (n : ℕ) (h : simple n) : numVertices n = 4*n^2+4 := by
  have hi : ((crossPairs n).image (intersection n)).card = (crossPairs n).card :=
    card_image_iff.mpr h
  rw [numVertices, hi, crossPairs_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hh := choose_two_rat n
  have hr : (4 + 4*n + 8*n.choose 2 : ℚ) = 4*(n:ℚ)^2+4 := by
    nlinarith
  exact_mod_cast hr

lemma result (n : ℕ) (h : simple n) : a n = 4*n^2+1 := by
  rw [a, edges_count n h, vertices_count n h]
  omega

lemma odd_not_simple (k : ℕ) (hk : 2 ≤ k) : ¬ simple (2*k+1) := by
  let l : Fin (2*k+1) := ⟨k, by omega⟩
  let u : Fin (2*k+1) := ⟨k+1, by omega⟩
  let v : Fin (2*k+1) := ⟨2*k, by omega⟩
  let c : PairIndex (2*k+1) := ((0,0),(u,v))
  let d : PairIndex (2*k+1) := ((1,0),(l,u))
  have huv : u < v := by change k+1 < 2*k; omega
  have hlu : l < u := by change k < k+1; omega
  have hc : c ∈ crossPairs (2*k+1) := by
    simp only [crossPairs, mem_filter, mem_univ, true_and]
    exact ⟨huv, (alternating_iff _ 0 0 u v huv).2 (Or.inl rfl)⟩
  have hd : d ∈ crossPairs (2*k+1) := by
    simp only [crossPairs, mem_filter, mem_univ, true_and]
    exact ⟨hlu, (alternating_iff _ 1 0 l u hlu).2 (Or.inr rfl)⟩
  have hloc : intersection (2*k+1) c = intersection (2*k+1) d := by
    have hq : (2:ℚ) ≤ k := by exact_mod_cast hk
    have h01 : (0:Fin 4)+1=1 := rfl
    have h11 : (1:Fin 4)+1=2 := rfl
    have h21 : (2:Fin 4)+1=3 := rfl
    have h0 : corner 0 = (1,0) := rfl
    have h1 : corner 1 = (0,1) := rfl
    have h2 : corner 2 = (-1,0) := rfl
    have h3 : corner 3 = (0,-1) := rfl
    ext <;>
      norm_num [intersection, position, det, c,d,l,u,v,
        h01,h11,h21,h0,h1,h2,h3] <;>
      (have hd1 : (-4 + 4*(k:ℚ)^2) ≠ 0 := by nlinarith
       have hd2 : (-4 - 8*(k:ℚ) - 4*(k:ℚ)^2) ≠ 0 := by nlinarith
       have hd3 : (-1 + (k:ℚ)^2) ≠ 0 := by nlinarith
       ring_nf at hd1 hd2 ⊢
       field_simp [hd1, hd2, hd3]
       ring)
  have hne : c ≠ d := by
    intro he
    have he' := congrArg (fun x : PairIndex (2*k+1) => x.1.1) he
    norm_num [c,d] at he'
  intro h
  exact hne (h hc hd hloc)

lemma odd_result (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) : ¬ simple n := by
  rcases ho with ⟨k,hk⟩
  have he : n=2*k+1 := by omega
  subst n
  exact odd_not_simple k (by omega)

end OMA.P_oeis_a357058

theorem OMA.solution : type_of% @OMA.S_oeis_a357058.main := by
  exact ⟨OMA.P_oeis_a357058.result, OMA.P_oeis_a357058.odd_result⟩
