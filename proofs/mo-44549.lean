import OMAStatements.S_mo_44549
import Mathlib

open Polynomial

private theorem cs_aux (t : Multiset ℝ) :
    (t.sum) ^ 2 ≤ (Multiset.card t : ℝ) * (t.map (fun z => z ^ 2)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons z u ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Nat.cast_add, Nat.cast_one]
    have hV : 0 ≤ (u.map (fun z => z ^ 2)).sum :=
      Multiset.sum_nonneg (fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; positivity)
    have hk : (0:ℝ) ≤ Multiset.card u := by positivity
    set U := u.sum
    set V := (u.map (fun z => z ^ 2)).sum
    set k : ℝ := (Multiset.card u : ℝ)
    rcases hk.lt_or_eq with hk0 | hk0
    · have h1 : 0 ≤ k * (k * z ^ 2 - 2 * z * U + V) := by nlinarith [sq_nonneg (k * z - U)]
      have h2 : 0 ≤ k * z ^ 2 - 2 * z * U + V := nonneg_of_mul_nonneg_right (by linarith) hk0
      nlinarith
    · rw [← hk0] at ih ⊢
      have hU : U = 0 := by nlinarith [sq_nonneg U]
      rw [hU]; nlinarith

private theorem esymm_two (s : Multiset ℝ) :
    s.sum ^ 2 = (s.map (fun z => z ^ 2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_eq_empty (n := 2) (s := (0 : Multiset ℝ)) (by simp)]
  | cons a s ih =>
    have h2 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.esymm 1 := by
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.prod_cons, Multiset.sum_map_mul_left]
    have h1 : s.esymm 1 = s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [h2, h1, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    nlinarith [ih]

private theorem samuelson (s : Multiset ℝ) (y : ℝ) (hy : y ∈ s) :
    ((Multiset.card s : ℝ) * y - s.sum) ^ 2 ≤
      ((Multiset.card s : ℝ) - 1) * ((Multiset.card s : ℝ) * (s.map (fun z => z ^ 2)).sum - s.sum ^ 2) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hcs := cs_aux t
  simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Nat.cast_add, Nat.cast_one]
  set T := t.sum
  set Q := (t.map (fun z => z ^ 2)).sum
  set m : ℝ := (Multiset.card t : ℝ)
  have hm : (0:ℝ) ≤ m := by positivity
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m + 1) (by linarith : (0:ℝ) ≤ m * Q - T ^ 2)]

private theorem mainX (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X]) (hmon : p.Monic) (hdeg : p.natDegree = n)
    (hcard : p.roots.card = n) (x : ℝ) (hx : x ∈ p.roots) :
        -p.coeff (n - 1) / n - (n - 1) / n *
            Real.sqrt (p.coeff (n - 1) ^ 2 - 2 * n / (n - 1) * p.coeff (n - 2)) ≤ x ∧
        x ≤ -p.coeff (n - 1) / n + (n - 1) / n *
            Real.sqrt (p.coeff (n - 1) ^ 2 - 2 * n / (n - 1) * p.coeff (n - 2)) := by
  have hp : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  set s := p.roots with hs
  have ha : p.coeff (n - 1) = -s.sum := by
    rw [← hp, Multiset.prod_X_sub_C_coeff s (by omega)]
    rw [hcard, show n - (n - 1) = 1 by omega]
    simp [Multiset.esymm, Multiset.powersetCard_one]
  have hb : p.coeff (n - 2) = s.esymm 2 := by
    rw [← hp, Multiset.prod_X_sub_C_coeff s (by omega)]
    rw [hcard, show n - (n - 2) = 2 by omega]
    simp
  have hsam := samuelson s x hx
  rw [hcard] at hsam
  have he := esymm_two s
  rw [ha, hb]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  set S := s.sum
  set Q := (s.map (fun z => z ^ 2)).sum
  set e := s.esymm 2
  have hpos : (0:ℝ) < n - 1 := by linarith
  have key : (-S) ^ 2 - 2 * n / (n - 1) * e = (n * Q - S ^ 2) / (n - 1) := by
    rw [eq_div_iff hpos.ne']
    have h3 : 2 * (n:ℝ) / (n - 1) * e * (n - 1) = 2 * n * e := by field_simp
    linear_combination (n:ℝ) * he - h3
  rw [key]
  have hnn : (0:ℝ) ≤ n * Q - S ^ 2 := by
    nlinarith [sq_nonneg ((n:ℝ) * x - S)]
  have hsq : Real.sqrt ((n * Q - S ^ 2) / (n - 1)) * (n - 1) = Real.sqrt ((n - 1) * (n * Q - S ^ 2)) := by
    rw [show (n - 1) * (n * Q - S ^ 2) = ((n * Q - S ^ 2) / (n - 1)) * ((n - 1) ^ 2) by field_simp]
    rw [Real.sqrt_mul (div_nonneg hnn hpos.le), Real.sqrt_sq hpos.le]
  have habs : |(n:ℝ) * x - S| ≤ Real.sqrt ((n - 1) * (n * Q - S ^ 2)) :=
    Real.abs_le_sqrt hsam
  rw [abs_le] at habs
  have hn0 : (0:ℝ) < n := by linarith
  set R := Real.sqrt ((n * Q - S ^ 2) / (n - 1))
  have hR : (n - 1) / n * R = R * (n - 1) / n := by ring
  rw [hR]
  constructor
  · rw [div_sub_div_same, div_le_iff₀ hn0]
    nlinarith [hsq]
  · rw [← add_div, le_div_iff₀ hn0]
    nlinarith [hsq]

theorem OMA.solution : type_of% @OMA.S_mo_44549.main := by
  intro n hn p hmon hdeg hcard x hx
  exact mainX n hn p hmon hdeg hcard x hx
