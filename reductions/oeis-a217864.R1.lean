import OMAStatements.S_oeis_a217864

/-!
# Prime counts on Perry's logarithmic mesh

Unbounded clusters of bounded width follow from Maynard's small prime gaps theorem.
The recurring empty prime intervals are a fixed-constant consequence of Westzynthius.
This file compares the inclusive rounded mesh with those two classical prime results.
-/

namespace Perry
open Real
private noncomputable def B (n : ℕ) := ⌊(n:ℝ)*log n⌋₊
private def primes (u v : ℕ) := (Finset.Icc u v).filter Nat.Prime

theorem source (j : ℕ) : OMA.S_oeis_a217864.a j = (primes (B j) (B (j+1))).card := by
  simp [OMA.S_oeis_a217864.a, primes, B]

theorem le_B {n : ℕ} (hn : 3 ≤ n) : n ≤ B n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ log (n:ℝ) := (le_log_iff_exp_le (by linarith)).2
    (by linarith [Real.exp_one_lt_d9])
  apply Nat.le_floor
  nlinarith

theorem step {n : ℕ} (hn : 0<n) :
    log n - 1 < (B (n+1) : ℝ) - B n ∧
    (B (n+1) : ℝ) - B n < log (n+1:ℝ) + 2 := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hlog := Real.log_le_log hp (show (n:ℝ)≤n+1 by linarith)
  have hr := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (ne_of_gt hp)] at hr
  have hd := (le_div_iff₀ hp).mp (by linarith : log ((n:ℝ)+1)-log n+1 ≤ ((n:ℝ)+1)/n)
  have hu := Nat.lt_floor_add_one ((n:ℝ)*log n)
  have hv := Nat.lt_floor_add_one (((n:ℝ)+1)*log ((n:ℝ)+1))
  have hw := Nat.floor_le (mul_nonneg hp.le (Real.log_natCast_nonneg n))
  have hx := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ n+1 by positivity)
    (Real.log_nonneg (show (1:ℝ)≤n+1 by linarith)))
  unfold B
  push_cast
  constructor
  · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hlog)]
  · nlinarith

theorem bracket {K x : ℕ} (hk : 3≤K) (hx : B K≤x) :
    ∃ j, K≤j ∧ j≤x ∧ B j≤x ∧ x<B (j+1) := by
  classical
  have hex : ∃ t, x<B (K+t) :=
    ⟨x+1, lt_of_lt_of_le (by omega) (le_B (by omega))⟩
  have hs := Nat.find_spec hex
  generalize he : Nat.find hex = t at hs
  cases t with
  | zero => simp at hs; omega
  | succ t =>
    have hm := Nat.find_min hex (m:=t) (by omega)
    refine ⟨K+t, by omega, ?_, by omega, ?_⟩
    · have := le_B (n:=K+t) (by omega)
      omega
    · simpa only [Nat.add_assoc] using hs

theorem large_mesh (h : ∀ k : ℕ, ∃ L : ℕ, ∀ T : ℕ, ∃ x ≥ T, k ≤ (primes x (x+L)).card)
    (k : ℕ) : ∃ n, 1≤n ∧ k<OMA.S_oeis_a217864.a n := by
  obtain ⟨L,hL⟩ := h (2*k+1)
  obtain ⟨t,ht⟩ := exists_nat_ge (Real.exp ((L:ℝ)+2))
  let K := t+3
  obtain ⟨x,hx,hs⟩ := hL (B K)
  obtain ⟨j,hj,_,hlo,hhi⟩ := bracket (K:=K) (by dsimp [K]; omega) hx
  have hj' : (t:ℝ) ≤ j+1 := by exact_mod_cast (show t ≤ j+1 by dsimp [K] at hj; omega)
  have hlog := (Real.le_log_iff_exp_le (show 0 < (j:ℝ)+1 by positivity)).2 (ht.trans hj')
  have hw := (step (n:=j+1) (by omega)).1
  push_cast at hw
  have hw' : B (j+1)+L ≤ B (j+1+1) := by
    exact_mod_cast (show (B (j+1):ℝ)+L ≤ B (j+1+1) by linarith)
  have hsub : primes x (x+L) ⊆ primes (B j) (B (j+1)) ∪ primes (B (j+1)) (B (j+1+1)) := by
    intro p hp
    simp only [primes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hp ⊢
    by_cases hc : p≤B (j+1)
    · exact Or.inl ⟨⟨by omega,hc⟩,hp.2⟩
    · exact Or.inr ⟨⟨by omega,by omega⟩,hp.2⟩
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [←source, ←source] at hh
  by_cases hc : k<OMA.S_oeis_a217864.a j
  · exact ⟨j,by omega,hc⟩
  · exact ⟨j+1,by omega,by omega⟩

theorem empty_mesh (h : ∀ T : ℕ, ∃ x ≥ T, ∀ p ∈ Finset.Icc x
    (x + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10), ¬Nat.Prime p)
    (N : ℕ) : ∃ n, N≤n ∧ 1≤n ∧ OMA.S_oeis_a217864.a n=0 := by
  obtain ⟨x,hx,hs⟩ := h (B (N+3))
  obtain ⟨j,hj,hjx,hlo,hhi⟩ := bracket (K:=N+3) (by omega) hx
  have u := (step (n:=j) (by omega)).2
  have v := (step (n:=j+1) (by omega)).2
  push_cast at v
  have hjx' : (j:ℝ)≤x := by exact_mod_cast hjx
  have w := Real.log_le_log (show 0<(j:ℝ)+1 by positivity) (show (j:ℝ)+1≤x+4 by linarith)
  have z := Real.log_le_log (show 0<(j:ℝ)+1+1 by positivity) (show (j:ℝ)+1+1≤x+4 by linarith)
  have c := Nat.le_ceil (Real.log ((x:ℝ)+4))
  have hbound : B (j+1+1) ≤ B j + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10 := by
    exact_mod_cast (show (B (j+1+1):ℝ) ≤ B j + 4*(⌈Real.log ((x:ℝ)+4)⌉₊:ℝ) + 10 by linarith)
  refine ⟨j+1,by omega,by omega,?_⟩
  rw [source, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simp only [primes,Finset.mem_filter,Finset.mem_Icc] at hp
  exact hs p (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hp.2
end Perry

namespace OMA.R_oeis_a217864_R1

/-- Maynard's bounded-diameter prime clusters for each multiplicity. -/
def H1 : Prop := ∀ k : ℕ, ∃ L : ℕ, ∀ T : ℕ, ∃ x ≥ T,
  k ≤ ((Finset.Icc x (x+L)).filter Nat.Prime).card

/-- A fixed multiple of the logarithm fits into arbitrarily late prime gaps. -/
def H2 : Prop := ∀ T : ℕ, ∃ x ≥ T, ∀ p ∈ Finset.Icc x
    (x + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10), ¬Nat.Prime p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217864.main := by
  intro h₁ h₂
  exact ⟨Perry.large_mesh h₁, Perry.empty_mesh h₂⟩

end OMA.R_oeis_a217864_R1
