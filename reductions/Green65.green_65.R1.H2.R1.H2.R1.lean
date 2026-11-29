import OMAReductions.R_Green65_green_65_R1_H2_R1
/-! Port of openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (OAI.Combinatorics.SquareDifference, Apache-2.0), adapted to the pinned Mathlib. -/
namespace OMA.R_Green65_green_65_R1_H2_R1_H2_R1
open Filter Finset
def H1 : Prop :=
  let H := 24; let T := 80
  let V := Fin (2*T+1) → Equiv.Perm (Fin H)
  let M (k:ℕ):(q:ℕ) → [NeZero q] → ((V → ZMod q) → ℝ) → ℝ := fun q _ G =>
      ∑ S ∈ (univ:Finset (Fin (2*T+1))).powerset, let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
      if S.card ≤ T+1 ∧ k ≤ S.card then (q:ℝ)^(-(S.card:ℝ)/16) *
        univ.expect fun Y:E → ZMod q => univ.expect fun i:V → Fin ((H.factorial/2)^S.card) =>
        (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
            T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
          (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
        Real.exp (1/2 * ∑ v, ∑ w, (∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
            if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
          if i v = i w then 1 else 0) *
        G fun v => Y (fun b => v b.1, i v)
      else 0
  let U (P N:ℕ) (X:ℝ) : Prop :=
    ∀ B:Finset ℕ,
    (Icc P N).filter Nat.Prime ⊆ B → ∀ (hb : ∀ q ∈ B, P ≤ q ∧ q.Prime),
    (∀ q∈B, ∀ [NeZero q], (M 0 q fun _ => 1)⁻¹ * M (T+1) q (fun _ => 1) ≤ 1/(q:ℝ)^4) → ∀ A:Finset ℕ, A⊆range N → (∀ x ∈ A, ∀ y ∈ A, ∀ m : ℕ, 1 ≤ m → y ≠ x + m^2) →
    let J := ↥B
    letI:∀ j:J,NeZero j.1 := fun j => ⟨(hb j j.2).2.ne_zero⟩
    let g:(∀ j:J, ZMod j.1) → ℝ := fun x => ∑ U ∈ univ.filter (fun U:Finset J => ∏ j ∈ U, j.1 ≤ ⌊(N:ℝ)^(1/100000:ℝ)⌋₊),
        (N:ℝ)⁻¹ * ∑ n ∈ range N, (if n ∈ A then 1 else 0) * ∏ j ∈ U, ((if x j - n = 0 then (j.1:ℝ) else 0) - 1)
    (∑ z: ∀ j:J, V → ZMod j.1, (∏ j, (M 0 j.1 fun _ => 1)⁻¹ * M 0 j.1 fun y => if y = z j then 1 else 0) * ∏ v, g fun j => z j v) ≤ X
  ∀ᶠ P:ℕ in atTop, ∀ t:ℕ, ∃ K:ℝ, ∀ n:ℕ, 1≤n → n≤t → U P n K
def H2 : Prop :=
  let H := 24; let T := 80
  let V := Fin (2*T+1) → Equiv.Perm (Fin H)
  let M (k:ℕ):(q:ℕ) → [NeZero q] → ((V → ZMod q) → ℝ) → ℝ := fun q _ G =>
      ∑ S ∈ (univ:Finset (Fin (2*T+1))).powerset, let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
      if S.card ≤ T+1 ∧ k ≤ S.card then (q:ℝ)^(-(S.card:ℝ)/16) *
        univ.expect fun Y:E → ZMod q => univ.expect fun i:V → Fin ((H.factorial/2)^S.card) =>
        (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
            T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
          (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
        Real.exp (1/2 * ∑ v, ∑ w, (∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
            if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
          if i v = i w then 1 else 0) *
        G fun v => Y (fun b => v b.1, i v)
      else 0
  let U (P N:ℕ) (X:ℝ) : Prop :=
    ∀ B:Finset ℕ,
    (Icc P N).filter Nat.Prime ⊆ B → ∀ (hb : ∀ q ∈ B, P ≤ q ∧ q.Prime),
    (∀ q∈B, ∀ [NeZero q], (M 0 q fun _ => 1)⁻¹ * M (T+1) q (fun _ => 1) ≤ 1/(q:ℝ)^4) → ∀ A:Finset ℕ, A⊆range N → (∀ x ∈ A, ∀ y ∈ A, ∀ m : ℕ, 1 ≤ m → y ≠ x + m^2) →
    let J := ↥B
    letI:∀ j:J,NeZero j.1 := fun j => ⟨(hb j j.2).2.ne_zero⟩
    let g:(∀ j:J, ZMod j.1) → ℝ := fun x => ∑ U ∈ univ.filter (fun U:Finset J => ∏ j ∈ U, j.1 ≤ ⌊(N:ℝ)^(1/100000:ℝ)⌋₊),
        (N:ℝ)⁻¹ * ∑ n ∈ range N, (if n ∈ A then 1 else 0) * ∏ j ∈ U, ((if x j - n = 0 then (j.1:ℝ) else 0) - 1)
    (∑ z: ∀ j:J, V → ZMod j.1, (∏ j, (M 0 j.1 fun _ => 1)⁻¹ * M 0 j.1 fun y => if y = z j then 1 else 0) * ∏ v, g fun j => z j v) ≤ X
  ∀ᶠ P:ℕ in atTop, ∃ a:ℝ, 0<a ∧ ∀ᶠ N:ℕ in atTop, ∀ D:ℝ, 1≤D → (∀ n:ℕ, 1≤n → n<N → U P n (D*(n:ℝ)^(-a))) → U P N (D*(N:ℝ)^(-a))
theorem main : H1 → H2 → OMA.R_Green65_green_65_R1_H2_R1.H2 := by
  intro hbase hstep
  filter_upwards [hbase,hstep] with P hb hs
  obtain ⟨a,ha,hs⟩ := hs
  obtain ⟨t,ht⟩ := eventually_atTop.mp hs
  obtain ⟨K,hK⟩ := hb t
  let D := max 1 (max K 0 * (t:ℝ)^a)
  have hD : 1≤D := le_max_left ..
  refine ⟨a,D,ha,hD,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hn : N≤t
    · intro B hc hp hm A hA hf
      apply (hK N hN hn B hc hp hm A hA hf).trans
      have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)]
      apply le_trans _ (le_max_right 1 _)
      exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow hn0.le (by exact_mod_cast hn) ha.le) (Real.rpow_nonneg hn0.le _) (le_max_right ..)
    · exact ht N (by omega) D hD (fun n hn hlt => ih n hlt hn)
end OMA.R_Green65_green_65_R1_H2_R1_H2_R1
