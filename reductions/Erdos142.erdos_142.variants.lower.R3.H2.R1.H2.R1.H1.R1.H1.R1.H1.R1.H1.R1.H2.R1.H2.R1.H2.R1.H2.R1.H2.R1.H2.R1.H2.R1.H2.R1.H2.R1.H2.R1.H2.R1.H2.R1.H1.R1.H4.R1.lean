import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The degree step of the cyclic inverse theorem, split by the size of the modulus as in the proof of
exists_cyclicNativeInverse_step in openai/math (Apache-2.0), revision 3344da59991e,
lean/OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean. H1 is the small-modulus case for every degree
(OAI: exists_native_cyclic_small_modulus_correlation); H2 is the large-modulus step
(OAI: exists_mixed_primitive_correlation_large_modulus). The scalar chart class and the form of the statements are
those of the parent reduction by Thomas Fredrickson with Codex; the proof of main follows his reduction H3.R1 of the
same parent. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ (s : ℕ) (n : ℕ+) (p : ℝ), 1 ≤ s → 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := s+1
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s 150 g ∧ exp (-p)^(2^d:ℕ) ≤ 32*(n:ℝ)*‖𝔼 x, f x*star (g x)‖

def H2 : Prop :=
 let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
 (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
 (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
 ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let V (s : ℕ) (c : Prop) := ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let d := s+1
 let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 (c → exp y ≤ (n:ℝ)) → exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖
 (∀ (n : ℕ+) (A S L M : Finset (ZMod n)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q > (0:ℕ), ∀ e > (0:ℝ), let m := ⌈1+log (max 1 ((#M:ℝ)/#L))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod n)) (f : ZMod n → ℝ) x => (∑ b ∈ B, f (x-b))/#B
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (#A:ℝ)^k/2*#S/#(A+S)^k ≤ #T ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) → (∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w i := (R i:ℤ)
 let D := Finset.Icc (-w) w
 InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1)) → (∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S) → ∀ d : ℕ, V (d+2) False → V (d+3) True

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro small large
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4
  intro A V almost kernel energy d hV
  have hV' : ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      let D := (d+2)+1
      let m := 𝔼 h : Fin D → ZMod n, 𝔼 x, ∏ v : Fin D → Bool,
        let z := f (x+∑ i, if v i then h i else 0)
        if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
      let y := (p+k)^k
      (False → exp y ≤ (n:ℝ)) → exp (-p)^(2^D:ℕ) ≤ m.re → ∃ g, A n (d+2) y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖ := by
    obtain ⟨k,hk,h⟩ := hV
    exact ⟨k,hk,fun n p hp f hf _ mass => h n p hp f hf mass⟩
  obtain ⟨k,hk,useLarge⟩ := large almost kernel energy d hV'
  refine ⟨k+2^(d+4)+150,le_add_right (le_add_right hk),?_⟩
  intro n p hp f hunit D m y mass
  let q := (p+k)^k
  let E : ℕ := 2^(d+4)
  let x := p+((k+2^(d+4)+150 : ℕ):ℝ)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hE0 : (0:ℝ) ≤ (E:ℝ) := Nat.cast_nonneg _
  have hxe : x = p+k+E+150 := by dsimp [x,E]; push_cast; ring
  have hx1 : 1 ≤ x := by rw [hxe]; linarith
  have hpk : 0 ≤ p+k := by linarith
  have hq0 : 0 ≤ q := pow_nonneg hpk _
  have hq : q ≤ x^k := pow_le_pow_left₀ hpk (by rw [hxe]; linarith) _
  have hxk1 : 1 ≤ x^k := one_le_pow₀ hx1
  have hy : y = x^(k+2^(d+4)+150) := rfl
  have hstep : x^k*x ≤ y := by
    rw [hy, ← pow_succ]
    exact pow_le_pow_right₀ hx1 (by generalize 2^(d+4) = e; omega)
  have hb : q+(E:ℝ)*p+150 ≤ y := by
    have h1 : (E:ℝ)*p+150 ≤ x*(x-1) := by
      rw [hxe]
      nlinarith [mul_nonneg hE0 (by linarith : (0:ℝ) ≤ p), mul_nonneg hE0 hE0, mul_nonneg hE0 (by linarith : (0:ℝ) ≤ (k:ℝ))]
    have h2 : x*(x-1) ≤ x^k*(x-1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      calc x = x^1 := (pow_one x).symm
        _ ≤ x^k := pow_le_pow_right₀ hx1 (by omega)
    nlinarith
  by_cases hn : exp q ≤ (n:ℝ)
  · obtain ⟨g,⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩,score⟩ :=
      useLarge n p hp f hunit (fun _ => hn) mass
    exact ⟨g,⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost.trans (by nlinarith [mul_nonneg hE0 (by linarith : (0:ℝ) ≤ p)]),val⟩,
      (exp_le_exp.mpr (by change -y ≤ -q; nlinarith [mul_nonneg hE0 (by linarith : (0:ℝ) ≤ p)])).trans score⟩
  obtain ⟨g,⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩,score⟩ :=
    small (d+3) n p (by omega) hp f hunit mass
  refine ⟨g,⟨dd,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost.trans (by nlinarith [mul_nonneg hE0 (by linarith : (0:ℝ) ≤ p)]),val⟩,?_⟩
  let v := ‖𝔼 x, f x*star (g x)‖
  have hv : 0 ≤ v := norm_nonneg _
  have coef : 32*(n:ℝ) ≤ exp (150+q) := by
    rw [exp_add]
    apply mul_le_mul (by linarith [add_one_le_exp (150:ℝ)]) (not_le.mp hn).le (by positivity) (exp_nonneg _)
  have hpow : exp (-((E:ℝ)*p)) = exp (-p)^(2^((d+3)+1):ℕ) := by
    rw [← exp_nat_mul]
    congr 1
    dsimp [E]
    push_cast
    ring
  have hs : exp (-((E:ℝ)*p)) ≤ exp (150+q)*v := by
    rw [hpow]
    exact score.trans (mul_le_mul_of_nonneg_right coef hv)
  calc
    exp (-y) ≤ exp (-((E:ℝ)*p)-(150+q)) := exp_le_exp.mpr (by linarith only [hb])
    _ = _ := exp_sub _ _
    _ ≤ v := (div_le_iff₀ (exp_pos _)).2 ((hs.trans_eq (mul_comm _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
