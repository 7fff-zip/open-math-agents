import OMAReductions.R_oeis_a227864_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Reduce upper-base failure to a dyadic Pell sequence and coprime norm factors. -/

namespace OMA.R_oeis_a227864_R1_H2_R1

open OMA.S_oeis_a227864

/-- Classify every failure at the lower base x+1, where p=2x+1. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000≤x → (2*x+1).Prime → ¬(2*x^2+1).Prime →
    (∃ j : ℕ, 4≤j ∧ (j%20=0 ∨ j%20=4 ∨ j%20=8) ∧
      let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
      (u^(2^j)).x.toNat.Prime ∧ (u^(2^j)).y.toNat=x) ∨
    ∃ z w : Zsqrtd (-2), z*w=⟨1,(x:ℤ)⟩ ∧ IsPrimePow z.norm.natAbs ∧
      z.norm.natAbs≤w.norm.natAbs ∧ z.norm.natAbs.Coprime w.norm.natAbs

/-- Find a lower witness on the surviving dyadic Pell sequence. -/
def H2 : Prop :=
  ∀ j : ℕ, 4≤j → (j%20=0 ∨ j%20=4 ∨ j%20=8) →
    let u : Pell.Solution₁ 2 := .mk 3 2 (by decide)
    let p := 2*(u^(2^j)).y.toNat+1
    (u^(2^j)).x.toNat.Prime → 2000<p → p.Prime →
    (∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

/-- Find a lower witness from a primitive quadratic-integer product of real part one. -/
def H3 : Prop :=
  ∀ z w : Zsqrtd (-2), (z*w).re=1 → 0<(z*w).im →
    IsPrimePow z.norm.natAbs → z.norm.natAbs≤w.norm.natAbs →
    z.norm.natAbs.Coprime w.norm.natAbs →
    let p := 2*(z*w).im.toNat+1
    2000<p → p.Prime →
    (∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

lemma half_digits (x : ℕ) (large : 3≤x) :
    reversal (x+1) ((2*x+1)^2)=2*x^2+1 := by
  have eq : (2*x+1)^2=1+(x+1)*((x-3)+(x+1)*3) := by zify [large]; ring
  rw [eq,reversal,Nat.digits_add (x+1) (by omega) 1 _ (by omega) (Or.inl (by decide)),
    Nat.digits_add (x+1) (by omega) (x-3) 3 (by omega) (Or.inr (by decide)),
    Nat.digits_of_lt (x+1) 3 (by decide) (by omega)]
  simp [Nat.ofDigits_cons]
  zify [large]
  ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a227864_R1.H2 := by
  intro classify pell factors p large prime failure
  obtain ⟨x,hx⟩ := prime.odd_iff.mpr (by omega)
  rw [hx] at large prime failure ⊢
  by_cases lower : (2*x^2+1).Prime
  · exact ⟨x+1,by omega,by omega,(half_digits x (by omega)) ▸ lower⟩
  rcases classify x (by omega) prime lower with ⟨j,bound,indices,qp,coord⟩ |
    ⟨z,w,prod,power,bound,cop⟩
  · have atIndex := pell j bound indices qp
    simpa only [coord] using atIndex
      (by simpa only [coord] using large) (by simpa only [coord] using prime)
      (by simpa only [coord] using failure)
  · have atProduct := factors z w (by rw [prod]) (by rw [prod]; change 0<(x:ℤ); omega)
      power bound cop
    simpa only [prod,Int.toNat_natCast] using atProduct
      (by simpa only [prod,Int.toNat_natCast] using large)
      (by simpa only [prod,Int.toNat_natCast] using prime)
      (by simpa only [prod,Int.toNat_natCast] using failure)

end OMA.R_oeis_a227864_R1_H2_R1
