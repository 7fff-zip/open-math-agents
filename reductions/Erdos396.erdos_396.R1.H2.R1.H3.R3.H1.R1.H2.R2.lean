import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
import Mathlib

/-! Truncating the carry conditions in consecutive central binomial windows. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2
open Finset
open scoped Classical BigOperators

private theorem inverse_square_step (Y t : ℕ) (ht : 0 < t) :
    Y / ((t+1)^2) + Y/(t+1) ≤ Y/t := by
  let z := Y/(t+1)
  let s := z/(t+1)
  have hs : s*(t+1) ≤ z := Nat.div_mul_le_self _ _
  have hz : z*(t+1) ≤ Y := Nat.div_mul_le_self _ _
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le ht).2
  change (s+z)*t ≤ Y
  nlinarith only [hs,hz,Nat.zero_le s]

private theorem inverse_square_sum (Y b : ℕ) (hb : 0 < b) (n : ℕ) :
    (∑ t ∈ range n, Y / ((b+t+1)^2)) + Y/(b+n) ≤ Y/b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := inverse_square_step Y (b+n) (by omega)
    change (∑ t ∈ range n, Y / ((b+t+1)^2)) + Y/((b+n+1)^2) + Y/(b+n+1) ≤ Y/b
    omega

private theorem large_square_count (Y b : ℕ) (hb : 0 < b) :
    ((range Y).filter fun u => ∃ p : ℕ, b < p ∧ p^2 ∣ u+1).card ≤ Y/b := by
  classical
  let F (t : ℕ) := (range Y).filter (fun u => (b+t+1)^2 ∣ u+1)
  have sub : ((range Y).filter fun u => ∃ p : ℕ, b < p ∧ p^2 ∣ u+1) ⊆
      (range Y).biUnion F := by
    intro u hu
    obtain ⟨uy,p,pb,sq⟩ := mem_filter.mp hu
    have uu := mem_range.mp uy
    have pp := Nat.le_of_dvd (show 0 < u+1 by omega)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq)
    let t := p-(b+1)
    have eq : b+t+1 = p := by dsimp [t]; omega
    apply mem_biUnion.mpr
    refine ⟨t,mem_range.mpr (by dsimp [t]; omega),?_⟩
    exact mem_filter.mpr ⟨uy,by rwa [eq]⟩
  calc
    _ ≤ ((range Y).biUnion F).card := card_le_card sub
    _ ≤ ∑ t ∈ range Y, (F t).card := card_biUnion_le
    _ = ∑ t ∈ range Y, Y / ((b+t+1)^2) := by
      exact sum_congr rfl fun t _ => Nat.card_multiples Y ((b+t+1)^2)
    _ ≤ Y/b := by
      exact (Nat.le_add_right _ _).trans (inverse_square_sum Y b hb Y)

private theorem window_count (X L : ℕ) (F : Finset ℕ) :
    ((range X).filter fun a => ∃ i ∈ range L, a+i ∈ F).card ≤ L*F.card := by
  classical
  let T (i : ℕ) := (range X).filter (fun a => a+i ∈ F)
  have sub : ((range X).filter fun a => ∃ i ∈ range L, a+i ∈ F) ⊆
      (range L).biUnion T := by
    intro a ha
    obtain ⟨ax,i,il,m⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i,il,mem_filter.mpr ⟨ax,m⟩⟩
  have ct (i : ℕ) : (T i).card ≤ F.card := by
    apply card_le_card_of_injOn (fun a : ℕ => a+i)
    · exact fun _ ha => (mem_filter.mp ha).2
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  calc
    _ ≤ ((range L).biUnion T).card := card_le_card sub
    _ ≤ ∑ i ∈ range L, (T i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range L, F.card := sum_le_sum fun i _ => ct i
    _ = L*F.card := by simp

private theorem square_error {X L D b z : ℕ} (h : z ≤ L*((2*X)/b)) (size : 2*(D*L) ≤ b) :
    D*z ≤ X := by
  have mult := Nat.mul_le_mul_right ((2*X)/b) size
  have cap : b*((2*X)/b) ≤ 2*X := Nat.mul_div_le _ _
  have first := Nat.mul_le_mul_left D h
  nlinarith only [mult,cap,first]

/-- A density estimate for failures at small prime divisors of a single input. -/
def H1 : Prop :=
  let C (m p : ℕ) := ((Finset.Ico 1 (Nat.log p (2*m)+1)).filter (fun s => p^s ≤ 2*(m % p^s))).card
  ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ B : ℕ, ∀ b ≥ B,
    2^(J/2)*((range (2*b^J)).filter fun u => ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ p ∣ u+1 ∧
        C (u+1) p < (u+1).factorization p).card ≤ b^J

/-- Each prime above the cutoff must give just one carry among a fixed number of places. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∀ J₀ : ℕ, ∃ J ≥ J₀, 0 < J ∧ ∀ B : ℕ, ∃ b ≥ B,
      (k+4)*b^J ≤ 2^(J/2)*((range (b^J)).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ,
          p.Prime → b < p → p ∣ a+i+1 → ∃ s : ℕ, 1 ≤ s ∧ s ≤ J+1 ∧
            p^s ≤ 2*((a+i+1) % p^s)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H2 := by
  classical
  rintro ⟨J₀, small⟩ rough k hk hw
  obtain ⟨J,Jge,Jpos, often⟩ := rough k hk hw J₀
  obtain ⟨B, bound⟩ := small J Jge
  let D : ℕ := 2^(J/2)
  let L := k+2
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro M
  obtain ⟨b, big, roughMass⟩ := often (M+B+2*(D*L)+L+2)
  let X := b^J
  have bpos : 0 < b := by omega
  have bx : b ≤ X := le_self_pow₀ (by omega) (by omega : J ≠ 0)
  have lx : L ≤ X := by omega
  let C (m p : ℕ) := ((Finset.Ico 1 (Nat.log p (2*m)+1)).filter (fun s => p^s ≤ 2*(m % p^s))).card
  let S := (range (2*X)).filter fun u => ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ p ∣ u+1 ∧
    C (u+1) p < (u+1).factorization p
  let Q := (range (2*X)).filter fun u => ∃ p : ℕ, b < p ∧ p^2 ∣ u+1
  let G := (range X).filter fun a => ∀ i ∈ range L, ∀ p : ℕ, p.Prime → p ∣ a+i+1 →
    (a+i+1).factorization p ≤ C (a+i+1) p
  let R := (range X).filter fun a => ∀ i ∈ range L, ∀ p : ℕ, p.Prime → b < p →
    p ∣ a+i+1 → ∃ s : ℕ, 1 ≤ s ∧ s ≤ J+1 ∧ p^s ≤ 2*((a+i+1) % p^s)
  let U := (range X).filter fun a => ∃ i ∈ range L, a+i ∈ S
  let V := (range X).filter fun a => ∃ i ∈ range L, a+i ∈ Q
  have sMass : D*S.card ≤ X := bound b (by omega)
  have uMass : D*U.card ≤ L*X := calc
    D*U.card ≤ D*(L*S.card) := Nat.mul_le_mul_left D (window_count X L S)
    _ = L*(D*S.card) := by ring
    _ ≤ L*X := Nat.mul_le_mul_left L sMass
  have qCount : Q.card ≤ (2*X)/b := large_square_count (2*X) b bpos
  have vMass : D*V.card ≤ X := square_error
    ((window_count X L Q).trans (Nat.mul_le_mul_left L qCount)) (by omega)
  have sub : R ⊆ (G ∪ U) ∪ V := by
    intro a ha
    by_cases hv : a ∈ V
    · exact mem_union_right _ hv
    apply mem_union_left
    by_cases hu : a ∈ U
    · exact mem_union_right _ hu
    apply mem_union_left
    obtain ⟨ar,pass⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨ar,?_⟩
    intro i hi p hp div
    have ax := mem_range.mp ar
    have il := mem_range.mp hi
    have inDouble : a+i ∈ range (2*X) := mem_range.mpr (by omega)
    by_cases pb : p ≤ b
    · by_contra! bad
      exact hu (mem_filter.mpr ⟨ar,i,hi,mem_filter.mpr ⟨inDouble,p,hp,pb,div,bad⟩⟩)
    have single : (a+i+1).factorization p ≤ 1 := by
      by_contra! many
      have sq := (hp.pow_dvd_iff_le_factorization (by omega : a+i+1 ≠ 0)).mpr
        (show 2 ≤ (a+i+1).factorization p by omega)
      exact hv (mem_filter.mpr ⟨ar,i,hi,mem_filter.mpr ⟨inDouble,p,by omega,sq⟩⟩)
    obtain ⟨s,lower,_,digit⟩ := pass i hi p hp (by omega) div
    have logBound : s ≤ Nat.log p (2*(a+i+1)) :=
      Nat.le_log_of_pow_le hp.one_lt (digit.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    have member : s ∈ (Ico 1 (Nat.log p (2*(a+i+1))+1)).filter
        (fun j => p^j ≤ 2*((a+i+1) % p^j)) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨lower,by omega⟩,digit⟩
    have positive : 0 < C (a+i+1) p := card_pos.mpr ⟨s,member⟩
    omega
  have cover : R.card ≤ G.card + U.card + V.card := calc
    _ ≤ ((G ∪ U) ∪ V).card := card_le_card sub
    _ ≤ (G ∪ U).card + V.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have total := Nat.mul_le_mul_left D cover
  rw [Nat.mul_add,Nat.mul_add] at total
  have abundance : (L+2)*X ≤ D*R.card := roughMass
  refine ⟨X,by omega,?_⟩
  change X ≤ D*G.card
  rw [Nat.add_mul] at abundance
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2
