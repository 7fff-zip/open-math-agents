import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! We apply the primitive-root obstruction for Cunningham chains of the second kind to the actual primes along the terminal run. See Douglas S. Stones, On prime chains, arXiv:0908.2166. Here the starting prime is seven modulo eight, so two is a quadratic residue and the run is shorter than half the starting prime minus one half. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- A path under the recurrence w = 2z-1 contains all intermediate terms. -/
private theorem run_members {S : Finset ℕ} {E : ℕ → ℕ → Prop} {h x : ℕ}
    (hh : 2≤h) (hs : h∈S) (step : ∀ z w, E z w → w∈S ∧ 1+w=2*z)
    (walk : Relation.ReflTransGen E h x) :
    ∃ n : ℕ, x=2^n*(h-1)+1 ∧ ∀ j≤n, 2^j*(h-1)+1∈S := by
  induction walk with
  | refl =>
    have id : 2^0*(h-1)+1=h := by simp only [pow_zero,one_mul]; omega
    exact ⟨0,id.symm,fun j hj => by have := Nat.eq_zero_of_le_zero hj; subst j; rwa [id]⟩
  | @tail y w prev edge ih =>
    obtain ⟨n,shape,terms⟩ := ih
    obtain ⟨ws,eq⟩ := step y w edge
    have next : w=2^(n+1)*(h-1)+1 := by
      have sum : 2^(n+1)*(h-1)+1+1=2*y := by rw [shape,pow_succ]; ring
      omega
    refine ⟨n+1,next,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · rwa [←next]
    · exact terms j (by omega)

/-- A divisor l of a chain term equals that term if it too is prime. -/
private theorem length_and_sieve {h k : ℕ} (hh : h.Prime) (high : 8 ∣ 1+h)
    (prime : ∀ j≤k, (2^j*(h-1)+1).Prime) :
    2*k+3≤h ∧ ∀ l : ℕ, l.Prime → l≤k+2 → IsPrimitiveRoot (2:ZMod l) (l-1) → l∣h-1 := by
  have eight := Nat.le_of_dvd (by omega : 0<1+h) high
  have hp : 7≤h := by omega
  haveI : Fact h.Prime := ⟨hh⟩
  have hn : (2:ZMod h)≠0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff 2 h).mp (by simpa using hz)
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_two_iff (by omega : h≠2)).mpr
    (Or.inr (by omega : h%8=7))
  have w0 : w≠0 := by
    intro wz
    exact hn (by simpa only [wz,mul_zero] using hw)
  let m := (h-1)/2
  have two_m : 2*m=h-1 := by dsimp [m]; omega
  have powmod : (2:ZMod h)^m=1 := calc
    _ = (w^2)^m := by rw [hw,pow_two]
    _ = w^(h-1) := by rw [←pow_mul,two_m]
    _ = 1 := ZMod.pow_card_sub_one_eq_one w0
  have short : k < m := by
    by_contra! bad
    have d : h ∣ 2^m*(h-1)+1 := by
      apply (ZMod.natCast_eq_zero_iff _ h).mp
      push_cast [Nat.cast_sub (by omega : 1≤h)]
      simp [powmod]
    have same := (Nat.prime_dvd_prime_iff_eq hh (prime m bad)).mp d
    have mul : 1*(h-1)<2^m*(h-1) := Nat.mul_lt_mul_of_pos_right
      (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by dsimp [m]; omega)) (by omega)
    omega
  have bound : 2*k+3≤h := by dsimp [m] at short; omega
  refine ⟨bound,?_⟩
  intro l lp lk primitive
  haveI : Fact l.Prime := ⟨lp⟩
  have lsize := lp.two_le
  haveI : NeZero (l-1) := ⟨by omega⟩
  by_contra non
  let t := ((h-1:ℕ) : ZMod l)
  have nz : t≠0 := fun hz => non ((ZMod.natCast_eq_zero_iff (h-1) l).mp hz)
  have fin : (-t⁻¹)^(l-1)=1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (inv_ne_zero nz))
  obtain ⟨j,jl,hit⟩ := primitive.eq_pow_of_pow_eq_one fin
  have jk : j≤k := by omega
  have ld : l ∣ 2^j*(h-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ l).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    change (2:ZMod l)^j*t+1=0
    rw [hit,neg_mul,inv_mul_cancel₀ nz,neg_add_cancel]
  have same := (Nat.prime_dvd_prime_iff_eq lp (prime j jk)).mp ld
  have mlo : 1*(h-1)≤2^j*(h-1) := Nat.mul_le_mul_right _ (one_le_pow₀ (by decide : 1≤(2:ℕ)))
  omega

private theorem actual_sieve {S : Finset ℕ} {E : ℕ → ℕ → Prop} {h x k : ℕ}
    (pr : ∀ z∈S, z.Prime) (hs : h∈S) (high : 8∣1+h)
    (step : ∀ z w, E z w → w∈S ∧ 1+w=2*z)
    (walk : Relation.ReflTransGen E h x) (shape : x=2^k*(h-1)+1) :
    2*k+3≤h ∧ ∀ l : ℕ, l.Prime → l≤k+2 → IsPrimitiveRoot (2:ZMod l) (l-1) → l∣h-1 := by
  have hp := (pr h hs).two_le
  obtain ⟨j,eq,terms⟩ := run_members hp hs step walk
  have inj : StrictMono (fun i : ℕ => 2^i*(h-1)+1) := by
    intro a b ab
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) ab) (by omega)) 1
  have jk := inj.injective (eq.symm.trans shape)
  subst j
  exact length_and_sieve (pr h hs) high (fun u hu => pr _ (terms u hu))

/-- For one step, primality excludes two of the five possible residue classes modulo 240. -/
private theorem one_step {x h : ℕ} (hx : x.Prime) (hh : h.Prime)
    (high : 8∣1+h) (shape : x=2^1*(h-1)+1) : x%240=13 ∨ x%240=61 ∨ x%240=157 := by
  have eight := Nat.le_of_dvd (by omega : 0<1+h) high
  simp only [pow_one] at shape
  have small (q : ℕ) (pq : q.Prime) (q7 : 7≤q) : ¬3∣q ∧ ¬5∣q := by
    exact ⟨fun d => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq (by decide) pq).mp d),
      fun d => (by omega : 5≠q) ((Nat.prime_dvd_prime_iff_eq (by decide) pq).mp d)⟩
  obtain ⟨h3,h5⟩ := small h hh (by omega)
  obtain ⟨x3,x5⟩ := small x hx (by omega)
  have tab : ∀ t : Fin 120, t.val%8=7 → t.val%3≠0 → t.val%5≠0 →
      (2*t.val+239)%3≠0 → (2*t.val+239)%5≠0 →
      (2*t.val+239)%240=13 ∨ (2*t.val+239)%240=61 ∨ (2*t.val+239)%240=157 := by decide +kernel
  have h8 : h%8=7 := by omega
  have h3' : h%3≠0 := fun hh => h3 (Nat.dvd_of_mod_eq_zero hh)
  have h5' : h%5≠0 := fun hh => h5 (Nat.dvd_of_mod_eq_zero hh)
  have x3' : x%3≠0 := fun hh => x3 (Nat.dvd_of_mod_eq_zero hh)
  have x5' : x%5≠0 := fun hh => x5 (Nat.dvd_of_mod_eq_zero hh)
  let t : Fin 120 := ⟨h%120,Nat.mod_lt _ (by decide)⟩
  have cong : x ≡ 2*t.val+239 [MOD 240] := by
    calc
      x ≡ x+240 [MOD 240] := by simp [Nat.ModEq]
      _ = 2*h+239 := by omega
      _ ≡ 2*t.val+239 [MOD 240] := ((Nat.mod_modEq h 120).symm.mul_left' 2).add_right 239
  have result := tab t
    (by dsimp [t]; rwa [Nat.mod_mod_of_dvd h (by decide : 8∣120)])
    (by dsimp [t]; rwa [Nat.mod_mod_of_dvd h (by decide : 3∣120)])
    (by dsimp [t]; rwa [Nat.mod_mod_of_dvd h (by decide : 5∣120)])
    (fun zero => x3' ((cong.of_dvd (by decide : 3∣240)).trans (show 2*t.val+239 ≡ 0 [MOD 3] from zero)))
    (fun zero => x5' ((cong.of_dvd (by decide : 5∣240)).trans (show 2*t.val+239 ≡ 0 [MOD 5] from zero)))
  change x%240=(2*t.val+239)%240 at cong
  rwa [cong]

/-- One-step endpoints lie in three classes modulo 240. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
    let D := fun q : ℕ => ordCompl[2] (1+q)
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
    let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
    (T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      x=2^1*(h-1)+1 ∧ a.factorization 2=1 ∧ x%16=13 ∧
        (x%240=13 ∨ x%240=61 ∨ x%240=157))).card ≤ K

/-- Every sufficiently small prime with primitive root two divides the offset of the long chain. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
    let D := fun q : ℕ => ordCompl[2] (1+q)
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
    let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
    (T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      ∃ k : ℕ, x=2^k*(h-1)+1 ∧ 2≤k ∧ a.factorization 2<k ∧ x%8=1 ∧ 2*k+3≤h ∧
        ∀ l : ℕ, l.Prime → l≤k+2 → IsPrimitiveRoot (2:ZMod l) (l-1) → l∣h-1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro one many c hc powerful
  obtain ⟨A,ha⟩ := one c hc powerful
  obtain ⟨C,hc'⟩ := many c hc powerful
  refine ⟨A+C,?_⟩
  intro a S b u age size sub primes balance
  let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
      ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
      p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
      7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
      r % 3 = 1 ∧ r' % 3 = 1 ∧
      (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
      (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
  let D := fun q : ℕ => ordCompl[2] (1+q)
  let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
  let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
  let X := T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      ∃ k : ℕ, x=2^k*(h-1)+1 ∧
        ((k=1 ∧ a.factorization 2=1 ∧ x%16=13) ∨ (2≤k ∧ a.factorization 2<k ∧ x%8=1)))
  let F := T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      x=2^1*(h-1)+1 ∧ a.factorization 2=1 ∧ x%16=13 ∧
        (x%240=13 ∨ x%240=61 ∨ x%240=157))
  let L := T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      ∃ k : ℕ, x=2^k*(h-1)+1 ∧ 2≤k ∧ a.factorization 2<k ∧ x%8=1 ∧ 2*k+3≤h ∧
        ∀ l : ℕ, l.Prime → l≤k+2 → IsPrimitiveRoot (2:ZMod l) (l-1) → l∣h-1)
  change X.card ≤ A+C
  have small : F.card ≤ A := ha a S age size sub primes balance
  have large : L.card ≤ C := hc' a S age size sub primes balance
  have cover : X ⊆ F ∪ L := by
    intro x hx
    obtain ⟨xt,xd,h,hs,high,walk,k,eq,prof⟩ := mem_filter.mp hx
    have px := (primes x (mem_filter.mp xt).1).1
    have ph := (primes h hs).1
    rcases prof with ⟨rfl,em,xm⟩ | ⟨kl,em,xm⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨xt,xd,h,hs,high,walk,eq,em,xm,one_step px ph high eq⟩)
    · have result := actual_sieve (S:=S) (E:=fun z w => R z w ∧ 1+w=2*z)
          (fun y hy => (primes y hy).1) hs high (fun _ _ edge => ⟨edge.1.2.1,edge.2⟩) walk eq
      exact mem_union_right _ (mem_filter.mpr ⟨xt,xd,h,hs,high,walk,k,eq,kl,em,xm,result⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add small large))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
