import OMAStatements.S_oeis_a077214

/-!
# Forcing large jumps on Murthy's prime-signature orbit

A plentiful supply of squarefree consecutive equal-signature integers on a prescribed
primorial progression follows from Tao–Teräväinen (2026, equation 4.5). Tenenbaum's
joint local upper bound (2018, Theorem 1) controls the rare pairs of nearby collisions.
This file forces the selected integers onto the actual greedy orbit under any eventual
jump bound and contradicts it. The two distributional inputs are isolated below.
-/

namespace Murthy
open OMA.S_oeis_a077214

theorem squarefree_sig {n : ℕ} (hn : Squarefree n) :
    primeSignature n = Multiset.replicate n.primeFactors.card 1 := by
  unfold primeSignature
  change _ = Multiset.replicate n.primeFactors.val.card 1
  rw [←Multiset.map_const]
  apply Multiset.map_congr rfl
  intro p hp
  exact Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

theorem sig_ne {x y : ℕ} (h : x.primeFactors.card≠y.primeFactors.card) :
    primeSignature x ≠ primeSignature y := by
  intro he
  exact h (by simpa [primeSignature] using congrArg Multiset.card he)

theorem next_spec {x : ℕ} (hx : 0<x) : x<nextTerm x ∧ x.Coprime (nextTerm x) ∧
    primeSignature (nextTerm x)≠primeSignature x := by
  apply Nat.sInf_mem (s:={y : ℕ | x<y ∧ x.Coprime y ∧ primeSignature y≠primeSignature x})
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (x+1)
  have hcp : x.Coprime p := (hpr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd hx h; omega)).symm
  by_cases h : primeSignature p=primeSignature x
  · refine ⟨p^2,by nlinarith [hpr.two_le],hcp.pow_right 2,?_⟩
    rw [←h]
    simp [primeSignature, Nat.primeFactors_pow, hpr.primeFactors, Nat.factorization_pow,
      hpr.factorization_self]
  · exact ⟨p, by omega, hcp, h⟩

theorem step (i : ℕ) : a (i+1)=nextTerm (a i) := by
  exact Function.iterate_succ_apply' ..

theorem growth (i : ℕ) : i+1≤a i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := (next_spec (x:=a i) (by omega)).1
    rw [step]
    omega

theorem primorial_escape {K z : ℕ} (_hK : 3≤K) (hz : 3≤z)
    (hdiv : ∀ p : ℕ, Nat.Prime p → p≤K → p∣z)
    (hq : Squarefree z) (hr : Squarefree (z+1))
    (hs : z.primeFactors.card=(z+1).primeFactors.card) :
    z+K<nextTerm z := by
  obtain ⟨hlo,hc,hne⟩ := next_spec (x:=z) (by omega)
  by_contra! hhi
  by_cases h : nextTerm z=z+1
  · exact hne (by rw [h,squarefree_sig hr,squarefree_sig hq,hs])
  let d := nextTerm z-z
  have hd : 2≤d := by dsimp [d]; omega
  have hp := Nat.minFac_prime (n:=d) (by omega)
  have hv : d.minFac∣z := hdiv _ hp (by
    have := Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)
    dsimp [d] at *; omega)
  have he : z+d=nextTerm z := by dsimp [d]; omega
  have hnon := Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv (dvd_add hv (Nat.minFac_dvd d))
  exact hnon (he ▸ hc)

theorem escape_on_orbit {K z N : ℕ} (hK : 3≤K) (hz : a N+3≤z)
    (hdiv : ∀ p : ℕ, Nat.Prime p → p≤K → p∣z)
    (hq : Squarefree z) (hr : Squarefree (z+1))
    (hs : z.primeFactors.card=(z+1).primeFactors.card)
    (h0 : (z-1).primeFactors.card≠z.primeFactors.card)
    (hh : ∀ d : ℕ, 2≤d → d≤K+1 → (z-1).primeFactors.card≠(z-d).primeFactors.card) :
    ∃ i≥N, K < a (i+1)-a i := by
  by_contra! hb
  have hex : ∃ i : ℕ, z-1≤a (N+i) := ⟨z,by have := growth (N+z); omega⟩
  have hs' := Nat.find_spec hex
  generalize he : Nat.find hex = t at hs'
  cases t with
  | zero => simp only [Nat.add_zero] at hs'; omega
  | succ t =>
    let i := N+t
    have hprev := Nat.find_min hex (m:=t) (by omega)
    change ¬z-1≤a i at hprev
    change z-1≤a (i+1) at hs'
    have hg := hb i (by dsimp [i]; omega)
    let d := z-a i
    have hd : 2≤d := by dsimp [d]; omega
    have hd' : d≤K+1 := by dsimp [d]; omega
    have hai : z-d=a i := by dsimp [d]; omega
    have hcop : (a i).Coprime (z-1) := by
      apply Nat.coprime_of_dvd
      intro p hp hpa hpz
      have hpd := Nat.dvd_sub hpz hpa
      have heq : z-1-a i=d-1 := by dsimp [d]; omega
      rw [heq] at hpd
      have hpK := Nat.le_of_dvd (by omega : 0<d-1) hpd
      have hdz := hdiv p hp (by omega)
      have hh1 := Nat.dvd_sub hdz hpz
      have hz1 : z-(z-1)=1 := by omega
      rw [hz1] at hh1
      exact hp.ne_one (Nat.dvd_one.mp hh1)
    have hreach : a (i+1)=z-1 := by
      apply le_antisymm _ hs'
      rw [step]
      apply Nat.sInf_le
      exact ⟨by omega,hcop,sig_ne (by simpa only [hai] using hh d hd hd')⟩
    have hreach2 : a (i+1+1)=z := by
      rw [step,hreach]
      apply le_antisymm
      · apply Nat.sInf_le
        have hc : (z-1).Coprime z := by
          have := Nat.coprime_self_add_right (m:=z-1) (n:=1)
          simpa only [show z-1+1=z by omega] using this.mpr (Nat.coprime_one_right _)
        exact ⟨by omega,hc,(sig_ne h0).symm⟩
      · have := (next_spec (x:=z-1) (by omega)).1
        omega
    have hfar := primorial_escape hK (by omega) hdiv hq hr hs
    have hhg := hb (i+1+1) (by dsimp [i]; omega)
    rw [step (i+1+1),hreach2] at hhg
    omega
end Murthy

namespace OMA.R_oeis_a077214_R1
open Finset OMA.S_oeis_a077214

/-- The prescribed-small-prime local limit supplies plentiful squarefree pairs. -/
def H1 : Prop := ∀ K : ℕ, 3≤K → ∀ T : ℕ, ∃ x≥T,
  x^3 < (Nat.log 2 (Nat.log 2 x))^2 * (((Ico x (2*x)).filter (fun n =>
    (∀ p ∈ (range (K+1)).filter Nat.Prime, p∣n) ∧ Squarefree n ∧ Squarefree (n+1) ∧
    n.primeFactors.card=(n+1).primeFactors.card)).card)^3

/-- Simultaneous nearby coincidences satisfy Tenenbaum's joint local upper bound. -/
def H2 : Prop := ∀ K : ℕ, 3≤K → ∃ T : ℕ, ∀ x≥T,
  (Nat.log 2 (Nat.log 2 x))^2 * (((Ico x (2*x)).filter (fun n =>
    n.primeFactors.card=(n+1).primeFactors.card ∧
    ((n-1).primeFactors.card=n.primeFactors.card ∨
    ∃ d ∈ Icc 2 (K+1), (n-1).primeFactors.card=(n-d).primeFactors.card))).card)^3 ≤ x^3

theorem late (h₁ : H1) (h₂ : H2) (M N : ℕ) : ∃ i≥N, M<a (i+1)-a i := by
  let K := M+3
  obtain ⟨T,hupper⟩ := h₂ K (by dsimp [K]; omega)
  obtain ⟨x,hx,hlow⟩ := h₁ K (by dsimp [K]; omega) (T+a N+3)
  have hhigh := hupper x (by omega)
  have hlt : _ < _ := hhigh.trans_lt hlow
  have hcard := Nat.lt_of_mul_lt_mul_left hlt
  have hstrict := (Nat.pow_lt_pow_iff_left (n:=3) (by decide)).1 hcard
  obtain ⟨z,hin,hout⟩ := exists_mem_notMem_of_card_lt_card hstrict
  obtain ⟨hi,hdiv,hq,hr,hs⟩ := mem_filter.mp hin
  have hbad : ¬ ((z-1).primeFactors.card=z.primeFactors.card ∨
      ∃ d∈Icc 2 (K+1), (z-1).primeFactors.card=(z-d).primeFactors.card) := fun h =>
    hout (mem_filter.mpr ⟨hi,hs,h⟩)
  obtain ⟨i,hi',hg⟩ := Murthy.escape_on_orbit (K:=K) (N:=N) (by dsimp [K]; omega)
    (by have := (mem_Ico.mp hi).1; omega) (fun p hp hk => hdiv p
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)) hq hr hs
    (fun e => hbad (Or.inl e))
    (fun d hl hr e => hbad (Or.inr ⟨d,mem_Icc.mpr ⟨hl,hr⟩,e⟩))
  exact ⟨i,hi',by dsimp [K] at hg; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077214.main := by
  intro h₁ h₂ M
  obtain ⟨i,_,hi⟩ := late h₁ h₂ M 0
  exact ⟨i,hi⟩

end OMA.R_oeis_a077214_R1
