import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-! Express the expansion tests on the odd quotient as an integer product equation. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2

/- Recursively replace every odd prime p by the factors of p+1.
The list records the odd primes replaced, including repeated visits.
F counts the terminal power of two, and G r counts visits to r
exponentially. Each replacement multiplies the running integer by
(p+1)/p, giving the product identity below. -/
def H1 : Prop :=
  ∃ (F : ℕ →* ℕ) (G : ℕ → ℕ →* ℕ),
    F 2 = 2 ∧ (∀ n, n ≤ F n) ∧
    (∀ p, Nat.Prime p → 3 ≤ p → F p = F (1+p)) ∧
    (∀ r, G r 2 = 1) ∧ (∀ r n, 0 < n → 0 < G r n) ∧
    (∀ r p, Nat.Prime p → 3 ≤ p →
      G r p = (if p = r then 2 else 1) * G r (1+p)) ∧
    ∀ n, 0 < n → ∃ (e : ℕ) (L : List ℕ),
      (∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p) ∧ F n = 2^e ∧
      (∀ r, G r n = 2^(L.count r)) ∧
      n * (L.map (fun p => p+1)).prod = 2^e * L.prod

/- For fixed b and j the product of the factors (p+1)/p is prescribed
by the exponent d. Outside the fixed list C each prime occurs at most
once. This Diophantine finiteness claim involves only integer products. -/
def H2 : Prop :=
  ∀ (k j : ℕ) (C : List ℕ), let b := 2^k
    {d : ℕ | Odd d ∧ ∃ L : List ℕ,
      (∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p) ∧
      (∀ r, L.count r ≤ 1 + C.count r) ∧
      2^(b+1) * (2^(b*d)+1) * (L.map (fun p => p+1)).prod =
        (2^b+1) * 2^(b*d+j) * L.prod}.Finite

lemma offset_bounds {a b x e A : ℕ}
    (hx : (2^b+1)*x = 2^a+1) (hlo : x ≤ 2^e) (hhi : 2^e ≤ A*x) :
    ∃ j ≤ b+1+A, a+j = e+(b+1) := by
  have hb : 2^b+1 ≤ 2^(b+1) := by
    have := Nat.two_pow_pos b
    rw [pow_succ]
    omega
  have hlow : a ≤ e+(b+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc 2^a ≤ (2^b+1)*x := by omega
         _ ≤ 2^(b+1)*2^e := Nat.mul_le_mul hb hlo
         _ = _ := by rw [pow_add (2:ℕ) e (b+1), mul_comm]
  have hxl : x ≤ 2^a := by
    have hh : 2*x ≤ (2^b+1)*x := Nat.mul_le_mul_right x (by
      have := Nat.two_pow_pos b
      omega)
    have := Nat.two_pow_pos a
    omega
  have hup : e ≤ a+A := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc 2^e ≤ A*x := hhi
         _ ≤ 2^A*2^a := Nat.mul_le_mul A.lt_two_pow_self.le hxl
         _ = _ := by rw [pow_add, mul_comm]
  exact ⟨e+(b+1)-a, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H2 := by
  intro hforest hfinite c hc _ k
  obtain ⟨F,G,hF2,hdom,hFstep,hG2,hpos,hGstep,record⟩ := hforest
  obtain ⟨_,C,_,_,hC,_⟩ := record c hc.pos
  let b : ℕ := 2^k
  let A := 2 * F c
  apply ((Set.finite_Iic (b+1+A)).biUnion (fun j _ => hfinite k j C)).subset
  intro d hd
  obtain ⟨hodd, hf, hg⟩ := hd
  let a := b*d
  let x : ℕ := (2^a+1) / (2^b+1)
  have hdiv : 2^b+1 ∣ (2:ℕ)^a+1 := by
    simpa only [a, pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow ((2:ℕ)^b) 1
  have hx : (2^b+1)*x = 2^a+1 := Nat.mul_div_cancel' hdiv
  have hxpos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hx
    exact Nat.succ_ne_zero _ hx.symm
  obtain ⟨e,L,hpr,hFe,hL,hprod⟩ := record x hxpos
  have hhi : F x ≤ A*x := hf F hF2 hdom (fun p hp h => (hFstep p hp h).le)
  obtain ⟨j,hj,hshift⟩ := offset_bounds hx (hFe ▸ hdom x) (hFe ▸ hhi)
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hodd, L, hpr, ?_, ?_⟩⟩
  · intro r
    have h := hg r (G r) (hG2 r) (hpos r) (fun p hp hh => (hGstep r p hp hh).le)
    change G r x ≤ 2 * G r c at h
    rw [hL, hC, ← pow_succ'] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Nat.add_comm] using h)
  · change 2^(b+1) * (2^a+1) * _ = (2^b+1) * 2^(a+j) * _
    rw [← hx, hshift, pow_add (2:ℕ) e (b+1)]
    calc
      _ = (2^b+1) * 2^(b+1) * (x * (L.map (fun p => p+1)).prod) := by ring
      _ = _ := by rw [hprod]; ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2
