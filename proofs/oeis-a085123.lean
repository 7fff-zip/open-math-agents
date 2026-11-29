import OMAStatements.S_oeis_a085123

/-!
Robert Israel's counterexample from the November 23, 2019 comment on OEIS
A085123. If the digit product is 21, the units and tens are in {1,3,7}.
The resulting residue modulo 20 contradicts smoothness.
-/

namespace A085123

open OMA.S_oeis_a085123

private theorem digit_of_twenty_one {d : ℕ} (h₀ : d < 10) (h : d ∣ 21) :
    d = 1 ∨ d = 3 ∨ d = 7 := by
  interval_cases d <;> first | decide | norm_num at h

private theorem digits_residue {k : ℕ} (h : digitProd k = 21) :
    k % 20 = 11 ∨ k % 20 = 13 ∨ k % 20 = 17 := by
  have hdigit (d : ℕ) (hd : d ∈ Nat.digits 10 k) : d < 10 :=
    Nat.digits_lt_base (by decide) hd
  rcases hl : Nat.digits 10 k with _ | ⟨a,l⟩
  · simp [digitProd,hl] at h
  · rcases l with _ | ⟨b,l⟩
    · have hh := hdigit a (by simp [hl])
      simp only [digitProd,hl,List.prod_cons,List.prod_nil,mul_one] at h
      omega
    · have ha := hdigit a (by simp [hl])
      have hb := hdigit b (by simp [hl])
      have hprod : a * (b*l.prod) = 21 := by
        simpa only [digitProd,hl,List.prod_cons] using h
      have had : a ∣ 21 := ⟨b*l.prod,hprod.symm⟩
      have hbd : b ∣ 21 := ⟨a*l.prod,by rw [← hprod]; ring⟩
      have hk : k = a + 10*(b+10*Nat.ofDigits 10 l) := by
        rw [← Nat.ofDigits_digits 10 k, hl]
        simp only [Nat.ofDigits_cons]
      rcases digit_of_twenty_one ha had with h₁ | h₁ | h₁ <;>
        rcases digit_of_twenty_one hb hbd with h₂ | h₂ | h₂ <;> omega

private theorem prime_allowed {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 7)
    (h₂ : p ≠ 2) (h₅ : p ≠ 5) : p = 3 ∨ p = 7 := by
  have := hp.two_le
  interval_cases p <;> first | decide | contradiction

private theorem smooth_residue (k : ℕ) (hs : IsSevenSmooth k)
    (h₂ : ¬2 ∣ k) (h₅ : ¬5 ∣ k) :
    k % 20 = 1 ∨ k % 20 = 3 ∨ k % 20 = 7 ∨ k % 20 = 9 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 1
    · simp [hk]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hk
    have hpp := prime_allowed hp (hs.2 p hp hd)
      (fun h => h₂ (h ▸ hd)) (fun h => h₅ (h ▸ hd))
    obtain ⟨t,ht⟩ := hd
    have tp : 1 ≤ t := by have := hs.1; cases t <;> simp_all
    have hlt : t < k := by
      have hp2 := hp.two_le
      rw [ht]
      nlinarith
    have hdiv : t ∣ k := ⟨p,by rw [ht,Nat.mul_comm]⟩
    have hsm : IsSevenSmooth t :=
      ⟨tp,fun q hq hqt => hs.2 q hq (hqt.trans hdiv)⟩
    have hmod := ih t hlt hsm
      (fun h => h₂ (h.trans hdiv)) (fun h => h₅ (h.trans hdiv))
    rw [ht,Nat.mul_mod]
    rcases hpp with rfl | rfl <;>
      rcases hmod with h | h | h | h <;> rw [h] <;> decide

private theorem smooth_twenty_one : IsSevenSmooth 21 := by
  refine ⟨by decide,fun p hp hd => ?_⟩
  change p ∣ 3*7 at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h

end A085123

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085123.main) := by
  intro h
  obtain ⟨k,hs,hp⟩ := h 21 A085123.smooth_twenty_one
  have ha := A085123.digits_residue hp
  have hb := A085123.smooth_residue k hs
    (fun he => by have hk := Nat.mod_eq_zero_of_dvd he; omega)
    (fun he => by have hk := Nat.mod_eq_zero_of_dvd he; omega)
  omega
