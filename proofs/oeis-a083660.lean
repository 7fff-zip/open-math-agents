import OMAStatements.S_oeis_a083660

/- Farideh Firoozbakht, OEIS A083660 (2003). Lean statement by Sudharsan Rajendiran.
Counterexample: n=10000000010. Certificates propagate the value and decimal shift modulo 11. -/
namespace OMA.S_oeis_a083660
private def sh (x : ℕ) := 10 ^ (dig x).length
private theorem valdig (x : ℕ) : Nat.ofDigits 10 (dig x) = x := by
  by_cases h : x = 0
  · simp [h, dig, Nat.ofDigits]
  · simp [dig,h,Nat.ofDigits_digits]
private theorem catv (x y : ℕ) : cat x y = y + sh y * x := by
  simp [cat, Nat.ofDigits_append, valdig, sh]
private theorem catpos (x y : ℕ) (hx : 0 < x) : 0 < cat x y := by
  rw [catv]; unfold sh; positivity
private theorem shcat (x y : ℕ) (hx : 0 < x) : sh (cat x y) = sh y * sh x := by
  have hc := catpos x y hx
  by_cases hy : y = 0
  · subst y
    have hv : cat x 0 = 0 + 10 ^ 1 * x := by simp [catv,sh,dig]
    have hd := Nat.digits_append_zeroes_append_digits (b := 10) (k := 1) (m := x) (n := 0) (by decide) hx
    simp at hd
    simp only [sh,dig,if_neg (Nat.ne_of_gt hc),if_neg (Nat.ne_of_gt hx),if_pos rfl]
    rw [hv]
    have e := congrArg List.length hd.symm
    simp at e
    simp only [Nat.ne_of_gt hx, ↓reduceIte, List.length_singleton, pow_one, zero_add, Nat.mul_comm 10 x] at *
    rw [e, pow_succ]; omega
  · have hd := Nat.digits_append_digits (b := 10) (m := x) (n := y) (by decide)
    have hv : cat x y = y + 10 ^ (Nat.digits 10 y).length * x := by simp [catv,sh,dig,hy]
    simp only [sh, dig, if_neg (Nat.ne_of_gt hc), if_neg hy, if_neg (Nat.ne_of_gt hx)]
    simp only [hv, ← hd, List.length_append, pow_add]
private theorem cpos (k m : ℕ) : 0 < C (k+1) m := by
  cases k with
  | zero => exact Nat.zero_lt_one
  | succ k => exact catpos _ _ (catpos _ _ (by omega))

private abbrev T := Nat × Nat × Nat
private def step (h q k : Nat) (t : T) : T :=
  ((t.1 + t.2.2 * q * k)%11, (t.2.1 + t.2.2)%11, (t.2.2*q*h)%11)
private def Good (n m : Nat) (t : T) :=
  (C n m : ZMod 11) = t.1 + t.2.1 * (m : ZMod 11) ∧ (sh (C n m) : ZMod 11) = t.2.2
private theorem nextGood {n m d q : ℕ} (hn : 1 ≤ n) (hs : (sh (n+1) : ZMod 11) = d)
    (hq : (sh m : ZMod 11) = q) {t : T} (ht : Good n m t) :
    Good (n+1) m (step d q ((n+1)%11) t) := by
  obtain ⟨a,b⟩ := ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold Good step
  simp only [C, shcat _ _ (catpos _ _ (by omega : 0 < k+1+1)), shcat _ _ (by omega : 0 < k+1+1)]
  simp only [catv]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at *
  rw [a,b,hq,hs]; push_cast; constructor <;> ring

private theorem width {n d : ℕ} (l : 10^d ≤ n) (u : n < 10^(d+1)) : sh n = 10^(d+1) := by
  have hn : n ≠ 0 := by
    have : 0 < 10^d := by positivity
    omega
  have h1 := (Nat.lt_digits_length_iff (b:=10) (k:=d) (by decide) n).2 l
  have h2 := (Nat.digits_length_le_iff (b:=10) (k:=d+1) (by decide) n).2 u
  simp [sh,dig,hn,show (Nat.digits 10 n).length = d+1 by omega]
private theorem blockCert {m q h d start : ℕ} (tab : Nat → T)
    (hstart : 1 ≤ start) (hl : 10^d ≤ start+1) (hd : ((10^(d+1):Nat) : ZMod 11) = h)
    (hq : (sh m : ZMod 11) = q) (initial : Good start m (tab 0))
    (hc : ∀ i : Fin 22, step h q ((start+i.val+1)%11) (tab i.val) = tab ((i.val+1)%22))
    (j : ℕ) (hu : start+j < 10^(d+1)) : Good (start+j) m (tab (j%22)) := by
  induction j with
  | zero => exact initial
  | succ j ih =>
    have eq := hc ⟨j%22, Nat.mod_lt _ (by decide)⟩
    change step h q ((start+j%22+1)%11) (tab (j%22)) = tab ((j%22+1)%22) at eq
    rw [show (start+j%22+1)%11 = (start+j+1)%11 by omega, show (j%22+1)%22 = (j+1)%22 by omega] at eq
    rw [←eq]
    apply nextGood (by omega) _ hq (ih (by omega))
    rw [width (d:=d) (by omega) (by omega)]; exact hd
private def c1d0 (i : Nat) : T := ([(1, 0, 10),(10, 10, 1),(2, 0, 10),(9, 10, 1),(3, 0, 10),(8, 10, 1),(4, 0, 10),(7, 10, 1),(5, 0, 10),(6, 10, 1),(6, 0, 10),(5, 10, 1),(7, 0, 10),(4, 10, 1),(8, 0, 10),(3, 10, 1),(9, 0, 10),(2, 10, 1),(10, 0, 10),(1, 10, 1),(0, 0, 10),(0, 10, 1)] : List T)[i]?.getD (0,0,0)
private def c1d1 (i : Nat) : T := ([(5, 0, 10),(6, 10, 10),(6, 9, 10),(5, 8, 10),(3, 7, 10),(0, 6, 10),(7, 5, 10),(2, 4, 10),(7, 3, 10),(0, 2, 10),(3, 1, 10),(5, 0, 10),(6, 10, 10),(6, 9, 10),(5, 8, 10),(3, 7, 10),(0, 6, 10),(7, 5, 10),(2, 4, 10),(7, 3, 10),(0, 2, 10),(3, 1, 10)] : List T)[i]?.getD (0,0,0)
private def c1d2 (i : Nat) : T := ([(6, 9, 10),(5, 8, 1),(7, 9, 10),(4, 8, 1),(8, 9, 10),(3, 8, 1),(9, 9, 10),(2, 8, 1),(10, 9, 10),(1, 8, 1),(0, 9, 10),(0, 8, 1),(1, 9, 10),(10, 8, 1),(2, 9, 10),(9, 8, 1),(3, 9, 10),(8, 8, 1),(4, 9, 10),(7, 8, 1),(5, 9, 10),(6, 8, 1)] : List T)[i]?.getD (0,0,0)
private def c1d3 (i : Nat) : T := ([(5, 9, 10),(6, 8, 10),(6, 7, 10),(5, 6, 10),(3, 5, 10),(0, 4, 10),(7, 3, 10),(2, 2, 10),(7, 1, 10),(0, 0, 10),(3, 10, 10),(5, 9, 10),(6, 8, 10),(6, 7, 10),(5, 6, 10),(3, 5, 10),(0, 4, 10),(7, 3, 10),(2, 2, 10),(7, 1, 10),(0, 0, 10),(3, 10, 10)] : List T)[i]?.getD (0,0,0)
private def c1d4 (i : Nat) : T := ([(6, 7, 10),(5, 6, 1),(7, 7, 10),(4, 6, 1),(8, 7, 10),(3, 6, 1),(9, 7, 10),(2, 6, 1),(10, 7, 10),(1, 6, 1),(0, 7, 10),(0, 6, 1),(1, 7, 10),(10, 6, 1),(2, 7, 10),(9, 6, 1),(3, 7, 10),(8, 6, 1),(4, 7, 10),(7, 6, 1),(5, 7, 10),(6, 6, 1)] : List T)[i]?.getD (0,0,0)
private def c1d5 (i : Nat) : T := ([(5, 7, 10),(6, 6, 10),(6, 5, 10),(5, 4, 10),(3, 3, 10),(0, 2, 10),(7, 1, 10),(2, 0, 10),(7, 10, 10),(0, 9, 10),(3, 8, 10),(5, 7, 10),(6, 6, 10),(6, 5, 10),(5, 4, 10),(3, 3, 10),(0, 2, 10),(7, 1, 10),(2, 0, 10),(7, 10, 10),(0, 9, 10),(3, 8, 10)] : List T)[i]?.getD (0,0,0)
private def c1d6 (i : Nat) : T := ([(6, 5, 10),(5, 4, 1),(7, 5, 10),(4, 4, 1),(8, 5, 10),(3, 4, 1),(9, 5, 10),(2, 4, 1),(10, 5, 10),(1, 4, 1),(0, 5, 10),(0, 4, 1),(1, 5, 10),(10, 4, 1),(2, 5, 10),(9, 4, 1),(3, 5, 10),(8, 4, 1),(4, 5, 10),(7, 4, 1),(5, 5, 10),(6, 4, 1)] : List T)[i]?.getD (0,0,0)
private def c1d7 (i : Nat) : T := ([(5, 5, 10),(6, 4, 10),(6, 3, 10),(5, 2, 10),(3, 1, 10),(0, 0, 10),(7, 10, 10),(2, 9, 10),(7, 8, 10),(0, 7, 10),(3, 6, 10),(5, 5, 10),(6, 4, 10),(6, 3, 10),(5, 2, 10),(3, 1, 10),(0, 0, 10),(7, 10, 10),(2, 9, 10),(7, 8, 10),(0, 7, 10),(3, 6, 10)] : List T)[i]?.getD (0,0,0)
private def c1d8 (i : Nat) : T := ([(6, 3, 10),(5, 2, 1),(7, 3, 10),(4, 2, 1),(8, 3, 10),(3, 2, 1),(9, 3, 10),(2, 2, 1),(10, 3, 10),(1, 2, 1),(0, 3, 10),(0, 2, 1),(1, 3, 10),(10, 2, 1),(2, 3, 10),(9, 2, 1),(3, 3, 10),(8, 2, 1),(4, 3, 10),(7, 2, 1),(5, 3, 10),(6, 2, 1)] : List T)[i]?.getD (0,0,0)
private def c1d9 (i : Nat) : T := ([(5, 3, 10),(6, 2, 10),(6, 1, 10),(5, 0, 10),(3, 10, 10),(0, 9, 10),(7, 8, 10),(2, 7, 10),(7, 6, 10),(0, 5, 10),(3, 4, 10),(5, 3, 10),(6, 2, 10),(6, 1, 10),(5, 0, 10),(3, 10, 10),(0, 9, 10),(7, 8, 10),(2, 7, 10),(7, 6, 10),(0, 5, 10),(3, 4, 10)] : List T)[i]?.getD (0,0,0)
private def c1d10 (i : Nat) : T := ([(6, 1, 10),(5, 0, 1),(7, 1, 10),(4, 0, 1),(8, 1, 10),(3, 0, 1),(9, 1, 10),(2, 0, 1),(10, 1, 10),(1, 0, 1),(0, 1, 10),(0, 0, 1),(1, 1, 10),(10, 0, 1),(2, 1, 10),(9, 0, 1),(3, 1, 10),(8, 0, 1),(4, 1, 10),(7, 0, 1),(5, 1, 10),(6, 0, 1)] : List T)[i]?.getD (0,0,0)
private def c10d0 (i : Nat) : T := ([(1, 0, 10),(3, 10, 10),(6, 9, 10),(10, 8, 10),(4, 7, 10),(10, 6, 10),(6, 5, 10),(3, 4, 10),(1, 3, 10),(0, 2, 10),(0, 1, 10),(1, 0, 10),(3, 10, 10),(6, 9, 10),(10, 8, 10),(4, 7, 10),(10, 6, 10),(6, 5, 10),(3, 4, 10),(1, 3, 10),(0, 2, 10),(0, 1, 10)] : List T)[i]?.getD (0,0,0)
private def c10d1 (i : Nat) : T := ([(1, 3, 10),(0, 2, 1),(0, 3, 10),(1, 2, 1),(10, 3, 10),(2, 2, 1),(9, 3, 10),(3, 2, 1),(8, 3, 10),(4, 2, 1),(7, 3, 10),(5, 2, 1),(6, 3, 10),(6, 2, 1),(5, 3, 10),(7, 2, 1),(4, 3, 10),(8, 2, 1),(3, 3, 10),(9, 2, 1),(2, 3, 10),(10, 2, 1)] : List T)[i]?.getD (0,0,0)
private def c10d2 (i : Nat) : T := ([(0, 3, 10),(1, 2, 10),(3, 1, 10),(6, 0, 10),(10, 10, 10),(4, 9, 10),(10, 8, 10),(6, 7, 10),(3, 6, 10),(1, 5, 10),(0, 4, 10),(0, 3, 10),(1, 2, 10),(3, 1, 10),(6, 0, 10),(10, 10, 10),(4, 9, 10),(10, 8, 10),(6, 7, 10),(3, 6, 10),(1, 5, 10),(0, 4, 10)] : List T)[i]?.getD (0,0,0)
private def c10d3 (i : Nat) : T := ([(1, 5, 10),(0, 4, 1),(0, 5, 10),(1, 4, 1),(10, 5, 10),(2, 4, 1),(9, 5, 10),(3, 4, 1),(8, 5, 10),(4, 4, 1),(7, 5, 10),(5, 4, 1),(6, 5, 10),(6, 4, 1),(5, 5, 10),(7, 4, 1),(4, 5, 10),(8, 4, 1),(3, 5, 10),(9, 4, 1),(2, 5, 10),(10, 4, 1)] : List T)[i]?.getD (0,0,0)
private def c10d4 (i : Nat) : T := ([(0, 5, 10),(1, 4, 10),(3, 3, 10),(6, 2, 10),(10, 1, 10),(4, 0, 10),(10, 10, 10),(6, 9, 10),(3, 8, 10),(1, 7, 10),(0, 6, 10),(0, 5, 10),(1, 4, 10),(3, 3, 10),(6, 2, 10),(10, 1, 10),(4, 0, 10),(10, 10, 10),(6, 9, 10),(3, 8, 10),(1, 7, 10),(0, 6, 10)] : List T)[i]?.getD (0,0,0)
private def c10d5 (i : Nat) : T := ([(1, 7, 10),(0, 6, 1),(0, 7, 10),(1, 6, 1),(10, 7, 10),(2, 6, 1),(9, 7, 10),(3, 6, 1),(8, 7, 10),(4, 6, 1),(7, 7, 10),(5, 6, 1),(6, 7, 10),(6, 6, 1),(5, 7, 10),(7, 6, 1),(4, 7, 10),(8, 6, 1),(3, 7, 10),(9, 6, 1),(2, 7, 10),(10, 6, 1)] : List T)[i]?.getD (0,0,0)
private def c10d6 (i : Nat) : T := ([(0, 7, 10),(1, 6, 10),(3, 5, 10),(6, 4, 10),(10, 3, 10),(4, 2, 10),(10, 1, 10),(6, 0, 10),(3, 10, 10),(1, 9, 10),(0, 8, 10),(0, 7, 10),(1, 6, 10),(3, 5, 10),(6, 4, 10),(10, 3, 10),(4, 2, 10),(10, 1, 10),(6, 0, 10),(3, 10, 10),(1, 9, 10),(0, 8, 10)] : List T)[i]?.getD (0,0,0)
private def c10d7 (i : Nat) : T := ([(1, 9, 10),(0, 8, 1),(0, 9, 10),(1, 8, 1),(10, 9, 10),(2, 8, 1),(9, 9, 10),(3, 8, 1),(8, 9, 10),(4, 8, 1),(7, 9, 10),(5, 8, 1),(6, 9, 10),(6, 8, 1),(5, 9, 10),(7, 8, 1),(4, 9, 10),(8, 8, 1),(3, 9, 10),(9, 8, 1),(2, 9, 10),(10, 8, 1)] : List T)[i]?.getD (0,0,0)
private def c10d8 (i : Nat) : T := ([(0, 9, 10),(1, 8, 10),(3, 7, 10),(6, 6, 10),(10, 5, 10),(4, 4, 10),(10, 3, 10),(6, 2, 10),(3, 1, 10),(1, 0, 10),(0, 10, 10),(0, 9, 10),(1, 8, 10),(3, 7, 10),(6, 6, 10),(10, 5, 10),(4, 4, 10),(10, 3, 10),(6, 2, 10),(3, 1, 10),(1, 0, 10),(0, 10, 10)] : List T)[i]?.getD (0,0,0)
private def c10d9 (i : Nat) : T := ([(1, 0, 10),(0, 10, 1),(0, 0, 10),(1, 10, 1),(10, 0, 10),(2, 10, 1),(9, 0, 10),(3, 10, 1),(8, 0, 10),(4, 10, 1),(7, 0, 10),(5, 10, 1),(6, 0, 10),(6, 10, 1),(5, 0, 10),(7, 10, 1),(4, 0, 10),(8, 10, 1),(3, 0, 10),(9, 10, 1),(2, 0, 10),(10, 10, 1)] : List T)[i]?.getD (0,0,0)
private def c10d10 (i : Nat) : T := ([(0, 0, 10),(1, 10, 10),(3, 9, 10),(6, 8, 10),(10, 7, 10),(4, 6, 10),(10, 5, 10),(6, 4, 10),(3, 3, 10),(1, 2, 10),(0, 1, 10),(0, 0, 10),(1, 10, 10),(3, 9, 10),(6, 8, 10),(10, 7, 10),(4, 6, 10),(10, 5, 10),(6, 4, 10),(3, 3, 10),(1, 2, 10),(0, 1, 10)] : List T)[i]?.getD (0,0,0)
private theorem cert1 (m : Nat) (hq : (sh m : ZMod 11) = (1:Nat)) : (C 10000000010 m : ZMod 11) = 0 := by
  have baseCase : Good 1 m (1,0,10) := by simp [Good,C,sh,dig] <;> decide
  have h0 : Good 9 m (5, 0, 10) := blockCert (start:=1) (d:=0) (h:=10) c1d0 (by decide) (by decide) (by decide) hq baseCase (by decide) 8 (by decide)
  have h1 : Good 99 m (6, 9, 10) := blockCert (start:=9) (d:=1) (h:=1) c1d1 (by decide) (by decide) (by decide) hq h0 (by decide) 90 (by decide)
  have h2 : Good 999 m (5, 9, 10) := blockCert (start:=99) (d:=2) (h:=10) c1d2 (by decide) (by decide) (by decide) hq h1 (by decide) 900 (by decide)
  have h3 : Good 9999 m (6, 7, 10) := blockCert (start:=999) (d:=3) (h:=1) c1d3 (by decide) (by decide) (by decide) hq h2 (by decide) 9000 (by decide)
  have h4 : Good 99999 m (5, 7, 10) := blockCert (start:=9999) (d:=4) (h:=10) c1d4 (by decide) (by decide) (by decide) hq h3 (by decide) 90000 (by decide)
  have h5 : Good 999999 m (6, 5, 10) := blockCert (start:=99999) (d:=5) (h:=1) c1d5 (by decide) (by decide) (by decide) hq h4 (by decide) 900000 (by decide)
  have h6 : Good 9999999 m (5, 5, 10) := blockCert (start:=999999) (d:=6) (h:=10) c1d6 (by decide) (by decide) (by decide) hq h5 (by decide) 9000000 (by decide)
  have h7 : Good 99999999 m (6, 3, 10) := blockCert (start:=9999999) (d:=7) (h:=1) c1d7 (by decide) (by decide) (by decide) hq h6 (by decide) 90000000 (by decide)
  have h8 : Good 999999999 m (5, 3, 10) := blockCert (start:=99999999) (d:=8) (h:=10) c1d8 (by decide) (by decide) (by decide) hq h7 (by decide) 900000000 (by decide)
  have h9 : Good 9999999999 m (6, 1, 10) := blockCert (start:=999999999) (d:=9) (h:=1) c1d9 (by decide) (by decide) (by decide) hq h8 (by decide) 9000000000 (by decide)
  have h10 : Good 10000000010 m (0, 0, 1) := blockCert (start:=9999999999) (d:=10) (h:=10) c1d10 (by decide) (by decide) (by decide) hq h9 (by decide) 11 (by decide)
  have e := h10.1
  change (C 10000000010 m : ZMod 11) = (0:Nat) + (0:Nat) * (m : ZMod 11) at e
  simpa only [Nat.cast_zero, zero_mul, add_zero] using e
private theorem cert10 (m : Nat) (hq : (sh m : ZMod 11) = (10:Nat)) : (C 10000000010 m : ZMod 11) = 0 := by
  have baseCase : Good 1 m (1,0,10) := by simp [Good,C,sh,dig] <;> decide
  have h0 : Good 9 m (1, 3, 10) := blockCert (start:=1) (d:=0) (h:=10) c10d0 (by decide) (by decide) (by decide) hq baseCase (by decide) 8 (by decide)
  have h1 : Good 99 m (0, 3, 10) := blockCert (start:=9) (d:=1) (h:=1) c10d1 (by decide) (by decide) (by decide) hq h0 (by decide) 90 (by decide)
  have h2 : Good 999 m (1, 5, 10) := blockCert (start:=99) (d:=2) (h:=10) c10d2 (by decide) (by decide) (by decide) hq h1 (by decide) 900 (by decide)
  have h3 : Good 9999 m (0, 5, 10) := blockCert (start:=999) (d:=3) (h:=1) c10d3 (by decide) (by decide) (by decide) hq h2 (by decide) 9000 (by decide)
  have h4 : Good 99999 m (1, 7, 10) := blockCert (start:=9999) (d:=4) (h:=10) c10d4 (by decide) (by decide) (by decide) hq h3 (by decide) 90000 (by decide)
  have h5 : Good 999999 m (0, 7, 10) := blockCert (start:=99999) (d:=5) (h:=1) c10d5 (by decide) (by decide) (by decide) hq h4 (by decide) 900000 (by decide)
  have h6 : Good 9999999 m (1, 9, 10) := blockCert (start:=999999) (d:=6) (h:=10) c10d6 (by decide) (by decide) (by decide) hq h5 (by decide) 9000000 (by decide)
  have h7 : Good 99999999 m (0, 9, 10) := blockCert (start:=9999999) (d:=7) (h:=1) c10d7 (by decide) (by decide) (by decide) hq h6 (by decide) 90000000 (by decide)
  have h8 : Good 999999999 m (1, 0, 10) := blockCert (start:=99999999) (d:=8) (h:=10) c10d8 (by decide) (by decide) (by decide) hq h7 (by decide) 900000000 (by decide)
  have h9 : Good 9999999999 m (0, 0, 10) := blockCert (start:=999999999) (d:=9) (h:=1) c10d9 (by decide) (by decide) (by decide) hq h8 (by decide) 9000000000 (by decide)
  have h10 : Good 10000000010 m (0, 0, 10) := blockCert (start:=9999999999) (d:=10) (h:=10) c10d10 (by decide) (by decide) (by decide) hq h9 (by decide) 11 (by decide)
  have e := h10.1
  change (C 10000000010 m : ZMod 11) = (0:Nat) + (0:Nat) * (m : ZMod 11) at e
  simpa only [Nat.cast_zero, zero_mul, add_zero] using e
private theorem qcase (k : ℕ) : (10 : ZMod 11)^k = 1 ∨ (10 : ZMod 11)^k = 10 := by
  induction k with
  | zero => simp
  | succ k ih => rcases ih with h|h <;> rw [pow_succ,h] <;> decide
private theorem left_le_cat (x y : ℕ) : x ≤ cat x y := by
  rw [catv]; have h : 1 ≤ sh y := Nat.one_le_pow _ _ (by decide)
  nlinarith

private theorem refutation : ¬ (∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, m < n ^ 2 ∧ Nat.Prime (C n m)) := by
  intro hp
  obtain ⟨m, _, hm⟩ := hp 10000000010 (by decide)
  have hz : (C 10000000010 m : ZMod 11) = 0 := by
    rcases qcase (dig m).length with h|h
    · apply cert1; simpa only [sh, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
    · apply cert10; simpa only [sh, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have he := (Nat.dvd_prime hm).mp hd
  have hlarge : 10000000010 ≤ C 10000000010 m :=
    (left_le_cat 10000000010 m).trans (left_le_cat _ (C 10000000009 m))
  omega
end OMA.S_oeis_a083660

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083660.main) := OMA.S_oeis_a083660.refutation
