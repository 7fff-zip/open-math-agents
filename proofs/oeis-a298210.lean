import OMAStatements.S_oeis_a298210

namespace OMA.S_oeis_a298210

private lemma y_le (n : ℕ) : y n ≤ y (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change y (n+1) ≤ 6 * y (n+1) - y n
    omega

private lemma pell_diff {K : Type*} [Field K] (s : K) (hs : s^2 = 2) (n : ℕ) :
    ((1+s)^2)^n - ((1-s)^2)^n = 2*s*(y n : K) := by
  have A : ((1+s)^2)^2 = 6*(1+s)^2-1 := by
    linear_combination (s^2 + 4*s + 2) * hs
  have B : ((1-s)^2)^2 = 6*(1-s)^2-1 := by
    linear_combination (s^2 - 4*s + 2) * hs
  induction n using Nat.twoStepInduction with
  | zero => simp [y]
  | one => simp [y]; ring
  | more n ih ih' =>
    have hi : y n ≤ 6 * y (n+1) := by have := y_le n; omega
    rw [show y (n+2) = 6*y (n+1)-y n from rfl, Nat.cast_sub hi, Nat.cast_mul]
    rw [pow_add _ n 2, pow_add _ n 2, A, B]
    push_cast
    rw [pow_succ ((1+s)^2) n, pow_succ ((1-s)^2) n] at ih'
    linear_combination 6 * ih' - ih

private lemma pow_iff {K : Type*} [Field K] (s : K) (hs : s^2 = 2) (ht : (2 : K) ≠ 0)
    (n : ℕ) : (((1+s)^4)^n = 1) ↔ (y n : K) = 0 := by
  have hprod : (1+s)^2 * (1-s)^2 = 1 := by
    calc
      _ = ((1+s)*(1-s))^2 := by ring
      _ = 1 := by rw [show (1+s)*(1-s) = -1 by linear_combination -hs]; ring
  have hprod' := congrArg (fun x : K => x^n) hprod
  rw [mul_pow, one_pow] at hprod'
  have h4 : (1+s)^4 = ((1+s)^2)^2 := by ring
  rw [h4, pow_right_comm, sq]
  have hdiff := pell_diff s hs n
  have hz : 2*s ≠ 0 := mul_ne_zero ht (by intro hz; simp [hz] at hs; exact ht hs.symm)
  constructor
  · intro h
    have hh : ((1+s)^2)^n = ((1-s)^2)^n := by
      apply mul_left_cancel₀ (show ((1+s)^2)^n ≠ 0 by intro hx; rw [hx, zero_mul] at h; exact zero_ne_one h)
      exact h.trans hprod'.symm
    rw [hh, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left hz
  · intro h
    rw [h, mul_zero, sub_eq_zero] at hdiff
    nth_rw 2 [hdiff]
    exact hprod'


private lemma order_data (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (0 < a p ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧ a p ∣ ((p - 1) / 2) ∧
      (p % 8 = 1 → a p ∣ ((p - 1) / 4)) ∨
      0 < a p ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ a p ∣ ((p + 1) / 2) ∧ (p % 8 = 3 → ¬ a p ∣ ((p + 1) / 4))) := by
  have hp := Fact.out (p := p.Prime)
  have hpodd := hp.odd_of_ne_two hp2
  have hmod : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hpgt := hp.two_le
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) zero_lt_two
  let α := 1 + s
  have htZ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hpgt)
  have ht : (2 : K) ≠ 0 := by
    have h := (algebraMap (ZMod p) K).injective.ne htZ
    simpa only [map_ofNat, map_zero] using h
  have hpow (n : ℕ) : ((α^4)^n = 1) ↔ p ∣ y n := by
    rw [pow_iff s hs ht]
    have h : algebraMap (ZMod p) K (y n : ZMod p) = (y n : K) := map_natCast (algebraMap (ZMod p) K) _
    rw [← h, map_eq_zero_iff _ (algebraMap (ZMod p) K).injective, ZMod.natCast_eq_zero_iff]
  have hchiZ : (2 : ZMod p) ^ (p/2) = (kr p : ZMod p) := by
    have h := (legendreSym.eq_pow (p := p) 2).symm
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at h
    have hm : p % 8 = 1 ∨ p % 8 = 7 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
    rcases hm with hm | hm | hm | hm <;> simpa [kr, hm, hmod] using h
  have hchi : (2 : K) ^ (p/2) = (kr p : K) := by
    simpa only [map_pow, map_ofNat, map_intCast] using congrArg (algebraMap (ZMod p) K) hchiZ
  have hsFrob : s^p = (kr p : K)*s := by
    calc
      s^p = s^(2*(p/2)+1) := by congr 1; omega
      _ = (kr p : K)*s := by rw [pow_succ, pow_mul, hs, hchi]
  have halpha : α^p = 1+(kr p : K)*s := by
    change (1+s)^p = _
    rw [add_pow_char, one_pow, hsFrob]
  have hnorm : α*(1-s) = -1 := by dsimp [α]; linear_combination -hs
  have hα : α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm
    exact neg_ne_zero.mpr one_ne_zero hnorm.symm
  have a_eq {m : ℕ} (hm : 0 < m) (hm' : (α^4)^m=1) :
      a p = orderOf (α^4) := by
    have hd : 0 < orderOf (α^4) := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hm'⟩).orderOf_pos
    have hmem : orderOf (α ^ 4) ∈ {k : ℕ | 0 < k ∧ p ∣ y k} :=
      ⟨hd, (hpow _).mp (pow_orderOf_eq_one _)⟩
    have haMem := Nat.sInf_mem (show ({k : ℕ | 0 < k ∧ p ∣ y k} : Set ℕ).Nonempty from ⟨_, hmem⟩)
    exact le_antisymm (Nat.sInf_le hmem)
      (Nat.le_of_dvd haMem.1 (orderOf_dvd_of_pow_eq_one ((hpow _).mpr haMem.2)))
  by_cases hkr : p % 8 = 1 ∨ p % 8 = 7
  · left
    have hn : α^(p-1) = 1 := by
      have heq : α^(p-1)*α = α := by
        rw [← pow_succ, show p-1+1 = p by omega, halpha, kr, if_pos hkr]
        simp [α]
      exact mul_right_cancel₀ hα (heq.trans (one_mul _).symm)
    have hq : (α^4)^((p-1)/2) = 1 := by
      rw [← pow_mul, show 4*((p-1)/2) = (p-1)*2 by omega, pow_mul, hn, one_pow]
    have he := a_eq (m := (p-1)/2) (by omega) hq
    refine ⟨?_, hkr, by rw [he]; exact orderOf_dvd_of_pow_eq_one hq, ?_⟩
    · exact (Nat.sInf_mem (show ({k : ℕ | 0 < k ∧ p ∣ y k} : Set ℕ).Nonempty
        from ⟨_, by exact ⟨by omega, (hpow _).mp hq⟩⟩)).1
    · intro hm
      rw [he]
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, show 4*((p-1)/4) = p-1 by omega, hn]
  · right
    have hkr' : p % 8 = 3 ∨ p % 8 = 5 := by omega
    have hn : α^(p+1) = -1 := by
      rw [pow_succ', halpha, kr, if_neg hkr, if_pos hkr']
      push_cast
      rw [neg_one_mul, ← sub_eq_add_neg, hnorm]
    have hq : (α^4)^((p+1)/2) = 1 := by
      rw [← pow_mul, show 4*((p+1)/2) = (p+1)*2 by omega, pow_mul, hn]
      ring
    have he := a_eq (m := (p+1)/2) (by omega) hq
    refine ⟨?_, hkr', by rw [he]; exact orderOf_dvd_of_pow_eq_one hq, ?_⟩
    · exact (Nat.sInf_mem (show ({k : ℕ | 0 < k ∧ p ∣ y k} : Set ℕ).Nonempty
        from ⟨_, by exact ⟨by omega, (hpow _).mp hq⟩⟩)).1
    · intro hm hd
      rw [he] at hd
      obtain ⟨k, hk⟩ := hd
      have hh : (α^4)^((p+1)/4) = 1 := by rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
      rw [← pow_mul, show 4*((p+1)/4) = p+1 by omega, hn] at hh
      apply ht
      linear_combination -hh


private lemma quot_eq {n d k : ℕ} (hd : 0 < d) (he : n = d*k) :
    (n : ℤ) / (d : ℤ) = (k : ℤ) := by
  rw [he, Nat.cast_mul, Int.mul_ediv_cancel_left _ (by positivity)]

private lemma quot_mod4 {n d : ℕ} (hd : 0 < d) (he : n % 2 = 0) (hh : d ∣ n/2)
    (hn : n % 4 = 2 ∨ ¬ d ∣ n/4) : ((n : ℤ) / (d : ℤ)) % 4 = 2 := by
  obtain ⟨k, hk⟩ := hh
  have hnk : n = d*(2*k) := by
    calc
      n = 2*(n/2) := by omega
      _ = _ := by rw [hk]; ring
  have hodd : k % 2 = 1 := by
    by_contra hg
    have hk' : k = 2*(k/2) := by omega
    have hn' : n = 4*(d*(k/2)) := by
      calc
        n = d*(2*k) := hnk
        _ = d*(2*(2*(k/2))) := by nth_rw 1 [hk']
        _ = _ := by ring
    rcases hn with hn | hn
    · omega
    · exact hn ⟨k/2, by omega⟩
  rw [quot_eq hd hnk, Nat.cast_mul, Nat.cast_two]
  omega

private lemma a_two : a 2 = 1 := by
  have h : 1 ∈ {k : ℕ | 0 < k ∧ 2 ∣ y k} := by decide
  exact le_antisymm (Nat.sInf_le h)
    (Nat.sInf_mem (show ({k : ℕ | 0 < k ∧ 2 ∣ y k} : Set ℕ).Nonempty from ⟨1,h⟩)).1

private lemma cast_kr_split {p : ℕ} (hp : 2 ≤ p) (h : p % 8 = 1 ∨ p % 8 = 7) :
    (p : ℤ) - kr p = ((p-1 : ℕ) : ℤ) := by
  rw [kr, if_pos h]
  omega

private lemma cast_kr_nonsplit {p : ℕ} (h : p % 8 = 3 ∨ p % 8 = 5) :
    (p : ℤ) - kr p = ((p+1 : ℕ) : ℤ) := by
  rw [kr, if_neg (by omega), if_pos h]
  push_cast
  ring

theorem result :
    (∀ p : ℕ, p.Prime → p % 24 ∈ ({2, 3, 5, 7, 11, 13, 19, 23} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) % 4 = 2) ∧
    (∀ p : ℕ, p.Prime → ((p - 1) / 2).Prime → p % 24 ∈ ({7, 23} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) = 2) ∧
    (∀ p : ℕ, p.Prime → p % 24 ∈ ({1, 17} : Finset ℕ) →
      ((p : ℤ) - kr p) / (a p : ℤ) % 4 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    by_cases hp2 : p = 2
    · subst p
      rw [a_two]
      decide
    let : Fact p.Prime := ⟨hp⟩
    have hpge := hp.two_le
    rcases order_data p hp2 with ⟨ha, h, hd, _⟩ | ⟨ha, h, hd, hn⟩
    · rw [cast_kr_split hpge h]
      exact quot_mod4 ha (by omega) hd (Or.inl (by omega))
    · rw [cast_kr_nonsplit h]
      apply quot_mod4 ha (by omega) hd
      rcases h with h | h
      · exact Or.inr (hn h)
      · exact Or.inl (by omega)
  · intro p hp hq hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h7 : p % 8 = 7 := by omega
    let : Fact p.Prime := ⟨hp⟩
    have hpge := hp.two_le
    rcases order_data p (by omega) with ⟨ha, h, hd, _⟩ | ⟨_, h, _, _⟩
    · have hne : a p ≠ 1 := by
        have hne : ({k : ℕ | 0 < k ∧ p ∣ y k} : Set ℕ).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          simp [a, hempty, Nat.sInf_empty] at ha
        have hmem : 0 < a p ∧ p ∣ y (a p) := Nat.sInf_mem hne
        intro he
        rw [he] at hmem
        have htwo : p ∣ 2 := hmem.2
        have hle := Nat.le_of_dvd (by decide : 0 < 2) htwo
        omega
      have he := (hq.eq_one_or_self_of_dvd (a p) hd).resolve_left hne
      rw [cast_kr_split hpge h]
      exact quot_eq ha (show p-1 = a p*2 by omega)
    · omega
  · intro p hp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h1 : p % 8 = 1 := by omega
    let : Fact p.Prime := ⟨hp⟩
    have hpge := hp.two_le
    rcases order_data p (by omega) with ⟨ha, h, _, hd⟩ | ⟨_, h, _, _⟩
    · obtain ⟨k, hk⟩ := hd h1
      have hn : p-1 = a p * (4*k) := by
        have : p-1 = 4*(a p*k) := by omega
        rw [this]
        ring
      rw [cast_kr_split hpge h, quot_eq ha hn, Nat.cast_mul, Nat.cast_ofNat]
      omega
    · omega

end OMA.S_oeis_a298210

theorem OMA.solution : type_of% @OMA.S_oeis_a298210.main := OMA.S_oeis_a298210.result
