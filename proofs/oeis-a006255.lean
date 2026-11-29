import OMAStatements.S_oeis_a006255

/-!
A006255 from the published Graham-sequence construction.
Granville and Selfridge's interior case uses a square product with four
factors when distinct and with a shorter product in the two coincidences.
The boundary case uses the odd-cycle certificates and finite exceptional
witnesses published at
https://github.com/kolinhuang0427/open-math-results/blob/8c1bb3ab2f2fa87735d4e5db802d3c4ede8532a5/targets/oeis-A006255/PROOF.md .
The proof below checks the rational shifts, congruence coverage, distinctness,
and all square-product witnesses in Lean.
-/

namespace GrahamBase

open OMA.S_oeis_a006255 (b grahamSeq squarefreePart greatestPrimeFactor)

def HasWitness (n m : ℕ) : Prop :=
  ∃ s : Finset ℕ, n ∈ s ∧ m ∈ s ∧ (∀ x ∈ s, n ≤ x ∧ x ≤ m) ∧ IsSquare (∏ x ∈ s, x)

theorem kernel_dvd (n : ℕ) : squarefreePart n ∣ n := by
  unfold squarefreePart
  exact (Finset.prod_dvd_prod_of_dvd _ _ (by intro p hp; split_ifs <;> simp)).trans
    (Nat.prod_primeFactors_dvd n)

theorem recoverPrime (n : ℕ) (hn : 0 < n) (h : 2*n ≤ (b n)^2) :
    (b n).Prime ∧ b n ∣ n := by
  have hne : b n ≠ 1 := by
    intro hw
    rw [hw] at h
    omega
  let s := (squarefreePart n).primeFactors
  have hs : s.Nonempty := by
    by_contra h0
    have h0' := Finset.not_nonempty_iff_eq_empty.mp h0
    apply hne
    change max 1 (s.sup id) = 1
    simp [h0']
  obtain ⟨p,hp,hpeq⟩ := Finset.sup_mem_of_nonempty (f := id) hs
  change p = s.sup id at hpeq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he : b n = p := by
    change max 1 (s.sup id) = p
    rw [← hpeq, max_eq_right hprime.one_lt.le]
  rw [he]
  exact ⟨hprime, hd.trans (kernel_dvd n)⟩

theorem least_bound {n p k j : ℕ} (hp : p.Prime) (hn : n = k*p) (hk : k < p)
    (hk0 : 0 < k) (hw : HasWitness n j) : (k+1)*p ≤ j := by
  obtain ⟨s, hns, _, hrange, hsq⟩ := hw
  have hd : p ∣ ∏ x ∈ s, x :=
    (show p ∣ n by rw [hn]; exact dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem id hns)
  obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hpq : p ∣ q := hp.dvd_of_dvd_pow (hq ▸ hd)
  have hd2 : p^2 ∣ ∏ x ∈ s, x := by
    rw [hq]
    exact pow_dvd_pow_of_dvd hpq _
  have hcancel : p * p ∣ p * (k * ∏ x ∈ s.erase n, x) := by
    have hprod : p * (k * ∏ x ∈ s.erase n, x) = ∏ x ∈ s, x := calc
      _ = (k*p) * (∏ x ∈ s.erase n, x) := by ring
      _ = n * (∏ x ∈ s.erase n, x) := by rw [← hn]
      _ = _ := Finset.mul_prod_erase s (fun x => x) hns
    rw [hprod, ← pow_two]
    exact hd2
  have hpdvd := Nat.dvd_of_mul_dvd_mul_left hp.pos hcancel
  have hknd : ¬ p ∣ k := by
    intro hpk
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd hk0 hpk)) hk
  have hpds := (hp.dvd_mul.mp hpdvd).resolve_left hknd
  obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpds
  have hxn : n < x := lt_of_le_of_ne (hrange x (Finset.mem_of_mem_erase hx)).1
    (Ne.symm (Finset.ne_of_mem_erase hx))
  have hxj := (hrange x (Finset.mem_of_mem_erase hx)).2
  obtain ⟨u, rfl⟩ := hpx
  have hku : k < u := (Nat.mul_lt_mul_right hp.pos).mp (by simpa [hn,mul_comm] using hxn)
  exact (Nat.mul_le_mul_right _ (by omega : k+1 ≤ u)).trans (by simpa [mul_comm] using hxj)

theorem graham_eq_of_witness {k p : ℕ} (hp : p.Prime) (hk : k < p) (hk0 : 0 < k)
    (hw : HasWitness (k*p) ((k+1)*p)) : grahamSeq (k*p) = (k+1)*p := by
  unfold grahamSeq
  apply IsLeast.csInf_eq
  exact ⟨hw, fun _ h => least_bound hp rfl hk hk0 h⟩

theorem attach_endpoints {k p : ℕ} {S : Finset ℕ} {w : ℕ} (hp : 0 < p)
    (hrange : ∀ x ∈ S, k*p < x ∧ x < (k+1)*p)
    (hprod : (∏ x ∈ S, x) = k*(k+1)*w^2) : HasWitness (k*p) ((k+1)*p) := by
  have hn : k*p < (k+1)*p := Nat.mul_lt_mul_of_pos_right (by omega) hp
  let n := k*p
  let M := (k+1)*p
  have hns : n ∉ S := fun h => (not_lt_of_ge le_rfl) (hrange n h).1
  have hMs : M ∉ S := fun h => (not_lt_of_ge le_rfl) (hrange M h).2
  have hnd : n ≠ M := hn.ne
  refine ⟨insert n (insert M S), by simp [n], by simp [M], ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, hn.le⟩
    · exact ⟨hn.le, le_rfl⟩
    · exact ⟨(hrange x hx).1.le, (hrange x hx).2.le⟩
  · refine (isSquare_iff_exists_sq _).2 ⟨k*(k+1)*p*w, ?_⟩
    rw [Finset.prod_insert (by simp [hnd,hns]), Finset.prod_insert hMs, hprod]
    dsimp [n,M]
    ring

end GrahamBase

namespace GrahamInterior

/-- Granville and Selfridge's four-factor witness, including the two coincidence cases. -/
theorem witness (k m : ℕ) (hk : 1 ≤ k) (hm : k < m) :
    ∃ S : Finset ℕ, (∀ x ∈ S, k*(2*m+1) < x ∧ x < (k+1)*(2*m+1)) ∧
      ∃ w : ℕ, (∏ x ∈ S, x) = k*(k+1)*w^2 := by
  let x₁ := 2*k*(m+1)
  let x₂ := (2*k+1)*m
  let x₃ := (2*k+1)*(m+1)
  let x₄ := 2*(k+1)*m
  have h₁ : k*(2*m+1) < x₁ ∧ x₁ < (k+1)*(2*m+1) := by
    dsimp [x₁]
    constructor <;> nlinarith
  have h₂ : k*(2*m+1) < x₂ ∧ x₂ < (k+1)*(2*m+1) := by
    dsimp [x₂]
    constructor <;> nlinarith
  have h₃ : k*(2*m+1) < x₃ ∧ x₃ < (k+1)*(2*m+1) := by
    dsimp [x₃]
    constructor <;> nlinarith
  have h₄ : k*(2*m+1) < x₄ ∧ x₄ < (k+1)*(2*m+1) := by
    dsimp [x₄]
    constructor <;> nlinarith
  by_cases hc : m = 2*k
  · refine ⟨{x₄}, ?_, 2, ?_⟩
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact h₄
    · rw [Finset.prod_singleton]
      dsimp [x₄]
      rw [hc]
      ring
  by_cases hc' : m = 2*k+1
  · refine ⟨{x₁}, ?_, 2, ?_⟩
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact h₁
    · rw [Finset.prod_singleton]
      dsimp [x₁]
      rw [hc']
      ring
  have h12 : x₁ ≠ x₂ := by
    intro h
    apply hc
    dsimp [x₁, x₂] at h
    nlinarith
  have h34 : x₃ ≠ x₄ := by
    intro h
    apply hc'
    dsimp [x₃, x₄] at h
    nlinarith
  let middle := k*(2*m+1)+m
  have l₁ : x₁ < middle := by dsimp [x₁, middle]; nlinarith
  have l₂ : x₂ < middle := by dsimp [x₂, middle]; nlinarith
  have l₃ : middle < x₃ := by dsimp [x₃, middle]; nlinarith
  have l₄ : middle < x₄ := by dsimp [x₄, middle]; nlinarith
  have h13 : x₁ ≠ x₃ := (l₁.trans l₃).ne
  have h14 : x₁ ≠ x₄ := (l₁.trans l₄).ne
  have h23 : x₂ ≠ x₃ := (l₂.trans l₃).ne
  have h24 : x₂ ≠ x₄ := (l₂.trans l₄).ne
  refine ⟨{x₁,x₂,x₃,x₄}, ?_, 2*m*(m+1)*(2*k+1), ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  · rw [Finset.prod_insert (by simpa [h12,h13,h14]),
        Finset.prod_insert (by simpa [h23,h24]),
        Finset.prod_insert (by simpa [h34]),
        Finset.prod_singleton]
    dsimp [x₁,x₂,x₃,x₄]
    ring

end GrahamInterior

namespace GrahamBase

open OMA.S_oeis_a006255 (b grahamSeq)

theorem solve_from_boundary
    (boundary : ∀ m : ℕ, (2*m+1).Prime →
      m*(2*m+1) ≠ 3 → m*(2*m+1) ≠ 10 → m*(2*m+1) ≠ 171 →
      HasWitness (m*(2*m+1)) ((m+1)*(2*m+1))) :
    ∀ n : ℕ, 0 < n → 2*n ≤ (b n)^2 → n ≠ 2 → n ≠ 3 → n ≠ 10 → n ≠ 171 →
      grahamSeq n = n + b n := by
  intro n hn h h₂ h₃ h₁₀ h₁₇₁
  let p := b n
  obtain ⟨hp, ⟨k, hkp⟩⟩ := recoverPrime n hn h
  change n = p*k at hkp
  have hnEq : n = k*p := by rw [hkp, mul_comm]
  have hk0 : 0 < k := by
    by_contra! hk
    have hkz : k = 0 := by omega
    simp [hkp,hkz] at hn
  have hmul : (2*k)*p ≤ p*p := by
    change 2*n ≤ p^2 at h
    simpa only [hnEq, pow_two, mul_assoc] using h
  have h2k := Nat.le_of_mul_le_mul_right hmul hp.pos
  have hklt : k < p := by omega
  have hp2 : p ≠ 2 := by
    intro he
    have hk : k = 1 := by omega
    apply h₂
    rw [hnEq, hk, he]
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two hp2
  have hm' : p = 2*m+1 := hm
  have hkm : k ≤ m := by omega
  have hw : HasWitness (k*p) ((k+1)*p) := by
    by_cases hlt : k < m
    · obtain ⟨S,hS,w,hW⟩ := GrahamInterior.witness k m hk0 hlt
      exact attach_endpoints (k := k) (p := p) hp.pos (by rw [hm']; exact hS) hW
    · have he : k = m := by omega
      have hnm : n = m*(2*m+1) := by rw [hnEq, he, hm']
      rw [he,hm']
      exact boundary m (hm' ▸ hp) (hnm ▸ h₃) (hnm ▸ h₁₀) (hnm ▸ h₁₇₁)
  calc
    grahamSeq n = grahamSeq (k*p) := congrArg grahamSeq hnEq
    _ = (k+1)*p := graham_eq_of_witness hp hklt hk0 hw
    _ = n + b n := by
      change (k+1)*p = n+p
      rw [hnEq]
      ring

end GrahamBase

namespace GrahamBoundary

/-- In an odd cycle each vertex occurs exactly twice in the edge product. -/
theorem cycle_square {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (y : ι → ℚ) (k : ℕ)
    (hk : Fintype.card ι = 2*k+1) :
    IsSquare (2 * ∏ i, 2 * y i * y (e i)) := by
  refine (isSquare_iff_exists_sq _).2 ⟨2^(k+1) * ∏ i, y i, ?_⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Equiv.prod_comp e y, hk]
  rw [show 2*k+1 = k+k+1 by omega, pow_succ (2 : ℚ) (k+k), pow_add (2 : ℚ) k k,
    pow_succ (2 : ℚ) k]
  ring

/-- The two endpoints and the central term absorb the factor of two in the edge product. -/
theorem endpoints_square (m p c : ℕ) (hc : IsSquare (2 * (c : ℚ))) :
    IsSquare ((m*p)*((m+1)*p)*(2*m*(m+1))*c) := by
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hc
  apply Rat.isSquare_natCast_iff.mp
  refine (isSquare_iff_exists_sq _).2 ⟨(m : ℚ) * (m+1) * p * w, ?_⟩
  push_cast
  calc
    _ = ((m : ℚ) * (m+1) * p)^2 * (2 * c) := by ring
    _ = _ := by rw [hw]; ring

/-- An integer point on a progression gives an integer value of each affine offset. -/
theorem affine_of_progression (a b : ℚ) (D r : ℕ) (step base : ℤ)
    (hs : a * D = step) (hb : a * r + b = base) (t : ℕ) :
    a * ((D : ℚ) * t + r) + b = ((step * (t : ℤ) + base : ℤ) : ℚ) := by
  push_cast
  calc
    _ = (a * D) * t + (a * r + b) := by ring
    _ = _ := by rw [hs,hb]

theorem affine_positive {a b : ℤ} {q₀ q : ℕ} (hq : q₀ ≤ q)
    (ha : 0 ≤ a) (hb : 0 < a*q₀+b) : 0 < a*q+b := by
  have hq' : (q₀ : ℤ) ≤ q := by exact_mod_cast hq
  linarith [mul_le_mul_of_nonneg_left hq' ha]

def AvoidsZero (a b : ℤ) (q₀ : ℕ) : Prop :=
  (a = 0 ∧ b ≠ 0) ∨ (¬ a ∣ b) ∨
    (0 ≤ a ∧ 0 < a*q₀+b) ∨ (a ≤ 0 ∧ a*q₀+b < 0)

instance (a b : ℤ) (q₀ : ℕ) : Decidable (AvoidsZero a b q₀) := by
  unfold AvoidsZero
  infer_instance

theorem affine_ne_zero {a b : ℤ} {q₀ q : ℕ} (hq : q₀ ≤ q) (h : AvoidsZero a b q₀) :
    a*q+b ≠ 0 := by
  rcases h with h | h | h | h
  · simpa [h.1] using h.2
  · intro h0
    apply h
    refine ⟨-(q : ℤ), ?_⟩
    linarith [show a*(-(q : ℤ)) = -(a*q) by ring]
  · exact (affine_positive hq h.1 h.2).ne'
  · have hneg : 0 < -a*q + -b :=
      affine_positive hq (neg_nonneg.mpr h.1) (by linarith [h.2] : 0 < -a*q₀ + -b)
    linarith

end GrahamBoundary

namespace GrahamRow

open GrahamBase GrahamBoundary

structure Point where
  shift : ℚ
  step : ℤ
  base : ℤ

structure Row where
  modulus : ℕ
  residue : ℕ
  threshold : ℕ
  halfLength : ℕ
  points : List Point

def Valid (row : Row) : Prop :=
  row.points.length = 2 * row.halfLength + 1 ∧
  (∀ i : Fin row.points.length,
    let a := row.points[i]
    let b := row.points[finRotate row.points.length i]
    let slope := 2 * (a.shift + b.shift)
    let offset := 2 * a.shift * b.shift
    slope * row.modulus = a.step ∧
    slope * row.residue + offset = a.base ∧
    0 ≤ a.step - (row.modulus : ℤ) ∧
    0 < (a.step - (row.modulus : ℤ)) * (row.threshold : ℤ) + (a.base - (row.residue : ℤ)) ∧
    0 ≤ 3 * (row.modulus : ℤ) - a.step ∧
    0 < (3 * (row.modulus : ℤ) - a.step) * (row.threshold : ℤ) + (3 * (row.residue : ℤ) + 1 - a.base) ∧
    AvoidsZero (a.step - 2 * (row.modulus : ℤ)) (a.base - 2 * (row.residue : ℤ)) row.threshold) ∧
  (∀ i j : Fin row.points.length, i < j →
    AvoidsZero (row.points[i].step - row.points[j].step)
      (row.points[i].base - row.points[j].base) row.threshold)

instance (row : Row) : Decidable (Valid row) := by unfold Valid; infer_instance

theorem witness (row : Row) (good : Valid row) (q : ℕ) (hq : row.threshold ≤ q)
    (m : ℕ) (hm : m = row.modulus * q + row.residue) (hm0 : 0 < m) :
    HasWitness (m * (2*m+1)) ((m+1) * (2*m+1)) := by
  let I := Fin row.points.length
  let e := finRotate row.points.length
  let a : I → Point := fun i => row.points[i]
  let y : I → ℚ := fun i => m + (a i).shift
  let d : I → ℤ := fun i => (a i).step * (q : ℤ) + (a i).base
  let x : I → ℕ := fun i => (2*(m : ℤ)^2+d i).toNat
  let center := 2*m*(m+1)
  let lo := m*(2*m+1)
  let hi := (m+1)*(2*m+1)
  have hmz : (m : ℤ) = (row.modulus : ℤ) * (q : ℤ) + (row.residue : ℤ) := by exact_mod_cast hm
  have hmq : (m : ℚ) = (row.modulus : ℚ) * (q : ℚ) + (row.residue : ℚ) := by exact_mod_cast hm
  have hdlo (i : I) : (m : ℤ) < d i := by
    have hv := good.2.1 i
    have hpos := affine_positive hq hv.2.2.1 hv.2.2.2.1
    dsimp [d, a]
    rw [hmz]
    linarith only [hpos]
  have hdhi (i : I) : d i < 3*(m : ℤ)+1 := by
    have hv := good.2.1 i
    have hpos := affine_positive hq hv.2.2.2.2.1 hv.2.2.2.2.2.1
    dsimp [d, a]
    rw [hmz]
    linarith only [hpos]
  have hx_cast (i : I) : (x i : ℤ) = 2*(m : ℤ)^2+d i := by
    change (((2*(m : ℤ)^2+d i).toNat : ℕ) : ℤ) = _
    apply Int.toNat_of_nonneg
    have h0 : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
    nlinarith [hdlo i, sq_nonneg (m : ℤ)]
  have hxlo (i : I) : lo < x i := by
    apply (Nat.cast_lt (α := ℤ)).mp
    dsimp [lo]
    rw [hx_cast]
    nlinarith only [hdlo i]
  have hxhi (i : I) : x i < hi := by
    apply (Nat.cast_lt (α := ℤ)).mp
    dsimp [hi]
    rw [hx_cast]
    nlinarith only [hdhi i]
  have hxc (i : I) : x i ≠ center := by
    intro h
    have he : (x i : ℤ) = (center : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [hx_cast] at he
    dsimp [center, d, a] at he
    have hv := good.2.1 i
    apply affine_ne_zero hq hv.2.2.2.2.2.2
    calc
      _ = (row.points[i].step * (q : ℤ) + row.points[i].base) - 2*(m : ℤ) := by rw [hmz]; ring
      _ = 0 := by nlinarith only [he]
  have hxinj : Function.Injective x := by
    have forward {i j : I} (hij : i < j) (h : x i = x j) : False := by
      have he : (x i : ℤ) = (x j : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
      rw [hx_cast, hx_cast] at he
      dsimp [d, a] at he
      exact affine_ne_zero hq (good.2.2 i j hij) (by linarith only [he])
    intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (forward hlt h).elim
    · exact he
    · exact (forward hgt h.symm).elim
  have hxr (i : I) : (x i : ℚ) = 2 * y i * y (e i) := by
    have hv := good.2.1 i
    have hA := affine_of_progression _ _ _ _ _ _ hv.1 hv.2.1 q
    rw [← hmq] at hA
    have hxi := congrArg (fun t : ℤ => (t : ℚ)) (hx_cast i)
    push_cast at hxi hA
    dsimp [y, a, e, d] at hxi ⊢
    push_cast at hxi
    calc
      _ = 2*(m : ℚ)^2 + ((row.points[i].step : ℚ) * q + row.points[i].base) := hxi
      _ = _ := by rw [← hA]; ring
  let S := Finset.univ.image x
  have hrange (n : ℕ) (hn : n ∈ S) : lo < n ∧ n < hi := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hxlo i, hxhi i⟩
  have hz : center ∉ S := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact hxc i hi
  have hlo : lo < center := by dsimp [lo, center]; nlinarith
  have hhi : center < hi := by dsimp [center, hi]; nlinarith
  have hnS : lo ∉ S := fun h => (hrange _ h).1.false
  have hMS : hi ∉ S := fun h => (hrange _ h).2.false
  have hcycle : IsSquare (2 * (↑(∏ i ∈ S, i) : ℚ)) := by
    unfold S
    rw [Finset.prod_image (fun _ _ _ _ h => hxinj h)]
    push_cast
    simp_rw [hxr]
    exact cycle_square e y row.halfLength (by simpa [I] using good.1)
  change HasWitness lo hi
  refine ⟨insert lo (insert hi (insert center S)), by simp,
    by simp, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert] at hn
    rcases hn with rfl | rfl | rfl | hn
    · exact ⟨le_rfl, (hlo.trans hhi).le⟩
    · exact ⟨(hlo.trans hhi).le, le_rfl⟩
    · exact ⟨hlo.le, hhi.le⟩
    · exact ⟨(hrange _ hn).1.le, (hrange _ hn).2.le⟩
  · rw [Finset.prod_insert (by simp [hnS, hlo.ne, (hlo.trans hhi).ne]),
      Finset.prod_insert (by simp [hMS, hhi.ne']), Finset.prod_insert hz]
    rw [← mul_assoc, ← mul_assoc]
    exact endpoints_square m (2*m+1) (∏ i ∈ S, i) hcycle

end GrahamRow

namespace GrahamRow

def rows : List Row := [
  ⟨6, 0, 1, 1, [⟨(2 : ℚ)/3, 8, 0⟩, ⟨(0 : ℚ)/1, 9, 0⟩, ⟨(3 : ℚ)/4, 17, 1⟩]⟩,
  ⟨6, 5, 0, 1, [⟨(1 : ℚ)/3, 16, 14⟩, ⟨(1 : ℚ)/1, 15, 13⟩, ⟨(1 : ℚ)/4, 7, 6⟩]⟩,
  ⟨30, 3, 1, 1, [⟨(1 : ℚ)/3, 65, 7⟩, ⟨(3 : ℚ)/4, 81, 9⟩, ⟨(3 : ℚ)/5, 56, 6⟩]⟩,
  ⟨30, 26, 0, 1, [⟨(2 : ℚ)/3, 55, 48⟩, ⟨(1 : ℚ)/4, 39, 34⟩, ⟨(2 : ℚ)/5, 64, 56⟩]⟩,
  ⟨30, 14, 0, 1, [⟨(1 : ℚ)/6, 70, 33⟩, ⟨(1 : ℚ)/1, 84, 40⟩, ⟨(2 : ℚ)/5, 34, 16⟩]⟩,
  ⟨30, 15, 0, 1, [⟨(5 : ℚ)/6, 50, 25⟩, ⟨(0 : ℚ)/1, 36, 18⟩, ⟨(3 : ℚ)/5, 86, 44⟩]⟩,
  ⟨60, 20, 0, 1, [⟨(5 : ℚ)/8, 75, 25⟩, ⟨(0 : ℚ)/1, 96, 32⟩, ⟨(4 : ℚ)/5, 171, 58⟩]⟩,
  ⟨60, 39, 0, 1, [⟨(3 : ℚ)/8, 165, 108⟩, ⟨(1 : ℚ)/1, 144, 94⟩, ⟨(1 : ℚ)/5, 69, 45⟩]⟩,
  ⟨210, 8, 1, 1, [⟨(3 : ℚ)/4, 483, 19⟩, ⟨(2 : ℚ)/5, 408, 16⟩, ⟨(4 : ℚ)/7, 555, 22⟩]⟩,
  ⟨210, 201, 0, 1, [⟨(1 : ℚ)/4, 357, 342⟩, ⟨(3 : ℚ)/5, 432, 414⟩, ⟨(3 : ℚ)/7, 285, 273⟩]⟩,
  ⟨210, 51, 1, 3, [⟨(3 : ℚ)/7, 222, 54⟩, ⟨(1 : ℚ)/10, 522, 127⟩, ⟨(8 : ℚ)/7, 228, 54⟩, ⟨(-3 : ℚ)/5, 378, 90⟩, ⟨(3 : ℚ)/2, 510, 123⟩, ⟨(-2 : ℚ)/7, 216, 52⟩, ⟨(4 : ℚ)/5, 516, 126⟩]⟩,
  ⟨210, 158, 0, 3, [⟨(4 : ℚ)/7, 618, 466⟩, ⟨(9 : ℚ)/10, 318, 239⟩, ⟨(-1 : ℚ)/7, 612, 460⟩, ⟨(8 : ℚ)/5, 462, 346⟩, ⟨(-1 : ℚ)/2, 330, 247⟩, ⟨(9 : ℚ)/7, 624, 470⟩, ⟨(1 : ℚ)/5, 324, 244⟩]⟩,
  ⟨420, 68, 0, 4, [⟨(2 : ℚ)/5, 966, 157⟩, ⟨(3 : ℚ)/4, 630, 102⟩, ⟨(0 : ℚ)/1, 1155, 187⟩, ⟨(11 : ℚ)/8, 483, 76⟩, ⟨(-4 : ℚ)/5, 708, 112⟩, ⟨(23 : ℚ)/14, 1100, 177⟩, ⟨(-1 : ℚ)/3, 560, 90⟩, ⟨(1 : ℚ)/1, 1120, 182⟩, ⟨(1 : ℚ)/3, 616, 100⟩]⟩,
  ⟨420, 351, 0, 4, [⟨(3 : ℚ)/5, 714, 597⟩, ⟨(1 : ℚ)/4, 1050, 878⟩, ⟨(1 : ℚ)/1, 525, 438⟩, ⟨(-3 : ℚ)/8, 1197, 999⟩, ⟨(9 : ℚ)/5, 972, 810⟩, ⟨(-9 : ℚ)/14, 580, 483⟩, ⟨(4 : ℚ)/3, 1120, 936⟩, ⟨(0 : ℚ)/1, 560, 468⟩, ⟨(2 : ℚ)/3, 1064, 890⟩]⟩,
  ⟨420, 69, 0, 1, [⟨(2 : ℚ)/7, 1080, 178⟩, ⟨(1 : ℚ)/1, 1092, 180⟩, ⟨(3 : ℚ)/10, 492, 81⟩]⟩,
  ⟨420, 350, 0, 1, [⟨(5 : ℚ)/7, 600, 500⟩, ⟨(0 : ℚ)/1, 588, 490⟩, ⟨(7 : ℚ)/10, 1188, 991⟩]⟩,
  ⟨420, 81, 1, 6, [⟨(1 : ℚ)/5, 1128, 218⟩, ⟨(8 : ℚ)/7, 540, 103⟩, ⟨(-1 : ℚ)/2, 1140, 218⟩, ⟨(13 : ℚ)/7, 552, 102⟩, ⟨(-6 : ℚ)/5, 1152, 216⟩, ⟨(18 : ℚ)/7, 760, 138⟩, ⟨(-5 : ℚ)/3, 490, 87⟩, ⟨(9 : ℚ)/4, 1050, 198⟩, ⟨(-1 : ℚ)/1, 504, 94⟩, ⟨(8 : ℚ)/5, 1104, 212⟩, ⟨(-2 : ℚ)/7, 516, 99⟩, ⟨(9 : ℚ)/10, 1116, 216⟩, ⟨(3 : ℚ)/7, 528, 102⟩]⟩,
  ⟨420, 338, 0, 6, [⟨(4 : ℚ)/5, 552, 444⟩, ⟨(-1 : ℚ)/7, 1140, 917⟩, ⟨(3 : ℚ)/2, 540, 432⟩, ⟨(-6 : ℚ)/7, 1128, 904⟩, ⟨(11 : ℚ)/5, 528, 418⟩, ⟨(-11 : ℚ)/7, 920, 732⟩, ⟨(8 : ℚ)/3, 1190, 951⟩, ⟨(-5 : ℚ)/4, 630, 502⟩, ⟨(2 : ℚ)/1, 1176, 944⟩, ⟨(-3 : ℚ)/5, 576, 462⟩, ⟨(9 : ℚ)/7, 1164, 937⟩, ⟨(1 : ℚ)/10, 564, 454⟩, ⟨(4 : ℚ)/7, 1152, 928⟩]⟩,
  ⟨420, 110, 0, 3, [⟨(5 : ℚ)/7, 516, 135⟩, ⟨(-1 : ℚ)/10, 1116, 292⟩, ⟨(10 : ℚ)/7, 675, 175⟩, ⟨(-5 : ℚ)/8, 483, 125⟩, ⟨(6 : ℚ)/5, 1008, 264⟩, ⟨(0 : ℚ)/1, 504, 132⟩, ⟨(3 : ℚ)/5, 1104, 290⟩]⟩,
  ⟨420, 309, 0, 3, [⟨(2 : ℚ)/7, 1164, 857⟩, ⟨(11 : ℚ)/10, 564, 414⟩, ⟨(-3 : ℚ)/7, 1005, 738⟩, ⟨(13 : ℚ)/8, 1197, 880⟩, ⟨(-1 : ℚ)/5, 672, 494⟩, ⟨(1 : ℚ)/1, 1176, 866⟩, ⟨(2 : ℚ)/5, 576, 424⟩]⟩,
  ⟨420, 111, 0, 1, [⟨(1 : ℚ)/8, 945, 250⟩, ⟨(1 : ℚ)/1, 1200, 318⟩, ⟨(3 : ℚ)/7, 465, 123⟩]⟩,
  ⟨420, 308, 0, 1, [⟨(7 : ℚ)/8, 735, 539⟩, ⟨(0 : ℚ)/1, 480, 352⟩, ⟨(4 : ℚ)/7, 1215, 892⟩]⟩,
  ⟨420, 128, 2, 4, [⟨(5 : ℚ)/8, 525, 160⟩, ⟨(0 : ℚ)/1, 1155, 352⟩, ⟨(11 : ℚ)/8, 483, 145⟩, ⟨(-4 : ℚ)/5, 1008, 304⟩, ⟨(2 : ℚ)/1, 1176, 356⟩, ⟨(-3 : ℚ)/5, 576, 174⟩, ⟨(9 : ℚ)/7, 1164, 355⟩, ⟨(1 : ℚ)/10, 564, 172⟩, ⟨(4 : ℚ)/7, 1005, 307⟩]⟩,
  ⟨420, 291, 0, 4, [⟨(3 : ℚ)/8, 1155, 801⟩, ⟨(1 : ℚ)/1, 525, 363⟩, ⟨(-3 : ℚ)/8, 1197, 828⟩, ⟨(9 : ℚ)/5, 672, 462⟩, ⟨(-1 : ℚ)/1, 504, 346⟩, ⟨(8 : ℚ)/5, 1104, 764⟩, ⟨(-2 : ℚ)/7, 516, 357⟩, ⟨(9 : ℚ)/10, 1116, 774⟩, ⟨(3 : ℚ)/7, 675, 468⟩]⟩,
  ⟨420, 188, 0, 4, [⟨(2 : ℚ)/5, 966, 433⟩, ⟨(3 : ℚ)/4, 630, 282⟩, ⟨(0 : ℚ)/1, 1155, 517⟩, ⟨(11 : ℚ)/8, 483, 214⟩, ⟨(-4 : ℚ)/5, 658, 292⟩, ⟨(19 : ℚ)/12, 1090, 487⟩, ⟨(-2 : ℚ)/7, 600, 268⟩, ⟨(1 : ℚ)/1, 1120, 502⟩, ⟨(1 : ℚ)/3, 616, 276⟩]⟩,
  ⟨420, 231, 0, 4, [⟨(3 : ℚ)/5, 714, 393⟩, ⟨(1 : ℚ)/4, 1050, 578⟩, ⟨(1 : ℚ)/1, 525, 288⟩, ⟨(-3 : ℚ)/8, 1197, 657⟩, ⟨(9 : ℚ)/5, 1022, 560⟩, ⟨(-7 : ℚ)/12, 590, 323⟩, ⟨(9 : ℚ)/7, 1080, 594⟩, ⟨(0 : ℚ)/1, 560, 308⟩, ⟨(2 : ℚ)/3, 1064, 586⟩]⟩,
  ⟨840, 141, 0, 2, [⟨(9 : ℚ)/16, 1505, 253⟩, ⟨(1 : ℚ)/3, 1820, 306⟩, ⟨(3 : ℚ)/4, 1980, 333⟩, ⟨(3 : ℚ)/7, 2176, 366⟩, ⟨(13 : ℚ)/15, 2401, 404⟩]⟩,
  ⟨840, 698, 0, 2, [⟨(7 : ℚ)/16, 1855, 1542⟩, ⟨(2 : ℚ)/3, 1540, 1280⟩, ⟨(1 : ℚ)/4, 1380, 1147⟩, ⟨(4 : ℚ)/7, 1184, 984⟩, ⟨(2 : ℚ)/15, 959, 797⟩]⟩,
  ⟨840, 170, 1, 7, [⟨(6 : ℚ)/7, 1020, 206⟩, ⟨(-1 : ℚ)/4, 1980, 400⟩, ⟨(10 : ℚ)/7, 1000, 200⟩, ⟨(-5 : ℚ)/6, 2152, 432⟩, ⟨(74 : ℚ)/35, 927, 181⟩, ⟨(-25 : ℚ)/16, 1695, 335⟩, ⟨(18 : ℚ)/7, 960, 184⟩, ⟨(-2 : ℚ)/1, 1365, 265⟩, ⟨(45 : ℚ)/16, 2517, 502⟩, ⟨(-46 : ℚ)/35, 1292, 256⟩, ⟨(25 : ℚ)/12, 2444, 492⟩, ⟨(-22 : ℚ)/35, 1219, 245⟩, ⟨(65 : ℚ)/48, 2371, 480⟩, ⟨(2 : ℚ)/35, 1146, 232⟩, ⟨(5 : ℚ)/8, 2490, 505⟩]⟩,
  ⟨840, 669, 3, 7, [⟨(1 : ℚ)/7, 2340, 1864⟩, ⟨(5 : ℚ)/4, 1380, 1098⟩, ⟨(-3 : ℚ)/7, 2360, 1878⟩, ⟨(11 : ℚ)/6, 1208, 958⟩, ⟨(-39 : ℚ)/35, 2433, 1932⟩, ⟨(41 : ℚ)/16, 1665, 1318⟩, ⟨(-11 : ℚ)/7, 2400, 1902⟩, ⟨(3 : ℚ)/1, 1995, 1578⟩, ⟨(-29 : ℚ)/16, 843, 663⟩, ⟨(81 : ℚ)/35, 2068, 1642⟩, ⟨(-13 : ℚ)/12, 916, 726⟩, ⟨(57 : ℚ)/35, 2141, 1704⟩, ⟨(-17 : ℚ)/48, 989, 787⟩, ⟨(33 : ℚ)/35, 2214, 1764⟩, ⟨(3 : ℚ)/8, 870, 693⟩]⟩,
  ⟨840, 321, 0, 2, [⟨(9 : ℚ)/16, 1185, 453⟩, ⟨(1 : ℚ)/7, 1920, 734⟩, ⟨(1 : ℚ)/1, 2100, 803⟩, ⟨(1 : ℚ)/4, 1428, 546⟩, ⟨(3 : ℚ)/5, 1953, 747⟩]⟩,
  ⟨840, 518, 0, 2, [⟨(7 : ℚ)/16, 2175, 1342⟩, ⟨(6 : ℚ)/7, 1440, 888⟩, ⟨(0 : ℚ)/1, 1260, 777⟩, ⟨(3 : ℚ)/4, 1932, 1192⟩, ⟨(2 : ℚ)/5, 1407, 868⟩]⟩,
  ⟨840, 398, 0, 2, [⟨(41 : ℚ)/48, 955, 452⟩, ⟨(-2 : ℚ)/7, 1200, 568⟩, ⟨(1 : ℚ)/1, 2240, 1062⟩, ⟨(1 : ℚ)/3, 1232, 584⟩, ⟨(2 : ℚ)/5, 2107, 999⟩]⟩,
  ⟨840, 441, 0, 2, [⟨(7 : ℚ)/48, 2405, 1263⟩, ⟨(9 : ℚ)/7, 2160, 1134⟩, ⟨(0 : ℚ)/1, 1120, 588⟩, ⟨(2 : ℚ)/3, 2128, 1118⟩, ⟨(3 : ℚ)/5, 1253, 658⟩]⟩,
  ⟨1260, 9, 1, 6, [⟨(11 : ℚ)/21, 3777, 28⟩, ⟨(39 : ℚ)/40, 1377, 9⟩, ⟨(-3 : ℚ)/7, 2700, 18⟩, ⟨(3 : ℚ)/2, 2100, 13⟩, ⟨(-2 : ℚ)/3, 2856, 18⟩, ⟨(9 : ℚ)/5, 1456, 6⟩, ⟨(-11 : ℚ)/9, 1780, 8⟩, ⟨(27 : ℚ)/14, 3740, 25⟩, ⟨(-4 : ℚ)/9, 2120, 14⟩, ⟨(9 : ℚ)/7, 2610, 18⟩, ⟨(-1 : ℚ)/4, 1890, 13⟩, ⟨(1 : ℚ)/1, 3654, 27⟩, ⟨(9 : ℚ)/20, 2454, 18⟩]⟩,
  ⟨1260, 1250, 0, 6, [⟨(10 : ℚ)/21, 1263, 1253⟩, ⟨(1 : ℚ)/40, 3663, 3634⟩, ⟨(10 : ℚ)/7, 2340, 2320⟩, ⟨(-1 : ℚ)/2, 2940, 2915⟩, ⟨(5 : ℚ)/3, 2184, 2164⟩, ⟨(-4 : ℚ)/5, 3584, 3552⟩, ⟨(20 : ℚ)/9, 3260, 3230⟩, ⟨(-13 : ℚ)/14, 1300, 1287⟩, ⟨(13 : ℚ)/9, 2920, 2896⟩, ⟨(-2 : ℚ)/7, 2430, 2410⟩, ⟨(5 : ℚ)/4, 3150, 3125⟩, ⟨(0 : ℚ)/1, 1386, 1375⟩, ⟨(11 : ℚ)/20, 2586, 2566⟩]⟩,
  ⟨1260, 189, 0, 1, [⟨(0 : ℚ)/1, 1960, 294⟩, ⟨(7 : ℚ)/9, 3580, 538⟩, ⟨(9 : ℚ)/14, 1620, 243⟩]⟩,
  ⟨1260, 1070, 0, 1, [⟨(1 : ℚ)/1, 3080, 2616⟩, ⟨(2 : ℚ)/9, 1460, 1240⟩, ⟨(5 : ℚ)/14, 3420, 2905⟩]⟩,
  ⟨1260, 230, 1, 6, [⟨(38 : ℚ)/45, 3703, 677⟩, ⟨(5 : ℚ)/8, 2583, 472⟩, ⟨(2 : ℚ)/5, 3108, 568⟩, ⟨(5 : ℚ)/6, 1596, 291⟩, ⟨(-1 : ℚ)/5, 3696, 674⟩, ⟨(5 : ℚ)/3, 2940, 535⟩, ⟨(-1 : ℚ)/2, 3220, 586⟩, ⟨(16 : ℚ)/9, 1600, 288⟩, ⟨(-8 : ℚ)/7, 2580, 466⟩, ⟨(13 : ℚ)/6, 3660, 665⟩, ⟨(-5 : ℚ)/7, 1896, 344⟩, ⟨(22 : ℚ)/15, 3246, 592⟩, ⟨(-5 : ℚ)/28, 1678, 306⟩]⟩,
  ⟨1260, 1029, 2, 6, [⟨(7 : ℚ)/45, 1337, 1092⟩, ⟨(3 : ℚ)/8, 2457, 2007⟩, ⟨(3 : ℚ)/5, 1932, 1578⟩, ⟨(1 : ℚ)/6, 3444, 2813⟩, ⟨(6 : ℚ)/5, 1344, 1096⟩, ⟨(-2 : ℚ)/3, 2100, 1713⟩, ⟨(3 : ℚ)/2, 1820, 1484⟩, ⟨(-7 : ℚ)/9, 3440, 2806⟩, ⟨(15 : ℚ)/7, 2460, 2004⟩, ⟨(-7 : ℚ)/6, 1380, 1123⟩, ⟨(12 : ℚ)/7, 3144, 2566⟩, ⟨(-7 : ℚ)/15, 1794, 1464⟩, ⟨(33 : ℚ)/28, 3362, 2746⟩]⟩,
  ⟨1260, 369, 0, 5, [⟨(1 : ℚ)/4, 3150, 923⟩, ⟨(1 : ℚ)/1, 2016, 590⟩, ⟨(-1 : ℚ)/5, 3591, 1051⟩, ⟨(13 : ℚ)/8, 1575, 458⟩, ⟨(-1 : ℚ)/1, 2520, 734⟩, ⟨(2 : ℚ)/1, 3420, 999⟩, ⟨(-9 : ℚ)/14, 1460, 426⟩, ⟨(11 : ℚ)/9, 3080, 902⟩, ⟨(0 : ℚ)/1, 2100, 615⟩, ⟨(5 : ℚ)/6, 3180, 932⟩, ⟨(3 : ℚ)/7, 1710, 501⟩]⟩,
  ⟨1260, 890, 0, 5, [⟨(3 : ℚ)/4, 1890, 1335⟩, ⟨(0 : ℚ)/1, 3024, 2136⟩, ⟨(6 : ℚ)/5, 1449, 1022⟩, ⟨(-5 : ℚ)/8, 3465, 2445⟩, ⟨(2 : ℚ)/1, 2520, 1776⟩, ⟨(-1 : ℚ)/1, 1620, 1141⟩, ⟨(23 : ℚ)/14, 3580, 2528⟩, ⟨(-2 : ℚ)/9, 1960, 1384⟩, ⟨(1 : ℚ)/1, 2940, 2077⟩, ⟨(1 : ℚ)/6, 1860, 1314⟩, ⟨(4 : ℚ)/7, 3330, 2353⟩]⟩,
  ⟨1260, 410, 0, 7, [⟨(1 : ℚ)/40, 1263, 411⟩, ⟨(10 : ℚ)/21, 2586, 842⟩, ⟨(11 : ℚ)/20, 1386, 451⟩, ⟨(0 : ℚ)/1, 3150, 1025⟩, ⟨(5 : ℚ)/4, 2142, 696⟩, ⟨(-2 : ℚ)/5, 3717, 1208⟩, ⟨(15 : ℚ)/8, 1701, 549⟩, ⟨(-6 : ℚ)/5, 3276, 1060⟩, ⟨(5 : ℚ)/2, 2100, 675⟩, ⟨(-5 : ℚ)/3, 1344, 430⟩, ⟨(11 : ℚ)/5, 2744, 888⟩, ⟨(-10 : ℚ)/9, 1610, 520⟩, ⟨(7 : ℚ)/4, 2170, 703⟩, ⟨(-8 : ℚ)/9, 1360, 440⟩, ⟨(10 : ℚ)/7, 3663, 1192⟩]⟩,
  ⟨1260, 849, 0, 7, [⟨(39 : ℚ)/40, 3777, 2546⟩, ⟨(11 : ℚ)/21, 2454, 1654⟩, ⟨(9 : ℚ)/20, 3654, 2463⟩, ⟨(1 : ℚ)/1, 1890, 1273⟩, ⟨(-1 : ℚ)/4, 2898, 1952⟩, ⟨(7 : ℚ)/5, 1323, 889⟩, ⟨(-7 : ℚ)/8, 3339, 2246⟩, ⟨(11 : ℚ)/5, 1764, 1182⟩, ⟨(-3 : ℚ)/2, 2940, 1973⟩, ⟨(8 : ℚ)/3, 3696, 2484⟩, ⟨(-6 : ℚ)/5, 2296, 1542⟩, ⟨(19 : ℚ)/9, 3430, 2308⟩, ⟨(-3 : ℚ)/4, 2870, 1931⟩, ⟨(17 : ℚ)/9, 3680, 2478⟩, ⟨(-3 : ℚ)/7, 1377, 927⟩]⟩,
  ⟨1260, 429, 0, 3, [⟨(1 : ℚ)/6, 1932, 658⟩, ⟨(3 : ℚ)/5, 2457, 837⟩, ⟨(3 : ℚ)/8, 1785, 608⟩, ⟨(1 : ℚ)/3, 2730, 930⟩, ⟨(3 : ℚ)/4, 1610, 548⟩, ⟨(-1 : ℚ)/9, 2744, 934⟩, ⟨(6 : ℚ)/5, 3444, 1173⟩]⟩,
  ⟨1260, 830, 0, 3, [⟨(5 : ℚ)/6, 3108, 2048⟩, ⟨(2 : ℚ)/5, 2583, 1702⟩, ⟨(5 : ℚ)/8, 3255, 2145⟩, ⟨(2 : ℚ)/3, 2310, 1522⟩, ⟨(1 : ℚ)/4, 3430, 2260⟩, ⟨(10 : ℚ)/9, 2296, 1512⟩, ⟨(-1 : ℚ)/5, 1596, 1051⟩]⟩,
  ⟨1260, 470, 0, 2, [⟨(7 : ℚ)/10, 3164, 1181⟩, ⟨(5 : ℚ)/9, 2840, 1060⟩, ⟨(4 : ℚ)/7, 3330, 1243⟩, ⟨(3 : ℚ)/4, 1890, 705⟩, ⟨(0 : ℚ)/1, 1764, 658⟩]⟩,
  ⟨1260, 789, 0, 2, [⟨(3 : ℚ)/10, 1876, 1175⟩, ⟨(4 : ℚ)/9, 2200, 1378⟩, ⟨(3 : ℚ)/7, 1710, 1071⟩, ⟨(1 : ℚ)/4, 3150, 1973⟩, ⟨(1 : ℚ)/1, 3276, 2052⟩]⟩,
  ⟨1260, 609, 0, 3, [⟨(-1 : ℚ)/9, 2744, 1326⟩, ⟨(6 : ℚ)/5, 3444, 1665⟩, ⟨(1 : ℚ)/6, 1932, 934⟩, ⟨(3 : ℚ)/5, 2457, 1188⟩, ⟨(3 : ℚ)/8, 1785, 863⟩, ⟨(1 : ℚ)/3, 2730, 1320⟩, ⟨(3 : ℚ)/4, 1610, 778⟩]⟩,
  ⟨1260, 650, 0, 3, [⟨(10 : ℚ)/9, 2296, 1184⟩, ⟨(-1 : ℚ)/5, 1596, 823⟩, ⟨(5 : ℚ)/6, 3108, 1604⟩, ⟨(2 : ℚ)/5, 2583, 1333⟩, ⟨(5 : ℚ)/8, 3255, 1680⟩, ⟨(2 : ℚ)/3, 2310, 1192⟩, ⟨(1 : ℚ)/4, 3430, 1770⟩]⟩,
  ⟨2520, 21, 1, 2, [⟨(6 : ℚ)/7, 6280, 53⟩, ⟨(7 : ℚ)/18, 4984, 42⟩, ⟨(3 : ℚ)/5, 6384, 54⟩, ⟨(2 : ℚ)/3, 3360, 28⟩, ⟨(0 : ℚ)/1, 4320, 36⟩]⟩,
  ⟨2520, 2498, 0, 2, [⟨(1 : ℚ)/7, 3800, 3767⟩, ⟨(11 : ℚ)/18, 5096, 5052⟩, ⟨(2 : ℚ)/5, 3696, 3664⟩, ⟨(1 : ℚ)/3, 6720, 6662⟩, ⟨(1 : ℚ)/1, 5760, 5710⟩]⟩,
  ⟨2520, 50, 1, 8, [⟨(74 : ℚ)/45, 7388, 146⟩, ⟨(-5 : ℚ)/28, 5820, 115⟩, ⟨(4 : ℚ)/3, 7440, 148⟩, ⟨(1 : ℚ)/7, 3520, 70⟩, ⟨(5 : ℚ)/9, 6760, 135⟩, ⟨(11 : ℚ)/14, 2840, 56⟩, ⟨(-2 : ℚ)/9, 4865, 96⟩, ⟨(19 : ℚ)/16, 3585, 70⟩, ⟨(-10 : ℚ)/21, 4908, 96⟩, ⟨(29 : ℚ)/20, 7308, 145⟩, ⟨(0 : ℚ)/1, 6048, 120⟩, ⟨(6 : ℚ)/5, 2898, 56⟩, ⟨(-5 : ℚ)/8, 6930, 135⟩, ⟨(2 : ℚ)/1, 3780, 70⟩, ⟨(-5 : ℚ)/4, 5124, 96⟩, ⟨(34 : ℚ)/15, 6474, 124⟩, ⟨(-55 : ℚ)/56, 3338, 63⟩]⟩,
  ⟨2520, 2469, 0, 8, [⟨(-29 : ℚ)/45, 2692, 2636⟩, ⟨(33 : ℚ)/28, 4260, 4173⟩, ⟨(-1 : ℚ)/3, 2640, 2586⟩, ⟨(6 : ℚ)/7, 6560, 6428⟩, ⟨(4 : ℚ)/9, 3320, 3253⟩, ⟨(3 : ℚ)/14, 7240, 7094⟩, ⟨(11 : ℚ)/9, 5215, 5109⟩, ⟨(-3 : ℚ)/16, 6495, 6363⟩, ⟨(31 : ℚ)/21, 5172, 5066⟩, ⟨(-9 : ℚ)/20, 2772, 2715⟩, ⟨(1 : ℚ)/1, 4032, 3950⟩, ⟨(-1 : ℚ)/5, 7182, 7036⟩, ⟨(13 : ℚ)/8, 3150, 3083⟩, ⟨(-1 : ℚ)/1, 6300, 6168⟩, ⟨(9 : ℚ)/4, 4956, 4850⟩, ⟨(-19 : ℚ)/15, 3606, 3528⟩, ⟨(111 : ℚ)/56, 6742, 6603⟩]⟩,
  ⟨2520, 98, 0, 3, [⟨(7 : ℚ)/8, 2970, 115⟩, ⟨(-2 : ℚ)/7, 6400, 248⟩, ⟨(14 : ℚ)/9, 7210, 280⟩, ⟨(-1 : ℚ)/8, 2730, 106⟩, ⟨(2 : ℚ)/3, 5565, 217⟩, ⟨(7 : ℚ)/16, 3645, 142⟩, ⟨(2 : ℚ)/7, 5850, 228⟩]⟩,
  ⟨2520, 2421, 0, 3, [⟨(1 : ℚ)/8, 7110, 6831⟩, ⟨(9 : ℚ)/7, 3680, 3534⟩, ⟨(-5 : ℚ)/9, 2870, 2756⟩, ⟨(9 : ℚ)/8, 7350, 7062⟩, ⟨(1 : ℚ)/3, 4515, 4338⟩, ⟨(9 : ℚ)/16, 6435, 6183⟩, ⟨(5 : ℚ)/7, 4230, 4064⟩]⟩,
  ⟨2520, 249, 0, 2, [⟨(3 : ℚ)/4, 5460, 540⟩, ⟨(1 : ℚ)/3, 3570, 353⟩, ⟨(3 : ℚ)/8, 6642, 657⟩, ⟨(33 : ℚ)/35, 4192, 414⟩, ⟨(-1 : ℚ)/9, 3220, 318⟩]⟩,
  ⟨2520, 2270, 0, 2, [⟨(1 : ℚ)/4, 4620, 4162⟩, ⟨(2 : ℚ)/3, 6510, 5865⟩, ⟨(5 : ℚ)/8, 3438, 3097⟩, ⟨(2 : ℚ)/35, 5888, 5304⟩, ⟨(10 : ℚ)/9, 6860, 6180⟩]⟩,
  ⟨2520, 278, 0, 2, [⟨(7 : ℚ)/16, 3325, 367⟩, ⟨(2 : ℚ)/9, 6160, 680⟩, ⟨(1 : ℚ)/1, 6720, 742⟩, ⟨(1 : ℚ)/3, 3696, 408⟩, ⟨(2 : ℚ)/5, 4221, 466⟩]⟩,
  ⟨2520, 2241, 0, 2, [⟨(9 : ℚ)/16, 6755, 6008⟩, ⟨(7 : ℚ)/9, 3920, 3486⟩, ⟨(0 : ℚ)/1, 3360, 2988⟩, ⟨(2 : ℚ)/3, 6384, 5678⟩, ⟨(3 : ℚ)/5, 5859, 5211⟩]⟩,
  ⟨2520, 561, 0, 5, [⟨(-51 : ℚ)/56, 2914, 646⟩, ⟨(67 : ℚ)/45, 6964, 1550⟩, ⟨(-3 : ℚ)/28, 3828, 852⟩, ⟨(13 : ℚ)/15, 6528, 1454⟩, ⟨(3 : ℚ)/7, 3000, 668⟩, ⟨(1 : ℚ)/6, 7320, 1630⟩, ⟨(9 : ℚ)/7, 3645, 810⟩, ⟨(-9 : ℚ)/16, 5565, 1237⟩, ⟨(5 : ℚ)/3, 4620, 1026⟩, ⟨(-3 : ℚ)/4, 6860, 1524⟩, ⟨(19 : ℚ)/9, 6050, 1343⟩]⟩,
  ⟨2520, 1958, 0, 5, [⟨(107 : ℚ)/56, 7166, 5566⟩, ⟨(-22 : ℚ)/45, 3116, 2420⟩, ⟨(31 : ℚ)/28, 6252, 4858⟩, ⟨(2 : ℚ)/15, 3552, 2760⟩, ⟨(4 : ℚ)/7, 7080, 5502⟩, ⟨(5 : ℚ)/6, 2760, 2144⟩, ⟨(-2 : ℚ)/7, 6435, 4999⟩, ⟨(25 : ℚ)/16, 4515, 3506⟩, ⟨(-2 : ℚ)/3, 5460, 4240⟩, ⟨(7 : ℚ)/4, 3220, 2498⟩, ⟨(-10 : ℚ)/9, 4030, 3127⟩]⟩,
  ⟨2520, 590, 0, 4, [⟨(25 : ℚ)/16, 4515, 1055⟩, ⟨(-2 : ℚ)/3, 2625, 613⟩, ⟨(19 : ℚ)/16, 7105, 1664⟩, ⟨(2 : ℚ)/9, 4270, 1000⟩, ⟨(5 : ℚ)/8, 7470, 1750⟩, ⟨(6 : ℚ)/7, 3060, 716⟩, ⟨(-1 : ℚ)/4, 5940, 1390⟩, ⟨(10 : ℚ)/7, 6528, 1528⟩, ⟨(-2 : ℚ)/15, 7203, 1686⟩]⟩,
  ⟨2520, 1929, 0, 4, [⟨(-9 : ℚ)/16, 5565, 4258⟩, ⟨(5 : ℚ)/3, 7455, 5706⟩, ⟨(-3 : ℚ)/16, 2975, 2277⟩, ⟨(7 : ℚ)/9, 5810, 4448⟩, ⟨(3 : ℚ)/8, 2610, 1998⟩, ⟨(1 : ℚ)/7, 7020, 5374⟩, ⟨(5 : ℚ)/4, 4140, 3168⟩, ⟨(-3 : ℚ)/7, 3552, 2718⟩, ⟨(17 : ℚ)/15, 2877, 2201⟩]⟩,
  ⟨2520, 818, 0, 1, [⟨(2 : ℚ)/9, 6160, 2000⟩, ⟨(1 : ℚ)/1, 6840, 2221⟩, ⟨(5 : ℚ)/14, 2920, 948⟩]⟩,
  ⟨2520, 1701, 0, 1, [⟨(7 : ℚ)/9, 3920, 2646⟩, ⟨(0 : ℚ)/1, 3240, 2187⟩, ⟨(9 : ℚ)/14, 7160, 4834⟩]⟩,
  ⟨2520, 861, 0, 7, [⟨(21 : ℚ)/16, 6375, 2178⟩, ⟨(-1 : ℚ)/21, 5052, 1726⟩, ⟨(21 : ℚ)/20, 7452, 2547⟩, ⟨(3 : ℚ)/7, 2944, 1006⟩, ⟨(7 : ℚ)/45, 6994, 2390⟩, ⟨(69 : ℚ)/56, 3858, 1317⟩, ⟨(-7 : ℚ)/15, 5208, 1778⟩, ⟨(3 : ℚ)/2, 6552, 2238⟩, ⟨(-1 : ℚ)/5, 3402, 1162⟩, ⟨(7 : ℚ)/8, 7434, 2541⟩, ⟨(3 : ℚ)/5, 6384, 2182⟩, ⟨(2 : ℚ)/3, 3360, 1148⟩, ⟨(0 : ℚ)/1, 5880, 2009⟩, ⟨(7 : ℚ)/6, 3720, 1270⟩, ⟨(-3 : ℚ)/7, 4455, 1521⟩]⟩,
  ⟨2520, 1658, 0, 7, [⟨(-5 : ℚ)/16, 3705, 2437⟩, ⟨(22 : ℚ)/21, 5028, 3308⟩, ⟨(-1 : ℚ)/20, 2628, 1729⟩, ⟨(4 : ℚ)/7, 7136, 4696⟩, ⟨(38 : ℚ)/45, 3086, 2030⟩, ⟨(-13 : ℚ)/56, 6222, 4093⟩, ⟨(22 : ℚ)/15, 4872, 3204⟩, ⟨(-1 : ℚ)/2, 3528, 2320⟩, ⟨(6 : ℚ)/5, 6678, 4394⟩, ⟨(1 : ℚ)/8, 2646, 1741⟩, ⟨(2 : ℚ)/5, 3696, 2432⟩, ⟨(1 : ℚ)/3, 6720, 4422⟩, ⟨(1 : ℚ)/1, 4200, 2763⟩, ⟨(-1 : ℚ)/6, 6360, 4184⟩, ⟨(10 : ℚ)/7, 5625, 3700⟩]⟩,
  ⟨2520, 938, 0, 3, [⟨(4 : ℚ)/7, 2880, 1072⟩, ⟨(0 : ℚ)/1, 7200, 2680⟩, ⟨(10 : ℚ)/7, 2790, 1036⟩, ⟨(-7 : ℚ)/8, 3430, 1274⟩, ⟨(14 : ℚ)/9, 7480, 2784⟩, ⟨(-1 : ℚ)/14, 3560, 1325⟩, ⟨(7 : ℚ)/9, 6800, 2532⟩]⟩,
  ⟨2520, 1581, 0, 3, [⟨(3 : ℚ)/7, 7200, 4518⟩, ⟨(1 : ℚ)/1, 2880, 1806⟩, ⟨(-3 : ℚ)/7, 7290, 4572⟩, ⟨(15 : ℚ)/8, 6650, 4170⟩, ⟨(-5 : ℚ)/9, 2600, 1630⟩, ⟨(15 : ℚ)/14, 6520, 4091⟩, ⟨(2 : ℚ)/9, 3280, 2058⟩]⟩,
  ⟨2520, 1089, 0, 8, [⟨(1 : ℚ)/3, 3570, 1543⟩, ⟨(3 : ℚ)/8, 4914, 2124⟩, ⟨(3 : ℚ)/5, 3864, 1670⟩, ⟨(1 : ℚ)/6, 6888, 2977⟩, ⟨(6 : ℚ)/5, 2688, 1160⟩, ⟨(-2 : ℚ)/3, 5712, 2466⟩, ⟨(9 : ℚ)/5, 2912, 1254⟩, ⟨(-11 : ℚ)/9, 5180, 2233⟩, ⟨(9 : ℚ)/4, 6300, 2718⟩, ⟨(-1 : ℚ)/1, 3150, 1358⟩, ⟨(13 : ℚ)/8, 7182, 3103⟩, ⟨(-1 : ℚ)/5, 4032, 1742⟩, ⟨(1 : ℚ)/1, 6048, 2614⟩, ⟨(1 : ℚ)/5, 4248, 1836⟩, ⟨(9 : ℚ)/14, 2680, 1158⟩, ⟨(-1 : ℚ)/9, 5110, 2208⟩, ⟨(9 : ℚ)/8, 7350, 3177⟩]⟩,
  ⟨2520, 1430, 0, 8, [⟨(2 : ℚ)/3, 6510, 3695⟩, ⟨(5 : ℚ)/8, 5166, 2932⟩, ⟨(2 : ℚ)/5, 6216, 3528⟩, ⟨(5 : ℚ)/6, 3192, 1811⟩, ⟨(-1 : ℚ)/5, 7392, 4194⟩, ⟨(5 : ℚ)/3, 4368, 2476⟩, ⟨(-4 : ℚ)/5, 7168, 4064⟩, ⟨(20 : ℚ)/9, 4900, 2775⟩, ⟨(-5 : ℚ)/4, 3780, 2140⟩, ⟨(2 : ℚ)/1, 6930, 3930⟩, ⟨(-5 : ℚ)/8, 2898, 1643⟩, ⟨(6 : ℚ)/5, 6048, 3432⟩, ⟨(0 : ℚ)/1, 4032, 2288⟩, ⟨(4 : ℚ)/5, 5832, 3310⟩, ⟨(5 : ℚ)/14, 7400, 4200⟩, ⟨(10 : ℚ)/9, 4970, 2820⟩, ⟨(-1 : ℚ)/8, 2730, 1549⟩]⟩,
  ⟨2520, 1118, 0, 1, [⟨(1 : ℚ)/4, 4140, 1837⟩, ⟨(4 : ℚ)/7, 5120, 2272⟩, ⟨(4 : ℚ)/9, 3500, 1553⟩]⟩,
  ⟨2520, 1401, 0, 1, [⟨(3 : ℚ)/4, 5940, 3303⟩, ⟨(3 : ℚ)/7, 4960, 2758⟩, ⟨(5 : ℚ)/9, 6580, 3659⟩]⟩,
  ⟨2520, 1310, 0, 6, [⟨(25 : ℚ)/24, 3810, 1980⟩, ⟨(-2 : ℚ)/7, 4545, 2362⟩, ⟨(19 : ℚ)/16, 2625, 1363⟩, ⟨(-2 : ℚ)/3, 5460, 2836⟩, ⟨(7 : ℚ)/4, 3220, 1670⟩, ⟨(-10 : ℚ)/9, 5488, 2848⟩, ⟨(11 : ℚ)/5, 6888, 3577⟩, ⟨(-5 : ℚ)/6, 3864, 2006⟩, ⟨(8 : ℚ)/5, 5964, 3099⟩, ⟨(-5 : ℚ)/12, 3372, 1752⟩, ⟨(38 : ℚ)/35, 7047, 3664⟩, ⟨(5 : ℚ)/16, 3591, 1867⟩, ⟨(2 : ℚ)/5, 7266, 3778⟩]⟩,
  ⟨2520, 1209, 0, 6, [⟨(-1 : ℚ)/24, 6270, 3008⟩, ⟨(9 : ℚ)/7, 5535, 2655⟩, ⟨(-3 : ℚ)/16, 7455, 3576⟩, ⟨(5 : ℚ)/3, 4620, 2214⟩, ⟨(-3 : ℚ)/4, 6860, 3288⟩, ⟨(19 : ℚ)/9, 4592, 2198⟩, ⟨(-6 : ℚ)/5, 3192, 1527⟩, ⟨(11 : ℚ)/6, 6216, 2980⟩, ⟨(-3 : ℚ)/5, 4116, 1973⟩, ⟨(17 : ℚ)/12, 6708, 3218⟩, ⟨(-3 : ℚ)/35, 3033, 1455⟩, ⟨(11 : ℚ)/16, 6489, 3114⟩, ⟨(3 : ℚ)/5, 2814, 1350⟩]⟩,
  ⟨2520, 1778, 0, 6, [⟨(7 : ℚ)/10, 2808, 1981⟩, ⟨(-1 : ℚ)/7, 6336, 4470⟩, ⟨(7 : ℚ)/5, 2736, 1928⟩, ⟨(-6 : ℚ)/7, 6264, 4416⟩, ⟨(21 : ℚ)/10, 2664, 1873⟩, ⟨(-11 : ℚ)/7, 6192, 4360⟩, ⟨(14 : ℚ)/5, 7392, 5208⟩, ⟨(-4 : ℚ)/3, 4368, 3076⟩, ⟨(11 : ℚ)/5, 7168, 5054⟩, ⟨(-7 : ℚ)/9, 3280, 2312⟩, ⟨(10 : ℚ)/7, 7200, 5080⟩, ⟨(0 : ℚ)/1, 2880, 2032⟩, ⟨(4 : ℚ)/7, 6408, 4522⟩]⟩,
  ⟨2520, 741, 0, 6, [⟨(3 : ℚ)/10, 7272, 2139⟩, ⟨(8 : ℚ)/7, 3744, 1100⟩, ⟨(-2 : ℚ)/5, 7344, 2158⟩, ⟨(13 : ℚ)/7, 3816, 1118⟩, ⟨(-11 : ℚ)/10, 7416, 2175⟩, ⟨(18 : ℚ)/7, 3888, 1134⟩, ⟨(-9 : ℚ)/5, 2688, 782⟩, ⟨(7 : ℚ)/3, 5712, 1674⟩, ⟨(-6 : ℚ)/5, 2912, 852⟩, ⟨(16 : ℚ)/9, 6800, 1998⟩, ⟨(-3 : ℚ)/7, 2880, 846⟩, ⟨(1 : ℚ)/1, 7200, 2118⟩, ⟨(3 : ℚ)/7, 3672, 1080⟩]⟩]

theorem all_valid : ∀ row ∈ rows, Valid row := by
  decide +kernel

end GrahamRow

namespace GrahamSmall

structure Certificate where
  prime : ℕ
  middle : List ℕ
  root : ℕ
  deriving DecidableEq

def certificates : List Certificate :=
  [⟨7, [27], 126⟩,
    ⟨17, [147, 150], 21420⟩,
    ⟨43, [910, 918, 935, 936], 790269480⟩,
    ⟨101, [5054, 5100, 5103], 1849724100⟩,
    ⟨103, [5270, 5289, 5330, 5332], 149287948680⟩,
    ⟨163, [13224, 13243, 13311], 20282290164⟩,
    ⟨257, [32956, 32960, 33063, 33110], 36011775233280⟩,
    ⟨461, [106032, 106134, 106260], 3674527330320⟩,
    ⟨1097, [601704, 601798, 602156], 280966413268656⟩,
    ⟨3019, [4557000, 4557180, 4557465], 44334874482129000⟩]

def start (p : ℕ) : ℕ := p*((p-1)/2)

def Valid (c : Certificate) : Prop :=
  (∀ x ∈ c.middle, start c.prime < x ∧ x < start c.prime + c.prime) ∧
  start c.prime * (start c.prime+c.prime) * (∏ x ∈ c.middle.toFinset, x) = c.root^2

instance (c : Certificate) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem all_valid : ∀ c ∈ certificates, Valid c := by decide +kernel

end GrahamSmall

namespace GrahamFinish

open GrahamBase

private theorem finite_witness (c : GrahamSmall.Certificate) (hc : GrahamSmall.Valid c)
    (m : ℕ) (hprime : c.prime = 2*m+1) (hm : 0 < m) :
    HasWitness (m*(2*m+1)) ((m+1)*(2*m+1)) := by
  let S := c.middle.toFinset
  let lo := m*(2*m+1)
  let hi := (m+1)*(2*m+1)
  have hlo : GrahamSmall.start c.prime = lo := by
    unfold GrahamSmall.start
    rw [hprime, show (2*m+1-1)/2 = m by omega]
    exact mul_comm _ _
  have hhi : GrahamSmall.start c.prime+c.prime = hi := by rw [hlo, hprime]; dsimp [lo,hi]; ring
  have hr (x : ℕ) (h : x ∈ S) : lo < x ∧ x < hi := by
    have hx := hc.1 x (List.mem_toFinset.mp h)
    rwa [hhi, hlo] at hx
  have hf : lo < hi := by dsimp [lo,hi]; nlinarith
  have h1 : lo ∉ S := fun h => (hr _ h).1.false
  have h2 : hi ∉ S := fun h => (hr _ h).2.false
  change HasWitness lo hi
  refine ⟨insert lo (insert hi S), by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, hf.le⟩
    · exact ⟨hf.le, le_rfl⟩
    · exact ⟨(hr _ hx).1.le, (hr _ hx).2.le⟩
  · refine (isSquare_iff_exists_sq _).2 ⟨c.root, ?_⟩
    rw [Finset.prod_insert (by simp [hf.ne,h1]), Finset.prod_insert h2, ← mul_assoc]
    have hprod := hc.2
    rwa [hhi, hlo] at hprod

open GrahamRow (Row rows)

def hasResidue (row : Row) (m : ℕ) : Bool := m % row.modulus == row.residue

def ready (row : Row) (m : ℕ) : Bool :=
  hasResidue row m && decide (row.threshold ≤ m / row.modulus)

def largeCheck (m : ℕ) : Bool :=
  !(Nat.gcd (2*m+1) 210 == 1) || rows.any (fun row => hasResidue row m)

def smallCheck (m : ℕ) : Bool :=
  !decide (Nat.Prime (2*m+1)) ||
    ([3,5,19] : List ℕ).contains (2*m+1) ||
    GrahamSmall.certificates.any (fun c => c.prime == 2*m+1) ||
    rows.any (fun row => ready row m)

def modulusGood (row : Row) : Prop :=
  row.modulus ∣ 2520 ∧ row.modulus * row.threshold + row.residue < 2350 + row.modulus

instance (row : Row) : Decidable (modulusGood row) := by unfold modulusGood; infer_instance

theorem all_moduli : ∀ row ∈ rows, modulusGood row := by decide +kernel

theorem boundary
    (valid_rows : ∀ row ∈ rows, GrahamRow.Valid row)
    (large_checked : ∀ m < 2520, largeCheck m = true)
    (small_checked : ∀ m < 2350, smallCheck m = true) :
    ∀ m : ℕ, (2*m+1).Prime →
      m*(2*m+1) ≠ 3 → m*(2*m+1) ≠ 10 → m*(2*m+1) ≠ 171 →
      HasWitness (m*(2*m+1)) ((m+1)*(2*m+1)) := by
  intro m hp h₃ h₁₀ h₁₇₁
  have hm : 0 < m := by
    by_contra! hm
    interval_cases m
    exact Nat.not_prime_one hp
  have row_witness (row : Row) (hr : row ∈ rows) (hmatch : m % row.modulus = row.residue)
      (hmin : row.threshold ≤ m / row.modulus) := by
    have he := (Nat.mod_add_div m row.modulus).symm
    rw [hmatch, add_comm] at he
    exact GrahamRow.witness row (valid_rows row hr) (m / row.modulus) hmin m he hm
  by_cases hsmall : m < 2350
  · have h := small_checked m hsmall
    have hex : 2*m+1 ≠ 3 ∧ 2*m+1 ≠ 5 ∧ 2*m+1 ≠ 19 := by
      refine ⟨fun h => h₃ ?_, fun h => h₁₀ ?_, fun h => h₁₇₁ ?_⟩ <;>
        rw [h] <;> omega
    simp only [smallCheck, hp, decide_true, Bool.not_true, Bool.false_or,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, hex.1, hex.2.1, hex.2.2,
      false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, ready, hasResidue, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨c, hc, hcprime⟩ | ⟨row, hr, hmatch, hmin⟩
    · exact finite_witness c (GrahamSmall.all_valid c hc) m hcprime hm
    · exact row_witness row hr hmatch hmin
  · have hcp : Nat.Coprime (2*m+1) 210 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hle := Nat.le_of_dvd (by decide : 0 < 210) h
      omega
    have hmod : (m % 2520) % 210 = m % 210 :=
      Nat.mod_mod_of_dvd m (by decide)
    have heq : (2*(m % 2520)+1) % 210 = (2*m+1) % 210 :=
      (Nat.ModEq.add (Nat.ModEq.mul_left 2 hmod) (Nat.ModEq.refl 1))
    have hcmod : Nat.gcd (2*(m % 2520)+1) 210 = 1 := by
      change Nat.gcd (2*m+1) 210 = 1 at hcp
      calc
        _ = Nat.gcd 210 (2*(m % 2520)+1) := Nat.gcd_comm _ _
        _ = Nat.gcd 210 (2*m+1) := by
          rw [Nat.gcd_rec 210 (2*(m % 2520)+1), heq, ← Nat.gcd_rec]
        _ = 1 := (Nat.gcd_comm _ _).trans hcp
    have hc := large_checked (m % 2520) (Nat.mod_lt _ (by decide))
    simp only [largeCheck, hcmod, beq_self_eq_true, Bool.not_true, Bool.false_or,
      List.any_eq_true, hasResidue, beq_iff_eq] at hc
    obtain ⟨row, hr, hmatch⟩ := hc
    obtain ⟨hD, hmin⟩ := all_moduli row hr
    rw [Nat.mod_mod_of_dvd _ hD] at hmatch
    apply row_witness row hr hmatch
    by_contra! hl
    have hle := Nat.mul_le_mul_left row.modulus (show m / row.modulus + 1 ≤ row.threshold by omega)
    have he := Nat.mod_add_div m row.modulus
    rw [hmatch] at he
    rw [Nat.mul_succ] at hle
    omega

end GrahamFinish

namespace GrahamFinish

open GrahamRow (rows)

/-- The certificate identifies a covering row, or marks a residue outside the prime classes. -/
def largeCertificate (m i : ℕ) : Bool :=
  if i = 255 then !(Nat.gcd (2*m+1) 210 == 1)
  else (rows[i]?).any (fun row => hasResidue row m)

/-- For the small cases the default branch checks compositeness or a listed exception. -/
def smallCertificate (m i : ℕ) : Bool :=
  if i = 255 then (2*m+1 == 1) || ([3,5,19] : List ℕ).contains (2*m+1) ||
    GrahamSmall.certificates.any (fun c => c.prime == 2*m+1)
  else if 128 ≤ i then
    let divisor := i - 128
    decide (1 < divisor ∧ divisor < 2*m+1 ∧ divisor ∣ 2*m+1)
  else (rows[i]?).any (fun row => ready row m)

theorem largeCertificate_sound (m i : ℕ) (h : largeCertificate m i = true) :
    largeCheck m = true := by
  unfold largeCertificate at h
  split at h
  · simp [largeCheck, h]
  · cases he : rows[i]? with
    | none => simp [he] at h
    | some row =>
      simp only [he, Option.any_some] at h
      have ha : rows.any (fun row => hasResidue row m) = true :=
        List.any_eq_true.mpr ⟨row, List.mem_of_getElem? he, h⟩
      simp [largeCheck, ha]

theorem smallCertificate_sound (m i : ℕ) (h : smallCertificate m i = true) :
    smallCheck m = true := by
  unfold smallCertificate at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with h' | h'
    · rcases Bool.or_eq_true_iff.mp h' with h1 | he
      · have hnp : ¬ (2*m+1).Prime := by
          rw [beq_iff_eq.mp h1]
          exact Nat.not_prime_one
        simp [smallCheck, hnp]
      · simp only [smallCheck, he, Bool.or_true, Bool.true_or]
    · simp [smallCheck, h']
  · split at h
    · have hv := of_decide_eq_true h
      have hnp : ¬ (2*m+1).Prime := by
        intro hp
        rcases hp.eq_one_or_self_of_dvd (i-128) hv.2.2 with he | he
        · exact hv.1.ne' he
        · exact hv.2.1.ne he
      simp [smallCheck, hnp]
    · cases he : rows[i]? with
      | none => simp [he] at h
      | some row =>
        simp only [he, Option.any_some] at h
        have ha : rows.any (fun row => ready row m) = true :=
          List.any_eq_true.mpr ⟨row, List.mem_of_getElem? he, h⟩
        simp [smallCheck, ha]

private def rowCode (packed i : ℕ) : ℕ := (packed / 256^i) % 256

private theorem replayCertificate (check : ℕ → ℕ → Bool) (start length packed : ℕ)
    (h : (List.range length).all (fun i => check (start+i) (rowCode packed i)) = true)
    {m : ℕ} (h₀ : start ≤ m) (h₁ : m < start+length) :
    check m (rowCode packed (m-start)) = true := by
  have he := List.all_eq_true.mp h (m-start) (List.mem_range.mpr (by omega))
  rwa [show start+(m-start) = m by omega] at he

end GrahamFinish

namespace GrahamFinish

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_0 (m : ℕ) (h₀ : 0 ≤ m) (h₁ : m < 63) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 0 63
    52373453680457756175994383065676878481340653197716386167890319771885787898667553475467370494729316856423037805334716248340904226991699304475749615927040 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_63 (m : ℕ) (h₀ : 63 ≤ m) (h₁ : m < 126) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 63 63
    408384023556155138748203309893279321519441149166312312528663134256327384597470058502803346328119614998355693119635632950288996828329174840958607556354 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_126 (m : ℕ) (h₀ : 126 ≤ m) (h₁ : m < 189) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 126 63
    5113876778910315200542301605409917616913651576912551922489587519166023172540135227343988652916902583934821176620471208564473279670646172193016327372544 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_189 (m : ℕ) (h₀ : 189 ≤ m) (h₁ : m < 252) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 189 63
    408552597977872199533673572614033480278928946904129198923948483934475337001288196951972508827432907783708702904263054806764884530152446862724956290852 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_252 (m : ℕ) (h₀ : 252 ≤ m) (h₁ : m < 315) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 252 63
    1022934564923461562911465934247864914836702914966287008177950265387415003400114374106440062032124139906968491762281975980717936367376160788914905612287 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_315 (m : ℕ) (h₀ : 315 ≤ m) (h₁ : m < 378) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 315 63
    52373469289200506302722151756406028750498015599052567702986159127955037807088799397201087930470169157451619983104357268416812203240445909174236913598213 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_378 (m : ℕ) (h₀ : 378 ≤ m) (h₁ : m < 441) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 378 63
    1431312345027531375226046973774615562496572087875064276004685080273895323314471882881954732905508056182049307120125804397496590725179160789121570897664 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_441 (m : ℕ) (h₀ : 441 ≤ m) (h₁ : m < 504) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 441 63
    408427728036044176902787533817123536426560615219235097224926199018942903037366591098933537114260521591957084949684503743916628228259110580498066439969 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_504 (m : ℕ) (h₀ : 504 ≤ m) (h₁ : m < 567) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 504 63
    817551606057240114696985560905965391702134897130298427892152481127958832082240065419936829724502648543190733038567117744030543395380954824750942912256 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_567 (m : ℕ) (h₀ : 567 ≤ m) (h₁ : m < 630) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 567 63
    409173825939385082054565844525337959815361017266022498886556138857633249921885027743588603993256668943187686403145200296716853449154813602894069235711 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_630 (m : ℕ) (h₀ : 630 ≤ m) (h₁ : m < 693) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 630 63
    52373453680457756175994383065558094986948655402592213886161742611566074642403231371751106049177116976409522049286526599241415412725006504842357939109632 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_693 (m : ℕ) (h₀ : 693 ≤ m) (h₁ : m < 756) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 693 63
    408384023556155138748203309893281565586825303195636199358368843651853140503486343254440341657441360966753000406377130952041698517348309479270373261058 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_756 (m : ℕ) (h₀ : 756 ≤ m) (h₁ : m < 819) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 756 63
    13297353298650669875575275847478915497455256490192335689071522917654120062679164614572285974289810576868396438374784033226955597826488129448408060657408 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_819 (m : ℕ) (h₀ : 819 ≤ m) (h₁ : m < 882) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 819 63
    408399632298906715914335874349773615129947265600860463233588744437612159612289332422682526895464439120838432357576332348448167192372282488764057648903 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_882 (m : ℕ) (h₀ : 882 ≤ m) (h₁ : m < 945) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 882 63
    1022934564921262875770471723403953210317841701249867243003465232741601110482104065482541605419665416632770276846407533884395124758307522232229478858751 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_945 (m : ℕ) (h₀ : 945 ≤ m) (h₁ : m < 1008) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 945 63
    52373469289200506302356159356782081189033664926745680654132549440453148072463490878941651986587208425999760931421330582904893976051653456617118390812421 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1008 (m : ℕ) (h₀ : 1008 ≤ m) (h₁ : m < 1071) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1008 63
    7773506647826306248376601986919018074677117890862635908416033632309181280001608506892902076385377636566537179283662690324285851451544473483360601964288 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1071 (m : ℕ) (h₀ : 1071 ≤ m) (h₁ : m < 1134) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1071 63
    408449580275896388848407204997731822011502682924835331447601535583523130646927051645632894796757905545560757318316220125530795593120453611958638346009 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1134 (m : ℕ) (h₀ : 1134 ≤ m) (h₁ : m < 1197) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1134 63
    817551606048501332714779479260890871559897372743792278011178623872776569375752423328697849529742987037535081320677479261717080126322156859569513692928 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1197 (m : ℕ) (h₀ : 1197 ≤ m) (h₁ : m < 1260) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1197 63
    409173825939385082055822210480486454048607486187477362289294717141708215968006748083598594024180974040703467858815162848202308193377232749109107097599 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1260 (m : ℕ) (h₀ : 1260 ≤ m) (h₁ : m < 1323) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1260 63
    52373453680457756175994383065733687978658565186688816389674386033121041426109796392749645000573211097746953185952478946090630867302025472716531633749760 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1323 (m : ℕ) (h₀ : 1323 ≤ m) (h₁ : m < 1386) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1323 63
    408384023556155138748203309893279321519441149166312312528663134211646000076278289871655722471178680145580335821436423961497311404334376281238812098306 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1386 (m : ℕ) (h₀ : 1386 ≤ m) (h₁ : m < 1449) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1386 63
    5113876778910315200542301605409917616913651971394313872781887516227217164499089044353166789861255866800101551171268369499662158759863786066467590962944 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1449 (m : ℕ) (h₀ : 1449 ≤ m) (h₁ : m < 1512) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1449 63
    408468310767013667743426269488829064788673734754277244702875286696565451964340063280229260562650193500487387577122776827946707434809106079021686456100 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1512 (m : ℕ) (h₀ : 1512 ≤ m) (h₁ : m < 1575) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1512 63
    1022934564923461562911465934247864914836702914966287008177950265387415003400114374106427309371804900560141790751117156514304320164417500544973953892351 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1575 (m : ℕ) (h₀ : 1575 ≤ m) (h₁ : m < 1638) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1575 63
    52373469289200506302722151756406028750498015599052567702986159127955037807088799397201087930470169157451619983104357268416812203240445920151761005313797 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1638 (m : ℕ) (h₀ : 1638 ≤ m) (h₁ : m < 1701) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1638 63
    1431312345027531375226046973774615562496572087875064276004685080273895323314471882881954732905508056233201864426707406534625559870249066477079209901824 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1701 (m : ℕ) (h₀ : 1701 ≤ m) (h₁ : m < 1764) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1701 63
    408427728036044176902787533817123536426560615219235097224926199018942903037366591098933537114260521591957084949684503743916628228259110580498066440001 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1764 (m : ℕ) (h₀ : 1764 ≤ m) (h₁ : m < 1827) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1764 63
    817551606050913710440716598530624077278277705663284333488730064731268741388571781056197814199871481637778134963926474409328236649890753524510295850752 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1827 (m : ℕ) (h₀ : 1827 ≤ m) (h₁ : m < 1890) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1827 63
    409173825939385082054565844525337959815361017266022498886556138857633249921885027743588603992422991368956642864198259513947085253266219520426189651967 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1890 (m : ℕ) (h₀ : 1890 ≤ m) (h₁ : m < 1953) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1890 63
    52373453680457756175994383065558094986948655402592213886445428389774320512721320192101749689397788670785014995295118062780303970055247827892282591280896 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_1953 (m : ℕ) (h₀ : 1953 ≤ m) (h₁ : m < 2016) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 1953 63
    408384023556155138748203309893279713692534072655113222243484136902004301755740631378446948087651361417829740037478394481527718926313191605138224185090 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2016 (m : ℕ) (h₀ : 2016 ≤ m) (h₁ : m < 2079) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2016 63
    6750572082858386135548896453823717193021972398106206110104940181461852469869815504805745789638002262566623070119663891208521084734717343341751005478656 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2079 (m : ℕ) (h₀ : 2079 ≤ m) (h₁ : m < 2142) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2079 63
    408399632298906715914335874349773615129947265596240989702847023253337434908616916099056633057417974455107204836838511614139085242524222658891367972615 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2142 (m : ℕ) (h₀ : 2142 ≤ m) (h₁ : m < 2205) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2142 63
    1022934564921235982737672785949002885336949845082096158273119801973370695344734381828881409696502347563893867594481785671095692909723981451969220116479 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2205 (m : ℕ) (h₀ : 2205 ≤ m) (h₁ : m < 2268) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2205 63
    52373469289200506302356159356782081189033664926745680654132549456864814873986450070069266175432296149314813907733805258440205213525916858030719783403269 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2268 (m : ℕ) (h₀ : 2268 ≤ m) (h₁ : m < 2331) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2268 63
    7773506647826306248376601986919018074677117890862635908416033632309181280001608506892902076385377636566537179283662690324285851451544473483360603864832 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2331 (m : ℕ) (h₀ : 2331 ≤ m) (h₁ : m < 2394) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2331 63
    408449580275896388848407204997731815085368781214868282414176517980153516472754133009128597696471955580491562841769027582318002512182197543596816727833 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2394 (m : ℕ) (h₀ : 2394 ≤ m) (h₁ : m < 2457) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2394 63
    817551606048501332714779479260890871559897372743792278011178623872776569375752423331330656821456916704983032012769240069689457511335884640927288131328 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem large_2457 (m : ℕ) (h₀ : 2457 ≤ m) (h₁ : m < 2520) :
    largeCheck m = true :=
  largeCertificate_sound m _ (replayCertificate largeCertificate 2457 63
    409173825939385082055822210480486454048607486187487751730237436448348985353585556785084021578977716799776490269195610123205485653698729009641999695871 (by decide +kernel) h₀ h₁)

theorem large_checked (m : ℕ) (hm : m < 2520) : largeCheck m = true := by
  by_cases h0 : m < 63
  · exact large_0 m (by omega) h0
  by_cases h63 : m < 126
  · exact large_63 m (by omega) h63
  by_cases h126 : m < 189
  · exact large_126 m (by omega) h126
  by_cases h189 : m < 252
  · exact large_189 m (by omega) h189
  by_cases h252 : m < 315
  · exact large_252 m (by omega) h252
  by_cases h315 : m < 378
  · exact large_315 m (by omega) h315
  by_cases h378 : m < 441
  · exact large_378 m (by omega) h378
  by_cases h441 : m < 504
  · exact large_441 m (by omega) h441
  by_cases h504 : m < 567
  · exact large_504 m (by omega) h504
  by_cases h567 : m < 630
  · exact large_567 m (by omega) h567
  by_cases h630 : m < 693
  · exact large_630 m (by omega) h630
  by_cases h693 : m < 756
  · exact large_693 m (by omega) h693
  by_cases h756 : m < 819
  · exact large_756 m (by omega) h756
  by_cases h819 : m < 882
  · exact large_819 m (by omega) h819
  by_cases h882 : m < 945
  · exact large_882 m (by omega) h882
  by_cases h945 : m < 1008
  · exact large_945 m (by omega) h945
  by_cases h1008 : m < 1071
  · exact large_1008 m (by omega) h1008
  by_cases h1071 : m < 1134
  · exact large_1071 m (by omega) h1071
  by_cases h1134 : m < 1197
  · exact large_1134 m (by omega) h1134
  by_cases h1197 : m < 1260
  · exact large_1197 m (by omega) h1197
  by_cases h1260 : m < 1323
  · exact large_1260 m (by omega) h1260
  by_cases h1323 : m < 1386
  · exact large_1323 m (by omega) h1323
  by_cases h1386 : m < 1449
  · exact large_1386 m (by omega) h1386
  by_cases h1449 : m < 1512
  · exact large_1449 m (by omega) h1449
  by_cases h1512 : m < 1575
  · exact large_1512 m (by omega) h1512
  by_cases h1575 : m < 1638
  · exact large_1575 m (by omega) h1575
  by_cases h1638 : m < 1701
  · exact large_1638 m (by omega) h1638
  by_cases h1701 : m < 1764
  · exact large_1701 m (by omega) h1701
  by_cases h1764 : m < 1827
  · exact large_1764 m (by omega) h1764
  by_cases h1827 : m < 1890
  · exact large_1827 m (by omega) h1827
  by_cases h1890 : m < 1953
  · exact large_1890 m (by omega) h1890
  by_cases h1953 : m < 2016
  · exact large_1953 m (by omega) h1953
  by_cases h2016 : m < 2079
  · exact large_2016 m (by omega) h2016
  by_cases h2079 : m < 2142
  · exact large_2079 m (by omega) h2079
  by_cases h2142 : m < 2205
  · exact large_2142 m (by omega) h2142
  by_cases h2205 : m < 2268
  · exact large_2205 m (by omega) h2205
  by_cases h2268 : m < 2331
  · exact large_2268 m (by omega) h2268
  by_cases h2331 : m < 2394
  · exact large_2331 m (by omega) h2331
  by_cases h2394 : m < 2457
  · exact large_2394 m (by omega) h2394
  exact large_2457 m (by omega) hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_0 (m : ℕ) (h₀ : 0 ≤ m) (h₁ : m < 63) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 0 63
    27315185963067974816155734735424861223981378016737220292824866373291996826924764662413495610265397449070038679055799559400874796131337679624256366837759 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_63 (m : ℕ) (h₀ : 63 ≤ m) (h₁ : m < 126) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 63 63
    309719667008495614100574531474747030593042777873279690282371449447488538690782903426782863318433978338903498742620671810831564986164855600299924095746 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_126 (m : ℕ) (h₀ : 126 ≤ m) (h₁ : m < 189) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 126 63
    28951447343943271055448678196881512794274112602146282111454334964131020150022459759056734114337087154855067190670520460319446734815858287059014913065867 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_189 (m : ℕ) (h₀ : 189 ≤ m) (h₁ : m < 252) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 189 63
    309454342797359556103202489961905839273321520750319521422784647892291146594487568993472415327758970702067254819534935749781585596638650880673318011684 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_252 (m : ℕ) (h₀ : 252 ≤ m) (h₁ : m < 315) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 252 63
    29770210188477580344485498095286114924094328766413818937803102124020306543787370441775047465961061186743689776151061395311125551528118776036495079015301 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_315 (m : ℕ) (h₀ : 315 ≤ m) (h₁ : m < 378) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 315 63
    27314767648762231019968886561416246776323363841290988793437343760232530233494999519419444774013356060245485459367980465647008354814377150179366259753733 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_378 (m : ℕ) (h₀ : 378 ≤ m) (h₁ : m < 441) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 378 63
    1332214065456781667911111909772731442018848648968279246956519713898236013620085363554127237245843802179424257403687090029424761447271223848560864166656 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_441 (m : ℕ) (h₀ : 441 ≤ m) (h₁ : m < 504) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 441 63
    30179421475443747932581957372392035030082387078866010462782215206551504555586382054510397494699981043577214142968705177197800934884155096860294775931681 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_504 (m : ℕ) (h₀ : 504 ≤ m) (h₁ : m < 567) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 504 63
    28542273517967055597192899649455415296982040495709293363764300958966280965350256684961447199206959617919018403968496119999810934202697884071987545080576 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_567 (m : ℕ) (h₀ : 567 ≤ m) (h₁ : m < 630) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 567 63
    309694717408867022420098834924149223926453829693022130337693106513398969140671814007285795083420328139049358016612044006051640041590210654457262343045 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_630 (m : ℕ) (h₀ : 630 ≤ m) (h₁ : m < 693) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 630 63
    27314752040019480895065534626103198569801566354465449187662741305292740524402956192710151116127754539632563241585399842644387151165226128228926888444813 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_693 (m : ℕ) (h₀ : 693 ≤ m) (h₁ : m < 756) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 693 63
    309713423538747376988804046785441822934824156669205638455827937431781630997503501295350119560516762534542956187305651826540482757513428178083490136979 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_756 (m : ℕ) (h₀ : 756 ≤ m) (h₁ : m < 819) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 756 63
    13198726427474186019206811621937351504911582033466178299706097707762405008676098342005203108849268219930714197787371792093672369655259440597799518176145 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_819 (m : ℕ) (h₀ : 819 ≤ m) (h₁ : m < 882) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 819 63
    34679902760001008118952802155217082634927500497897033431796238625984214314411174006638584031470724998321697347738091423142245998448583662814516683441035 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_882 (m : ℕ) (h₀ : 882 ≤ m) (h₁ : m < 945) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 882 63
    923455456390631427847204466193096429401127008869550169674055618684621187150462577988869218567537494195271340052097428948732847329053280462784809501573 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_945 (m : ℕ) (h₀ : 945 ≤ m) (h₁ : m < 1008) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 945 63
    27314767648762231019597348822388564085871334889077799135027800357662633416043886756243665013469386752556533849702518420494953936131649556627140655809439 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1008 (m : ℕ) (h₀ : 1008 ≤ m) (h₁ : m < 1071) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1008 63
    7674408368230152800814789824479747571472015394773188641146088647718980554711580471535127475837592296081397467458383921613067712460291244478688807060224 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1071 (m : ℕ) (h₀ : 1071 ≤ m) (h₁ : m < 1134) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1071 63
    309775882901859460316653936618501738927217727739754378484143570492010891312878536025735257794006500992467792597712588988650748859478920348546572190489 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1134 (m : ℕ) (h₀ : 1134 ≤ m) (h₁ : m < 1197) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1134 63
    718453350841008435838455376002271464690523022391083686437370028851164420706886689607692477875385177206872597889775803477276591086245413373574734119680 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1197 (m : ℕ) (h₀ : 1197 ≤ m) (h₁ : m < 1260) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1197 63
    28542688710539322259402940024821374968808560414530040619007016041998717355717327560936053178002044292194193426695075690637923960039077800349476644291461 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1260 (m : ℕ) (h₀ : 1260 ≤ m) (h₁ : m < 1323) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1260 63
    27315210937056377345642295048228968613000479211564255394662422923263363896190094664101603628890648412135897919614352835876324086594696671765162484925184 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1323 (m : ℕ) (h₀ : 1323 ≤ m) (h₁ : m < 1386) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1323 63
    29769801215051257190982893342824034810197772937306095567079412099267349128683407351535494037264184837945542292086950794077119224920947956933287608025858 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1386 (m : ℕ) (h₀ : 1386 ≤ m) (h₁ : m < 1449) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1386 63
    5015212446751227554163566871836589772377899175417147395929403486393571671182077145527787411651877464472184274158192929444072059287429009160207802467247 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1449 (m : ℕ) (h₀ : 1449 ≤ m) (h₁ : m < 1512) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1449 63
    310075570759988864579001954693498577744697154467404212007309057833313659277599665954069169923417222160441295966782496021806025380973371363949686129549 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1512 (m : ℕ) (h₀ : 1512 ≤ m) (h₁ : m < 1575) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1512 63
    35907817578311129100764585071327548095949053124066909897312794304375211301590295586671903776958311602004355160430707143456319703923544703294761258025861 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1575 (m : ℕ) (h₀ : 1575 ≤ m) (h₁ : m < 1638) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1575 63
    27314767648762332777384742606620843703979684122288673480663759392325998748496572657163051088062100812393914638892867235978507146897586622516586481025943 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1638 (m : ℕ) (h₀ : 1638 ≤ m) (h₁ : m < 1701) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1638 63
    30179502616518232191827295192932137141211708374432629410053865786401813930689699442072071677137203525141313288688389604536205799482090024952317923656605 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1701 (m : ℕ) (h₀ : 1701 ≤ m) (h₁ : m < 1764) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1701 63
    309719691397252104742155987291616515996008654447763820115653143644431426771726340959369802229923491008973485069585097071679987996199568389776173269929 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1764 (m : ℕ) (h₀ : 1764 ≤ m) (h₁ : m < 1827) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1764 63
    28951974919452744514665588436047996441773585500271015003400541560364442380671650426166034115175191093891722475965808512570374626080298155191582157144832 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1827 (m : ℕ) (h₀ : 1827 ≤ m) (h₁ : m < 1890) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1827 63
    309694717408753636038895430078498682967704869670530984744333090506757540305156177928435036001234639717158433966819074331564951864934973920300740215685 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1890 (m : ℕ) (h₀ : 1890 ≤ m) (h₁ : m < 1953) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1890 63
    27315298346015889402980979586734008465141956750492567960952652263418757409571621375921046007348145877261781234606823724500359832719409702832911818261395 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_1953 (m : ℕ) (h₀ : 1953 ≤ m) (h₁ : m < 2016) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 1953 63
    32224844170947384923809012130704125299997007976416736223858511649944171053933495802809155946100483829600984777794476862131438962719910025022357263975170 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2016 (m : ℕ) (h₀ : 2016 ≤ m) (h₁ : m < 2079) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2016 63
    6651473827676296253966313845191471162031387225080472027728719720731417243863340023492061518059376663516822322816245731926643136503373555892800155517861 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2079 (m : ℕ) (h₀ : 2079 ≤ m) (h₁ : m < 2142) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2079 63
    309713447900055531598521206583002251649382044848280933906468286424091876053057886898303833434112514116044751481117467457782165000233944370058049848071 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2142 (m : ℕ) (h₀ : 2142 ≤ m) (h₁ : m < 2205) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2142 63
    923455456422980840624121647716099705729002568467084426510884657712426699972098867746605984414547433921769104117489348651720048957817089890872245650309 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2205 (m : ℕ) (h₀ : 2205 ≤ m) (h₁ : m < 2268) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2205 63
    27315223424050577154463130535589278387908149267597176086146553350518841442570969367314372443704924803409191750053080175126239636126481005948050243683211 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2268 (m : ℕ) (h₀ : 2268 ≤ m) (h₁ : m < 2331) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2268 63
    38362445317256482832182464574244293246912998137318493724779548602448971121018483876208403387826457268307769172719073054703942461363405530017650328175501 (by decide +kernel) h₀ h₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem small_2331 (m : ℕ) (h₀ : 2331 ≤ m) (h₁ : m < 2350) :
    smallCheck m = true :=
  smallCertificate_sound m _ (replayCertificate smallCertificate 2331 19
    3691427880777417382115569131388902465203962649 (by decide +kernel) h₀ h₁)

theorem small_checked (m : ℕ) (hm : m < 2350) : smallCheck m = true := by
  by_cases h0 : m < 63
  · exact small_0 m (by omega) h0
  by_cases h63 : m < 126
  · exact small_63 m (by omega) h63
  by_cases h126 : m < 189
  · exact small_126 m (by omega) h126
  by_cases h189 : m < 252
  · exact small_189 m (by omega) h189
  by_cases h252 : m < 315
  · exact small_252 m (by omega) h252
  by_cases h315 : m < 378
  · exact small_315 m (by omega) h315
  by_cases h378 : m < 441
  · exact small_378 m (by omega) h378
  by_cases h441 : m < 504
  · exact small_441 m (by omega) h441
  by_cases h504 : m < 567
  · exact small_504 m (by omega) h504
  by_cases h567 : m < 630
  · exact small_567 m (by omega) h567
  by_cases h630 : m < 693
  · exact small_630 m (by omega) h630
  by_cases h693 : m < 756
  · exact small_693 m (by omega) h693
  by_cases h756 : m < 819
  · exact small_756 m (by omega) h756
  by_cases h819 : m < 882
  · exact small_819 m (by omega) h819
  by_cases h882 : m < 945
  · exact small_882 m (by omega) h882
  by_cases h945 : m < 1008
  · exact small_945 m (by omega) h945
  by_cases h1008 : m < 1071
  · exact small_1008 m (by omega) h1008
  by_cases h1071 : m < 1134
  · exact small_1071 m (by omega) h1071
  by_cases h1134 : m < 1197
  · exact small_1134 m (by omega) h1134
  by_cases h1197 : m < 1260
  · exact small_1197 m (by omega) h1197
  by_cases h1260 : m < 1323
  · exact small_1260 m (by omega) h1260
  by_cases h1323 : m < 1386
  · exact small_1323 m (by omega) h1323
  by_cases h1386 : m < 1449
  · exact small_1386 m (by omega) h1386
  by_cases h1449 : m < 1512
  · exact small_1449 m (by omega) h1449
  by_cases h1512 : m < 1575
  · exact small_1512 m (by omega) h1512
  by_cases h1575 : m < 1638
  · exact small_1575 m (by omega) h1575
  by_cases h1638 : m < 1701
  · exact small_1638 m (by omega) h1638
  by_cases h1701 : m < 1764
  · exact small_1701 m (by omega) h1701
  by_cases h1764 : m < 1827
  · exact small_1764 m (by omega) h1764
  by_cases h1827 : m < 1890
  · exact small_1827 m (by omega) h1827
  by_cases h1890 : m < 1953
  · exact small_1890 m (by omega) h1890
  by_cases h1953 : m < 2016
  · exact small_1953 m (by omega) h1953
  by_cases h2016 : m < 2079
  · exact small_2016 m (by omega) h2016
  by_cases h2079 : m < 2142
  · exact small_2079 m (by omega) h2079
  by_cases h2142 : m < 2205
  · exact small_2142 m (by omega) h2142
  by_cases h2205 : m < 2268
  · exact small_2205 m (by omega) h2205
  by_cases h2268 : m < 2331
  · exact small_2268 m (by omega) h2268
  exact small_2331 m (by omega) hm

end GrahamFinish

theorem OMA.solution : type_of% @OMA.S_oeis_a006255.main :=
  GrahamBase.solve_from_boundary
    (GrahamFinish.boundary GrahamRow.all_valid GrahamFinish.large_checked GrahamFinish.small_checked)
