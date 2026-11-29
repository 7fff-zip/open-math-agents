import OMAStatements.S_oeis_a082130

namespace OMA.S_oeis_a082130

private theorem odd_cast {p : ℕ} (hp : Odd p) : Odd (p : ℤ) := by
  obtain ⟨s, hs⟩ := hp
  exact ⟨s, by exact_mod_cast hs⟩

private theorem even_prime_eq_two {x : ℤ} (hx : positivePrime x) (he : Even x) :
    x = 2 := by
  obtain ⟨r, hr, rfl⟩ := hx
  have hd : (2 : ℤ) ∣ (r : ℤ) := even_iff_two_dvd.mp he
  have hd' : 2 ∣ r := Int.natCast_dvd_natCast.mp hd
  have heq : 2 = r := (Nat.dvd_prime hr).mp hd' |>.resolve_left (by decide)
  exact_mod_cast heq.symm

private theorem avoid_zero_constant {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    {q v p : K} (hq : q ≠ 0) (hv : v ≠ 0) :
    ∃ k : ℤ, (k : K) * q ≠ 0 ∧ v + (k : K) * p ≠ 0 := by
  by_cases h : v + p = 0
  · refine ⟨2, by simpa using mul_ne_zero h₂ hq, ?_⟩
    intro hz
    push_cast at hz
    apply hv
    linear_combination 2 * h - hz
  · exact ⟨1, by simpa using hq, by simpa using h⟩

private theorem avoid_odd_prime (r : ℕ) (hr : r.Prime) (hr₂ : r ≠ 2)
    {p q : ℕ} {a b : ℤ} (hab : a * p - b * q = 1) :
    ∃ k : ℤ, ¬ (r : ℤ) ∣ (2 * a + k * q) * (2 * b + k * p) := by
  let : Fact r.Prime := ⟨hr⟩
  have h₂ : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 r).mp (by exact_mod_cast hz)
    have hd' : r ∣ 2 := Int.natCast_dvd_natCast.mp hd
    exact hr₂ ((Nat.dvd_prime Nat.prime_two).mp hd' |>.resolve_left hr.ne_one)
  let u : ZMod r := (2 * a : ℤ)
  let v : ZMod r := (2 * b : ℤ)
  -- A zero constant forces its slope and the other constant to be nonzero.
  have hdet : (p : ZMod r) * u - (q : ZMod r) * v = 2 := by
    have h : (p : ℤ) * (2 * a) - (q : ℤ) * (2 * b) = 2 := by
      linear_combination 2 * hab
    simpa [u, v] using congrArg (fun x : ℤ => (x : ZMod r)) h
  have hgood : ∃ k : ℤ, u + (k : ZMod r) * q ≠ 0 ∧ v + (k : ZMod r) * p ≠ 0 := by
    by_cases hu : u = 0
    · have hq : (q : ZMod r) ≠ 0 := by
        intro hq
        exact h₂ (by simpa [hu, hq] using hdet.symm)
      have hv : v ≠ 0 := by
        intro hv
        exact h₂ (by simpa [hu, hv] using hdet.symm)
      simpa [hu] using avoid_zero_constant h₂ hq hv
    · by_cases hv : v = 0
      · have hp : (p : ZMod r) ≠ 0 := by
          intro hp
          exact h₂ (by simpa [hv, hp] using hdet.symm)
        obtain ⟨k, hk₁, hk₂⟩ := avoid_zero_constant h₂ hp hu
        exact ⟨k, hk₂, by simpa [hv] using hk₁⟩
      · exact ⟨0, by simpa using hu, by simpa using hv⟩
  obtain ⟨k, hk₁, hk₂⟩ := hgood
  refine ⟨k, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [u, v] using mul_ne_zero hk₁ hk₂

private theorem avoid_two {p q : ℕ} (hp : Odd p) (hq : Odd q) (a b : ℤ) :
    ∃ k : ℤ, ¬ (2 : ℤ) ∣ (2 * a + k * q) * (2 * b + k * p) := by
  refine ⟨1, ?_⟩
  obtain ⟨s, hs⟩ := odd_cast hp
  obtain ⟨t, ht⟩ := odd_cast hq
  have hu : Odd (2 * a + (1 : ℤ) * q) := ⟨a + t, by omega⟩
  have hv : Odd (2 * b + (1 : ℤ) * p) := ⟨b + s, by omega⟩
  obtain ⟨j, hj⟩ := hu.mul hv
  rintro ⟨i, hi⟩
  omega

private theorem construct_term {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : Odd p) (hqodd : Odd q) {a b k : ℤ} (hab : a * p - b * q = 1)
    (hu : positivePrime (2 * a + k * q)) (hv : positivePrime (2 * b + k * p)) :
    let n := a * p + (k * q * p - 1) / 2
    n ∈ terms ∧ 2 * n - 1 = (2 * b + k * p) * q ∧
      2 * n + 1 = (2 * a + k * q) * p := by
  have hpodd' := odd_cast hpodd
  have hqodd' := odd_cast hqodd
  have hdet : (2 * a + k * q) * (p : ℤ) - (2 * b + k * p) * q = 2 := by
    linear_combination 2 * hab
  have hk : Odd k := by
    refine ⟨k / 2, ?_⟩
    by_contra h
    -- At an even input both prime values would be 2.
    have he : k = 2 * (k / 2) := by omega
    have hu₂ := even_prime_eq_two hu
      ⟨a + (k / 2) * q, by linear_combination (q : ℤ) * he⟩
    have hv₂ := even_prime_eq_two hv
      ⟨b + (k / 2) * p, by linear_combination (p : ℤ) * he⟩
    rw [hu₂, hv₂] at hdet
    obtain ⟨s, hs⟩ := hpodd'
    obtain ⟨t, ht⟩ := hqodd'
    omega
  obtain ⟨j, hj⟩ := (hk.mul hqodd').mul hpodd'
  dsimp only
  let n := a * p + (k * q * p - 1) / 2
  have hdiv : 2 * ((k * q * p - 1) / 2) = k * q * p - 1 := by omega
  have hplus : 2 * n + 1 = (2 * a + k * q) * p := by
    dsimp [n]
    linear_combination hdiv
  have hminus : 2 * n - 1 = (2 * b + k * p) * q := by
    linarith
  obtain ⟨u, huPrime, hu⟩ := hu
  obtain ⟨v, hvPrime, hv⟩ := hv
  have hpos : (0 : ℤ) < (v : ℤ) * q :=
    mul_pos (by exact_mod_cast hvPrime.pos) (by exact_mod_cast hq.pos)
  rw [← hv, ← hminus] at hpos
  refine ⟨⟨by omega, ⟨v, q, hvPrime, hq, hminus.trans ?_⟩,
      ⟨u, p, huPrime, hp, hplus.trans ?_⟩⟩, hminus, hplus⟩
  · rw [hv]
  · rw [hu]

end OMA.S_oeis_a082130

open OMA.S_oeis_a082130 in
theorem OMA.solution : type_of% @OMA.S_oeis_a082130.main := by
  intro hd p q hp hq hpodd hqodd _ a b hab
  let slope : Fin 2 → ℤ := ![q, p]
  let shift : Fin 2 → ℤ := ![2 * a, 2 * b]
  have hslope (i : Fin 2) : 0 < slope i := by
    fin_cases i
    · change (0 : ℤ) < (q : ℤ)
      exact_mod_cast hq.pos
    · change (0 : ℤ) < (p : ℤ)
      exact_mod_cast hp.pos
  have hadm (r : ℕ) (hr : r.Prime) :
      ∃ k : ℤ, ¬ (r : ℤ) ∣ ∏ i, (slope i * k + shift i) := by
    have h : ∃ k : ℤ, ¬ (r : ℤ) ∣ (2 * a + k * q) * (2 * b + k * p) := by
      by_cases hr₂ : r = 2
      · subst r
        exact avoid_two hpodd hqodd a b
      · exact avoid_odd_prime r hr hr₂ hab
    simpa [Fin.prod_univ_two, slope, shift, add_comm, mul_comm] using h
  refine ⟨(hd 2 slope shift hslope hadm).mono ?_, ?_⟩
  · intro k hk
    refine ⟨?_, ?_⟩
    · simpa [slope, shift, add_comm, mul_comm] using hk.2 (0 : Fin 2)
    · simpa [slope, shift, add_comm, mul_comm] using hk.2 (1 : Fin 2)
  · intro k hu hv
    exact construct_term hp hq hpodd hqodd hab hu hv
