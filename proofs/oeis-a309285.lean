import OMAStatements.S_oeis_a309285

namespace A309285

open OMA.S_oeis_a309285

/-- If every prime factor of `k` is `1` mod `M`, so is `k`. -/
theorem mod_one (M : ℕ) : ∀ k : ℕ, k ≠ 0 →
    (∀ r : ℕ, r.Prime → r ∣ k → r ≡ 1 [MOD M]) → k ≡ 1 [MOD M] := by
  intro k
  induction k using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact Nat.ModEq.refl 1
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro hab h
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have h1 := iha ha (fun r hr hd => h r hr (Dvd.dvd.mul_right hd b))
    have h2 := ihb hb (fun r hr hd => h r hr (Dvd.dvd.mul_left hd a))
    simpa using h1.mul h2

/-- A prime `q` with `q ^ h = -1` modulo `k = 2 h + 1` is not a square modulo `k`. -/
theorem nonsq (k h e m q : ℕ) (hk : k = 2 * h + 1) (hh : h = 2 ^ e * m) (hm : Odd m)
    (hq : (q : ZMod k) ^ h = -1) : ¬ IsSquare (q : ZMod k) := by
  rintro ⟨s, hs⟩
  have key : ∀ r : ℕ, r.Prime → r ∣ k → r ≡ 1 [MOD 2 ^ (e + 1 + 1)] := by
    intro r hr hrk
    haveI : Fact r.Prime := ⟨hr⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    have hr3 : 2 < r := by
      have := hr.two_le
      omega
    haveI : Fact (2 < r) := ⟨hr3⟩
    have hs' : (q : ZMod r) = ZMod.castHom hrk (ZMod r) s * ZMod.castHom hrk (ZMod r) s := by
      have := congrArg (ZMod.castHom hrk (ZMod r)) hs
      rwa [map_natCast, map_mul] at this
    have hq' : (q : ZMod r) ^ h = -1 := by
      have := congrArg (ZMod.castHom hrk (ZMod r)) hq
      rwa [map_pow, map_natCast, map_neg, map_one] at this
    obtain ⟨z, hz⟩ : ∃ z : ZMod r, z = ZMod.castHom hrk (ZMod r) s := ⟨_, rfl⟩
    rw [← hz] at hs'
    obtain ⟨y, hy⟩ : ∃ y : ZMod r, y = z ^ m := ⟨_, rfl⟩
    have h1 : y ^ 2 ^ (e + 1) = -1 := by
      have e1 : z ^ (m * 2 ^ (e + 1)) = (z * z) ^ h := by
        rw [← pow_two, ← pow_mul, hh]
        congr 1
        ring
      rw [hy, ← pow_mul, e1, ← hs', hq']
    have h2 : ¬ y ^ 2 ^ (e + 1) = 1 := by
      rw [h1]
      exact ZMod.neg_one_ne_one
    have h3 : y ^ 2 ^ (e + 1 + 1) = 1 := by
      rw [pow_succ 2 (e + 1), pow_mul, h1, neg_one_sq]
    have ho : orderOf y = 2 ^ (e + 1 + 1) := orderOf_eq_prime_pow h2 h3
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at h3
      exact zero_ne_one h3
    have h4 : orderOf y ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
    rw [ho] at h4
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr h4).symm
  have hk0 : k ≠ 0 := by omega
  have hmod := mod_one (2 ^ (e + 1 + 1)) k hk0 key
  have hd : 2 ^ (e + 1 + 1) ∣ k - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mp hmod.symm
  have hk1 : k - 1 = 2 ^ (e + 1) * m := by
    rw [hk, hh, Nat.add_sub_cancel]
    ring
  rw [hk1, pow_succ 2 (e + 1)] at hd
  have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2m)

theorem exists_unit {R : Type*} [Monoid R] (x : R) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) :
    ∃ u : Rˣ, (u : R) = x := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨⟨x, x ^ n', by rw [← pow_succ']; exact hx, by rw [← pow_succ]; exact hx⟩, rfl⟩

/-- In a finite cyclic group containing an element of order `2 ^ (e + 1)`, an element killed by
`2 ^ e * m` with `m` odd is a square. -/
theorem cyc_sq {G : Type*} [Group G] [IsCyclic G] [Finite G] (u w : G) (h e m : ℕ)
    (hh : h = 2 ^ e * m) (hm : Odd m) (hu : u ^ h = 1) (hw1 : ¬ w ^ 2 ^ e = 1)
    (hw2 : w ^ 2 ^ (e + 1) = 1) : ∃ v : G, u = v * v := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hog : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have how : orderOf w = 2 ^ (e + 1) := orderOf_eq_prime_pow hw1 hw2
  have hd : 2 ^ (e + 1) ∣ orderOf g := by
    rw [hog, ← how]
    exact orderOf_dvd_natCard w
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr (hg u))
  have h1 : g ^ (i * h) = 1 := by rw [pow_mul, hi, hu]
  have h2 : 2 ^ (e + 1) ∣ i * h := hd.trans (orderOf_dvd_of_pow_eq_one h1)
  have h3 : 2 ∣ i * m := by
    have e1 : i * h = 2 ^ e * (i * m) := by
      rw [hh]
      ring
    have e2 : 2 ^ e * 2 ∣ 2 ^ e * (i * m) := by
      rw [← e1, ← pow_succ]
      exact h2
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) e2
  have h4 : 2 ∣ i := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h3 with h | h
    · exact h
    · exact absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hm)
  obtain ⟨t, rfl⟩ := h4
  refine ⟨g ^ t, ?_⟩
  rw [← hi, ← pow_add]
  congr 1
  ring

/-- If `c ^ h = 1` and `2 ^ h = -1` modulo an odd `j`, then `c` is a square modulo `j`. -/
theorem sq_aux (h e m c : ℕ) (hh : h = 2 ^ e * m) (hm : Odd m) : ∀ j : ℕ, Odd j →
    (c : ZMod j) ^ h = 1 → ((2 : ℕ) : ZMod j) ^ h = -1 → IsSquare (c : ZMod j) := by
  have hh0 : h ≠ 0 := by
    rw [hh]
    refine mul_ne_zero (by positivity) ?_
    rintro rfl
    exact absurd hm (by decide)
  intro j
  induction j using Nat.recOnPosPrimePosCoprime with
  | prime_pow r a hr ha =>
    intro hodd hc h2
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow).mpr ⟨even_two, ha.ne'⟩)
    haveI : IsCyclic (ZMod (r ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow r hr hr2 a
    have hlt : 2 < r ^ a := by
      have h3 : 3 ≤ r := by
        have := hr.two_le
        omega
      calc 2 < r := by omega
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ a := Nat.pow_le_pow_right (by omega) ha
    haveI : Fact (2 < r ^ a) := ⟨hlt⟩
    haveI : NeZero (r ^ a) := ⟨by omega⟩
    obtain ⟨uc, huc⟩ := exists_unit (c : ZMod (r ^ a)) h hh0 hc
    obtain ⟨u2, hu2⟩ := exists_unit ((2 : ℕ) : ZMod (r ^ a)) (2 * h) (by omega)
      (by rw [pow_mul', h2, neg_one_sq])
    have e1 : uc ^ h = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, huc, hc, Units.val_one])
    have e2 : (u2 ^ m) ^ 2 ^ e = -1 := by
      apply Units.ext
      rw [← pow_mul, Units.val_pow_eq_pow_val, hu2, Units.val_neg, Units.val_one, ← h2, hh]
      congr 1
      ring
    have e3 : ¬ (u2 ^ m) ^ 2 ^ e = 1 := by
      rw [e2]
      intro hneg
      have := congrArg Units.val hneg
      rw [Units.val_neg, Units.val_one] at this
      exact ZMod.neg_one_ne_one this
    have e4 : (u2 ^ m) ^ 2 ^ (e + 1) = 1 := by
      rw [pow_succ 2 e, pow_mul, e2, neg_one_sq]
    obtain ⟨v, hv⟩ := cyc_sq uc (u2 ^ m) h e m hh hm e1 e3 e4
    exact ⟨(v : ZMod (r ^ a)), by rw [← huc, hv, Units.val_mul]⟩
  | zero =>
    intro h0
    exact absurd h0 (by decide)
  | one =>
    intro _ _ _
    exact ⟨0, Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hc h2
    have oab := Nat.odd_mul.mp hodd
    have da : a ∣ a * b := Dvd.intro b rfl
    have db : b ∣ a * b := Dvd.intro_left a rfl
    obtain ⟨x, hx⟩ := iha oab.1
      (by
        have := congrArg (ZMod.castHom da (ZMod a)) hc
        rwa [map_pow, map_natCast, map_one] at this)
      (by
        have := congrArg (ZMod.castHom da (ZMod a)) h2
        rwa [map_pow, map_natCast, map_neg, map_one] at this)
    obtain ⟨y, hy⟩ := ihb oab.2
      (by
        have := congrArg (ZMod.castHom db (ZMod b)) hc
        rwa [map_pow, map_natCast, map_one] at this)
      (by
        have := congrArg (ZMod.castHom db (ZMod b)) h2
        rwa [map_pow, map_natCast, map_neg, map_one] at this)
    refine ⟨(ZMod.chineseRemainder hab).symm (x, y), ?_⟩
    apply (ZMod.chineseRemainder hab).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_natCast, Prod.ext_iff]
    exact ⟨by simpa using hx, by simpa using hy⟩

/-- Finite table: an odd `k < 341` with `2 ^ ((k - 1) / 2) = 1` modulo `k` has no proper divisor. -/
theorem table : ∀ k < 341, (1 < k ∧ k % 2 = 1 ∧ 2 ^ ((k - 1) / 2) % k = 1) →
    ∀ d < k, 2 ≤ d → k % d ≠ 0 := by
  decide +kernel

end A309285

open OMA.S_oeis_a309285 in
/-- For `n ≥ 2` the least prime quadratic residue modulo any candidate is `prime(n)`;
the least candidate for `n = 1` is `341`, and `2` is not a square modulo `341`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a309285.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hn hc
    have hc' : 1 < k ∧ Odd k ∧ ¬ k.Prime ∧
        ((Nat.nth Nat.Prime (n - 1) : ℕ) : ZMod k) ^ ((k - 1) / 2) = 1 ∧
        ∀ q : ℕ, q.Prime → q < Nat.nth Nat.Prime (n - 1) →
          (q : ZMod k) ^ ((k - 1) / 2) = -1 := hc
    show IsSquare ((Nat.nth Nat.Prime (n - 1) : ℕ) : ZMod k) ∧
      ∀ q : ℕ, q.Prime → q < Nat.nth Nat.Prime (n - 1) → ¬ IsSquare (q : ZMod k)
    have hp3 : 2 < Nat.nth Nat.Prime (n - 1) := by
      have := Nat.add_two_le_nth_prime (n - 1)
      omega
    generalize Nat.nth Nat.Prime (n - 1) = p at hc' hp3 ⊢
    obtain ⟨h1, hodd, -, hP, hQ⟩ := hc'
    obtain ⟨h, rfl⟩ := hodd
    have hh0 : h ≠ 0 := by omega
    obtain ⟨e, m, hm, hh⟩ := Nat.exists_eq_two_pow_mul_odd hh0
    have hdiv : (2 * h + 1 - 1) / 2 = h := by omega
    simp only [hdiv] at hP hQ
    have h2 := hQ 2 Nat.prime_two hp3
    refine ⟨A309285.sq_aux h e m p hh hm (2 * h + 1) ⟨h, rfl⟩ hP h2, ?_⟩
    intro q hq hqp
    exact A309285.nonsq (2 * h + 1) h e m q rfl hh hm (hQ q hq hqp)
  · show 1 < 341 ∧ Odd 341 ∧ ¬ Nat.Prime 341 ∧
        ((Nat.nth Nat.Prime (1 - 1) : ℕ) : ZMod 341) ^ ((341 - 1) / 2) = 1 ∧
        ∀ q : ℕ, q.Prime → q < Nat.nth Nat.Prime (1 - 1) →
          (q : ZMod 341) ^ ((341 - 1) / 2) = -1
    have e0 : Nat.nth Nat.Prime (1 - 1) = 2 := Nat.nth_prime_zero_eq_two
    rw [e0]
    refine ⟨by norm_num, ⟨170, by norm_num⟩, by norm_num, ?_, ?_⟩
    · have e170 : (341 - 1) / 2 = 170 := by norm_num
      rw [e170]
      have key : ((2 ^ 170 : ℕ) : ZMod 341) = ((1 : ℕ) : ZMod 341) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
      rw [Nat.cast_pow, Nat.cast_one] at key
      exact key
    · intro q hq hq2
      have := hq.two_le
      omega
  · intro k hk hc
    have hc' : 1 < k ∧ Odd k ∧ ¬ k.Prime ∧
        ((Nat.nth Nat.Prime (1 - 1) : ℕ) : ZMod k) ^ ((k - 1) / 2) = 1 ∧
        ∀ q : ℕ, q.Prime → q < Nat.nth Nat.Prime (1 - 1) →
          (q : ZMod k) ^ ((k - 1) / 2) = -1 := hc
    have e0 : Nat.nth Nat.Prime (1 - 1) = 2 := Nat.nth_prime_zero_eq_two
    rw [e0] at hc'
    obtain ⟨h1, hodd, hnp, hP, -⟩ := hc'
    have hmod : 2 ^ ((k - 1) / 2) % k = 1 := by
      have e1 : ((2 ^ ((k - 1) / 2) : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) := by
        rw [Nat.cast_pow, Nat.cast_one]
        exact hP
      have e2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e1
      rwa [Nat.mod_eq_of_lt h1] at e2
    have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
    have htab := A309285.table k hk ⟨h1, hodd', hmod⟩
    apply hnp
    rw [Nat.prime_def_lt]
    refine ⟨h1, fun d hd hdk => ?_⟩
    by_contra hne
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hdk
      omega
    exact htab d hd (by omega) (Nat.mod_eq_zero_of_dvd hdk)
  · rintro ⟨s, hs⟩
    have h11 : (11 : ℕ) ∣ 341 := by norm_num
    have := congrArg (ZMod.castHom h11 (ZMod 11)) hs
    rw [map_mul, map_ofNat] at this
    exact (by decide : ∀ t : ZMod 11, (2 : ZMod 11) ≠ t * t) _ this
