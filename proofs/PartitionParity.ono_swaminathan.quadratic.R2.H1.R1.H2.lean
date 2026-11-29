import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H1_R1

/-!
Necessary direction of the theorem of Christol over the field with two elements:
a power series that is algebraic over the rational functions has a finite binary kernel.

Outline. Algebraicity gives a linear relation among the iterated squares of the series with
polynomial coefficients. The Cartier operators (even and odd part) lower the least index of a
nonzero coefficient, which yields a relation whose coefficient of the series itself is nonzero
(the lemma of Ore). With that relation, a finite set of series described by coefficient tuples of
bounded degree contains the series and is stable under both Cartier operators, and every member
of the binary kernel is obtained from the series by iterating these operators.
-/

open PowerSeries
open scoped BigOperators LaurentSeries RatFunc PowerSeries

namespace OMA.ChristolTwo

/-- The Cartier operator picking the coefficients in the residue class `r` modulo two. -/
noncomputable def cart (r : ℕ) (u : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n + r) u

lemma coeff_cart (r n : ℕ) (u : PowerSeries (ZMod 2)) :
    PowerSeries.coeff n (cart r u) = PowerSeries.coeff (2 * n + r) u := by
  simp [cart]

lemma sq_eq_expand (A : PowerSeries (ZMod 2)) : A ^ 2 = A.expand 2 (by decide) := by
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) A 1
  have h2 : iterateFrobenius (ZMod 2) 2 1 = RingHom.id (ZMod 2) := by
    ext x
    exact ZMod.pow_card_pow x
  rw [h2, MvPowerSeries.map_id] at h
  exact h.symm

lemma coeff_sq (A : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (A ^ 2) = if 2 ∣ n then PowerSeries.coeff (n / 2) A else 0 := by
  rw [sq_eq_expand, PowerSeries.coeff_expand]

lemma add_self_ps (u : PowerSeries (ZMod 2)) : u + u = 0 := by
  ext n
  simp only [map_add, map_zero]
  exact CharTwo.add_self_eq_zero _

lemma eq_of_add_eq_zero {u v : PowerSeries (ZMod 2)} (h : u + v = 0) : u = v := by
  calc u = u + (v + v) := by rw [add_self_ps, add_zero]
    _ = (u + v) + v := by ring
    _ = v := by rw [h, zero_add]

lemma cart_add (r : ℕ) (u v : PowerSeries (ZMod 2)) : cart r (u + v) = cart r u + cart r v := by
  ext n
  simp [coeff_cart]

lemma cart_zero' (r : ℕ) : cart r (0 : PowerSeries (ZMod 2)) = 0 := by
  ext n
  simp [coeff_cart]

lemma cart_sum (r : ℕ) (s : Finset ℕ) (u : ℕ → PowerSeries (ZMod 2)) :
    cart r (∑ i ∈ s, u i) = ∑ i ∈ s, cart r (u i) := by
  ext n
  simp [coeff_cart, map_sum]

lemma cart_zero_sq (A : PowerSeries (ZMod 2)) : cart 0 (A ^ 2) = A := by
  ext n
  simp [coeff_cart, coeff_sq]

lemma cart_one_sq (A : PowerSeries (ZMod 2)) : cart 1 (A ^ 2) = 0 := by
  ext n
  rw [coeff_cart, coeff_sq, if_neg (by omega)]
  simp

lemma cart_zero_X_sq (A : PowerSeries (ZMod 2)) : cart 0 (PowerSeries.X * A ^ 2) = 0 := by
  ext n
  rw [coeff_cart]
  cases n with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul, coeff_sq,
      if_neg (by omega)]
    simp

lemma cart_one_X_sq (A : PowerSeries (ZMod 2)) : cart 1 (PowerSeries.X * A ^ 2) = A := by
  ext n
  rw [coeff_cart, PowerSeries.coeff_succ_X_mul, coeff_sq, if_pos (by omega),
    Nat.mul_div_cancel_left n (by decide : 0 < 2)]

lemma decomp (u : PowerSeries (ZMod 2)) :
    u = (cart 0 u) ^ 2 + PowerSeries.X * (cart 1 u) ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : PowerSeries.coeff (2 * m) ((cart 0 u) ^ 2) = PowerSeries.coeff (2 * m) u := by
      rw [coeff_sq, if_pos (by omega), Nat.mul_div_cancel_left m (by decide : 0 < 2), coeff_cart,
        add_zero]
    have h2 : PowerSeries.coeff (2 * m) (PowerSeries.X * (cart 1 u) ^ 2) = 0 := by
      cases m with
      | zero => simp
      | succ k =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul, coeff_sq,
          if_neg (by omega)]
    rw [map_add, h1, h2, add_zero]
  · have h1 : PowerSeries.coeff (2 * m + 1) ((cart 0 u) ^ 2) = 0 := by
      rw [coeff_sq, if_neg (by omega)]
    have h2 : PowerSeries.coeff (2 * m + 1) (PowerSeries.X * (cart 1 u) ^ 2) =
        PowerSeries.coeff (2 * m + 1) u := by
      rw [PowerSeries.coeff_succ_X_mul, coeff_sq, if_pos (by omega),
        Nat.mul_div_cancel_left m (by decide : 0 < 2), coeff_cart]
    rw [map_add, h1, h2, zero_add]

lemma cart_mul_sq (r : ℕ) (hr : r < 2) (u v : PowerSeries (ZMod 2)) :
    cart r (u * v ^ 2) = cart r u * v := by
  have h : u * v ^ 2 = (cart 0 u * v) ^ 2 + PowerSeries.X * (cart 1 u * v) ^ 2 := by
    conv_lhs => rw [decomp u]
    ring
  rw [h, cart_add]
  interval_cases r
  · rw [cart_zero_sq, cart_zero_X_sq, add_zero]
  · rw [cart_one_sq, cart_one_X_sq, zero_add]


/-- The coefficients beyond `N` vanish. -/
def Bdd (N : ℕ) (u : PowerSeries (ZMod 2)) : Prop := ∀ n, N < n → PowerSeries.coeff n u = 0

lemma Bdd.mono {N N' : ℕ} {u : PowerSeries (ZMod 2)} (hu : Bdd N u) (h : N ≤ N') : Bdd N' u :=
  fun n hn => hu n (lt_of_le_of_lt h hn)

lemma Bdd.add {N : ℕ} {u v : PowerSeries (ZMod 2)} (hu : Bdd N u) (hv : Bdd N v) :
    Bdd N (u + v) := by
  intro n hn
  rw [map_add, hu n hn, hv n hn, add_zero]

lemma Bdd.mul {N B : ℕ} {u v : PowerSeries (ZMod 2)} (hu : Bdd N u) (hv : Bdd B v) :
    Bdd (N + B) (u * v) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hij' : i + j = n := by simpa using hij
  by_cases hi : N < i
  · rw [hu i hi, zero_mul]
  · rw [hv j (by omega), mul_zero]

lemma Bdd.cart {N r : ℕ} {u : PowerSeries (ZMod 2)} (hu : Bdd (2 * N) u) : Bdd N (cart r u) := by
  intro n hn
  rw [coeff_cart]
  exact hu _ (by omega)

lemma bdd_zero (N : ℕ) : Bdd N 0 := fun n _ => by simp

lemma bdd_one : Bdd 0 (1 : PowerSeries (ZMod 2)) := by
  intro n hn
  rw [PowerSeries.coeff_one, if_neg (by omega)]

lemma exists_bdd_mul {u v : PowerSeries (ZMod 2)} (hu : ∃ N, Bdd N u) (hv : ∃ N, Bdd N v) :
    ∃ N, Bdd N (u * v) := by
  obtain ⟨N, hN⟩ := hu
  obtain ⟨M, hM⟩ := hv
  exact ⟨N + M, hN.mul hM⟩

lemma exists_bdd_pow (u : PowerSeries (ZMod 2)) (hu : ∃ N, Bdd N u) (k : ℕ) :
    ∃ N, Bdd N (u ^ k) := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero]; exact bdd_one⟩
  | succ k ih =>
    rw [pow_succ]
    exact exists_bdd_mul ih hu

lemma bdd_coe (p : Polynomial (ZMod 2)) : Bdd p.natDegree (p : PowerSeries (ZMod 2)) := by
  intro n hn
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

lemma finite_bdd (N : ℕ) : {u : PowerSeries (ZMod 2) | Bdd N u}.Finite := by
  have hinj : Set.InjOn
      (fun (u : PowerSeries (ZMod 2)) (i : Fin (N + 1)) => PowerSeries.coeff (i : ℕ) u)
      {u | Bdd N u} := by
    intro u hu v hv h
    ext n
    by_cases hn : n < N + 1
    · exact congrFun h ⟨n, hn⟩
    · rw [hu n (by omega), hv n (by omega)]
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

lemma key (D : PowerSeries (ZMod 2)) (hD : D ≠ 0) (d N : ℕ) (W V β : ℕ → PowerSeries (ZMod 2))
    (h0 : W 0 = ∑ i ∈ Finset.range d, β i * W (i + 1))
    (hsq : ∀ i < d, W (i + 1) = (V i) ^ 2)
    (hDV : ∀ i < d, D * V i = W i)
    (hβ : ∀ i < d, Bdd N (β i)) :
    {k : PowerSeries (ZMod 2) | ∃ e : ℕ → PowerSeries (ZMod 2), (∀ i, Bdd N (e i)) ∧
      D ^ 2 * k = ∑ i ∈ Finset.range (d + 1), e i * W i}.Finite ∧
    ∀ r < 2, ∀ k : PowerSeries (ZMod 2),
      (∃ e : ℕ → PowerSeries (ZMod 2), (∀ i, Bdd N (e i)) ∧
        D ^ 2 * k = ∑ i ∈ Finset.range (d + 1), e i * W i) →
      (∃ e : ℕ → PowerSeries (ZMod 2), (∀ i, Bdd N (e i)) ∧
        D ^ 2 * cart r k = ∑ i ∈ Finset.range (d + 1), e i * W i) := by
  constructor
  · have hT : ((fun e : Fin (d + 1) → PowerSeries (ZMod 2) => ∑ i : Fin (d + 1), e i * W i) ''
        (Set.univ.pi fun _ => {u | Bdd N u})).Finite :=
      (Set.Finite.pi fun _ => finite_bdd N).image _
    have hinj : Function.Injective (fun k : PowerSeries (ZMod 2) => D ^ 2 * k) :=
      mul_right_injective₀ (pow_ne_zero 2 hD)
    refine (hT.preimage hinj.injOn).subset ?_
    rintro k ⟨e, he, hk⟩
    refine ⟨fun i => e i, ?_, ?_⟩
    · intro i _
      exact he i
    · show ∑ i : Fin (d + 1), e i * W i = D ^ 2 * k
      rw [hk, Finset.sum_range]
  · rintro r hr k ⟨e, he, hk⟩
    have h1 : D ^ 2 * k = ∑ i ∈ Finset.range d, (e 0 * β i + e (i + 1)) * (V i) ^ 2 := by
      rw [hk, Finset.sum_range_succ', h0, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsq i (Finset.mem_range.mp hi)]
      ring
    have h2 : cart r k * D = ∑ i ∈ Finset.range d, cart r (e 0 * β i + e (i + 1)) * V i := by
      have h3 := congrArg (cart r) h1
      rw [mul_comm (D ^ 2) k, cart_mul_sq r hr, cart_sum] at h3
      rw [h3]
      apply Finset.sum_congr rfl
      intro i _
      exact cart_mul_sq r hr _ _
    refine ⟨fun i => if i < d then cart r (e 0 * β i + e (i + 1)) else 0, ?_, ?_⟩
    · intro i
      by_cases hi : i < d
      · simp only [if_pos hi]
        apply Bdd.cart
        have h4 := (he 0).mul (hβ i hi)
        rw [← two_mul] at h4
        exact h4.add ((he (i + 1)).mono (by omega))
      · simp only [if_neg hi]
        exact bdd_zero N
    · rw [Finset.sum_range_succ]
      simp only [lt_irrefl, if_false, zero_mul, add_zero]
      calc D ^ 2 * cart r k = D * (cart r k * D) := by ring
        _ = ∑ i ∈ Finset.range d, cart r (e 0 * β i + e (i + 1)) * (D * V i) := by
            rw [h2, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [if_pos (Finset.mem_range.mp hi), hDV i (Finset.mem_range.mp hi)]

lemma ore_step (f : PowerSeries (ZMod 2)) :
    ∀ (j d : ℕ) (c : ℕ → PowerSeries (ZMod 2)), (∀ i, ∃ N, Bdd N (c i)) → j ≤ d → c j ≠ 0 →
      (∀ i < j, c i = 0) → ∑ i ∈ Finset.range (d + 1), c i * f ^ (2 ^ i) = 0 →
      ∃ (d' : ℕ) (c' : ℕ → PowerSeries (ZMod 2)), (∀ i, ∃ N, Bdd N (c' i)) ∧ c' 0 ≠ 0 ∧
        ∑ i ∈ Finset.range (d' + 1), c' i * f ^ (2 ^ i) = 0 := by
  intro j
  induction j with
  | zero =>
    intro d c hb _ h0 _ hrel
    exact ⟨d, c, hb, h0, hrel⟩
  | succ j ih =>
    intro d c hb hjd hcj hlt hrel
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hc0 : c 0 = 0 := hlt 0 (Nat.succ_pos j)
    have h1 : ∑ i ∈ Finset.range (d' + 1), c (i + 1) * (f ^ (2 ^ i)) ^ 2 = 0 := by
      rw [Finset.sum_range_succ', hc0, zero_mul, add_zero] at hrel
      rw [← hrel]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, pow_succ]
    obtain ⟨r, hr, hne⟩ : ∃ r, r < 2 ∧ cart r (c (j + 1)) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      apply hcj
      rw [decomp (c (j + 1)), hcon 0 (by decide), hcon 1 (by decide)]
      simp
    have h2 : ∑ i ∈ Finset.range (d' + 1), cart r (c (i + 1)) * f ^ (2 ^ i) = 0 := by
      have h3 := congrArg (cart r) h1
      rw [cart_sum, cart_zero'] at h3
      rw [← h3]
      apply Finset.sum_congr rfl
      intro i _
      exact (cart_mul_sq r hr _ _).symm
    refine ih d' (fun i => cart r (c (i + 1))) ?_ (by omega) hne ?_ h2
    · intro i
      obtain ⟨N, hN⟩ := hb (i + 1)
      exact ⟨N, Bdd.cart (hN.mono (by omega))⟩
    · intro i hi
      show cart r (c (i + 1)) = 0
      rw [hlt (i + 1) (by omega), cart_zero']


lemma exists_relation (f : PowerSeries (ZMod 2))
    (hy : IsAlgebraic (RatFunc (ZMod 2)) ((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)) :
    ∃ (s : Finset ℕ) (p : ℕ → Polynomial (ZMod 2)),
      ∑ i ∈ s, (p i : PowerSeries (ZMod 2)) * f ^ (2 ^ i) = 0 ∧ ∃ i ∈ s, p i ≠ 0 := by
  classical
  have hint : IsIntegral (RatFunc (ZMod 2)) ((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) :=
    hy.isIntegral
  have hfd : FiniteDimensional (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2))
        {((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hnli : ¬ LinearIndependent (RatFunc (ZMod 2))
      (fun i : ℕ => ((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) ^ (2 ^ i)) := by
    intro hli
    let v : ℕ → IntermediateField.adjoin (RatFunc (ZMod 2))
        {((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)} := fun i =>
      ⟨((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) ^ (2 ^ i),
        pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _⟩
    have hv : LinearIndependent (RatFunc (ZMod 2)) v := by
      apply LinearIndependent.of_comp
        (IntermediateField.adjoin (RatFunc (ZMod 2))
          {((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)}).val.toLinearMap
      exact hli
    have hfin := hv.finite
    exact not_finite ℕ
  obtain ⟨s, g, hsum, i0, hi0, hgi0⟩ := not_linearIndependent_iff.mp hnli
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial (ZMod 2))) s g
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hb
  choose! p hp using hb
  refine ⟨s, p, ?_, i0, hi0, ?_⟩
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ZMod 2)
    rw [map_sum, map_zero]
    have hterm : ∀ i ∈ s, (HahnSeries.ofPowerSeries ℤ (ZMod 2))
        ((p i : PowerSeries (ZMod 2)) * f ^ (2 ^ i)) =
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (b : Polynomial (ZMod 2))) •
          (g i • ((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩) ^ (2 ^ i)) := by
      intro i hi
      rw [map_mul, map_pow, RatFunc.coe_coe, ← mul_smul,
        ← Algebra.smul_def (b : Polynomial (ZMod 2)) (g i), ← hp i hi, Algebra.smul_def]
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hsum, smul_zero]
  · intro h0
    have h := hp i0 hi0
    rw [h0, map_zero, Algebra.smul_def] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact nonZeroDivisors.coe_ne_zero b
        ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2))
          (RatFunc (ZMod 2)))).mp h1)
    · exact hgi0 h1


lemma exists_ore (f : PowerSeries (ZMod 2))
    (hy : IsAlgebraic (RatFunc (ZMod 2)) ((f : PowerSeries (ZMod 2)) : (ZMod 2)⸨X⸩)) :
    ∃ (d : ℕ) (c : ℕ → PowerSeries (ZMod 2)), (∀ i, ∃ N, Bdd N (c i)) ∧ c 0 ≠ 0 ∧
      ∑ i ∈ Finset.range (d + 1), c i * f ^ (2 ^ i) = 0 := by
  classical
  obtain ⟨s, p, hrel, i0, hi0, hpi0⟩ := exists_relation f hy
  let c : ℕ → PowerSeries (ZMod 2) := fun i => if i ∈ s then (p i : PowerSeries (ZMod 2)) else 0
  have hcb : ∀ i, ∃ N, Bdd N (c i) := by
    intro i
    by_cases hi : i ∈ s
    · refine ⟨(p i).natDegree, ?_⟩
      simp only [c, if_pos hi]
      exact bdd_coe (p i)
    · refine ⟨0, ?_⟩
      simp only [c, if_neg hi]
      exact bdd_zero 0
  have hsub : s ⊆ Finset.range (s.sup id + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hrel' : ∑ i ∈ Finset.range (s.sup id + 1), c i * f ^ (2 ^ i) = 0 := by
    rw [← hrel]
    symm
    rw [← Finset.sum_subset hsub (f := fun i => c i * f ^ (2 ^ i))]
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [c, if_pos hi]
    · intro i _ hi
      simp only [c, if_neg hi, zero_mul]
  have hci0 : c i0 ≠ 0 := by
    simp only [c, if_pos hi0]
    intro h
    exact hpi0 (Polynomial.coe_eq_zero_iff.mp h)
  have hex : ∃ j, c j ≠ 0 := ⟨i0, hci0⟩
  have hj : c (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hjmin : ∀ i < Nat.find hex, c i = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  have hjd : Nat.find hex ≤ s.sup id :=
    (Nat.find_min' hex hci0).trans (Finset.le_sup (f := id) hi0)
  exact ore_step f (Nat.find hex) (s.sup id) c hcb hjd hj hjmin hrel'

lemma mk_injective : Function.Injective (PowerSeries.mk : (ℕ → ZMod 2) → PowerSeries (ZMod 2)) := by
  intro g g' h
  funext n
  have h2 := congrArg (PowerSeries.coeff n) h
  simpa using h2

theorem christol (a : ℕ → ZMod 2)
    (ha : IsAlgebraic (RatFunc (ZMod 2)) ((PowerSeries.mk a) : (ZMod 2)⸨X⸩)) :
    {g : ℕ → ZMod 2 | ∃ e r : ℕ, r < 2 ^ e ∧ g = fun n => a (2 ^ e * n + r)}.Finite := by
  classical
  obtain ⟨d, c, hcb, hc0, hrel⟩ := exists_ore (PowerSeries.mk a) ha
  have hCf : c 0 * PowerSeries.mk a =
      ∑ i ∈ Finset.range d, c (i + 1) * (PowerSeries.mk a) ^ (2 ^ (i + 1)) := by
    rw [Finset.sum_range_succ', add_comm] at hrel
    have h := eq_of_add_eq_zero hrel
    rw [pow_zero, pow_one] at h
    exact h
  have hpd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hβb : ∀ i, ∃ N, Bdd N (c (i + 1) * (c 0) ^ (2 ^ (i + 1) - 2)) := fun i =>
    exists_bdd_mul (hcb (i + 1)) (exists_bdd_pow (c 0) (hcb 0) _)
  choose bβ hbβ using hβb
  obtain ⟨NC, hNC⟩ := hcb 0
  obtain ⟨hfin, hclosed⟩ := key ((c 0) ^ (2 ^ d)) (pow_ne_zero _ hc0) d
    ((Finset.range d).sup bβ ⊔ NC)
    (fun i => (c 0) ^ (2 ^ (d + 1) - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i))
    (fun i => (c 0) ^ (2 ^ d - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i))
    (fun i => c (i + 1) * (c 0) ^ (2 ^ (i + 1) - 2))
    (by
      have hterm : ∀ i ∈ Finset.range d,
          c (i + 1) * (c 0) ^ (2 ^ (i + 1) - 2) *
            ((c 0) ^ (2 ^ (d + 1) - 2 ^ (i + 1)) * (PowerSeries.mk a) ^ (2 ^ (i + 1))) =
          (c 0) ^ (2 ^ (d + 1) - 2) * (c (i + 1) * (PowerSeries.mk a) ^ (2 ^ (i + 1))) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h1 : 2 ≤ 2 ^ (i + 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (i + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have e1 : 2 ^ (d + 1) - 2 = (2 ^ (i + 1) - 2) + (2 ^ (d + 1) - 2 ^ (i + 1)) := by omega
        rw [e1, pow_add]
        ring
      show (c 0) ^ (2 ^ (d + 1) - 2 ^ 0) * (PowerSeries.mk a) ^ (2 ^ 0) = _
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hCf]
      have h3 : 2 ≤ 2 ^ (d + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have e2 : 2 ^ (d + 1) - 2 ^ 0 = (2 ^ (d + 1) - 2) + 1 := by omega
      rw [e2, pow_succ, pow_zero, pow_one]
      ring)
    (by
      intro i hi
      show (c 0) ^ (2 ^ (d + 1) - 2 ^ (i + 1)) * (PowerSeries.mk a) ^ (2 ^ (i + 1)) =
        ((c 0) ^ (2 ^ d - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i)) ^ 2
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.sub_mul, ← pow_succ, ← pow_succ])
    (by
      intro i hi
      show (c 0) ^ (2 ^ d) * ((c 0) ^ (2 ^ d - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i)) =
        (c 0) ^ (2 ^ (d + 1) - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i)
      have h1 : 2 ^ i ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have e1 : 2 ^ (d + 1) - 2 ^ i = 2 ^ d + (2 ^ d - 2 ^ i) := by omega
      rw [e1, pow_add]
      ring)
    (by
      intro i hi
      exact (hbβ i).mono (le_trans (Finset.le_sup (Finset.mem_range.mpr hi)) le_sup_left))
  have hmem : ∀ e r : ℕ, r < 2 ^ e →
      ∃ ε : ℕ → PowerSeries (ZMod 2), (∀ i, Bdd ((Finset.range d).sup bβ ⊔ NC) (ε i)) ∧
        ((c 0) ^ (2 ^ d)) ^ 2 * PowerSeries.mk (fun n => a (2 ^ e * n + r)) =
          ∑ i ∈ Finset.range (d + 1),
            ε i * ((c 0) ^ (2 ^ (d + 1) - 2 ^ i) * (PowerSeries.mk a) ^ (2 ^ i)) := by
    intro e
    induction e with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      refine ⟨fun i => if i = 0 then c 0 else 0, ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · simp only [if_pos hi]
          exact hNC.mono le_sup_right
        · simp only [if_neg hi]
          exact bdd_zero _
      · rw [Finset.sum_eq_single 0]
        · simp only [if_true, pow_zero, one_mul, add_zero, pow_one]
          have e3 : 2 ^ d * 2 = (2 ^ (d + 1) - 1) + 1 := by
            have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
            omega
          rw [← pow_mul, e3, pow_succ]
          ring
        · intro i _ hi
          simp only [if_neg hi, zero_mul]
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h
    | succ e ih =>
      intro r hr
      have hpos : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
      have hq : r / 2 ^ e < 2 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hr)
      have hcart : PowerSeries.mk (fun n => a (2 ^ (e + 1) * n + r)) =
          cart (r / 2 ^ e) (PowerSeries.mk (fun n => a (2 ^ e * n + r % 2 ^ e))) := by
        ext n
        rw [coeff_cart, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        congr 1
        rw [pow_succ, mul_assoc, mul_add, add_assoc, Nat.div_add_mod]
      rw [hcart]
      exact hclosed _ hq _ (ih (r % 2 ^ e) (Nat.mod_lt _ hpos))
  refine (hfin.preimage mk_injective.injOn).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  exact hmem e r hr

end OMA.ChristolTwo

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H1_R1.H2 := by
  intro a ha
  exact OMA.ChristolTwo.christol a ha
