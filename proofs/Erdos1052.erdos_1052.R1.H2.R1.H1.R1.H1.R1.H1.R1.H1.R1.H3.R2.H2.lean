import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.Fermat

/-!
For the core 3^5 we use the abundance estimate and the reserved seed prime
of ryansolves (PR #43638), based on the path bounds of aroth01 (PR #42246).
A linear bound on the remaining abundance confines the least missing prime to
an explicit interval. We enumerate its possible odd successor factors. For each
odd part, a table records excluded powers of two. Every exclusion has a proper
divisor checked below, and the kernel verifies the resulting finite search.
-/

-- Credit: @yuka30240
-- uses note #200165
namespace ThreeFifthRoot

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem root_of_eight {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^m+1 ∧ r % 3 = 2 ∧ r % 16 = 1 := by
  obtain ⟨b,rfl⟩ := h8
  have ht : 2^(8*b) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod (2^8) b 3]
    norm_num
  have ht' : (2^(8*b)+1) % 3 = 2 := by omega
  obtain ⟨r,hr,hd,htwo⟩ := mod_three_factor _ ht'
  have hr2 : r ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2^(8*b) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
  have hpow : r ∣ (2^b)^(2^3)+1 := by
    rw [← pow_mul, Nat.mul_comm b]; exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hpow
  refine ⟨r,hr,hd,htwo,?_⟩
  norm_num at hk
  omega

end ThreeFifthRoot

namespace ThreeFifth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  root : ∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 243 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  obtain ⟨r,hr,h3,hm⟩ := C.root
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  have hn : r ∉ X := by
    intro hin
    have he : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
      List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
    simp_all
  have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
  rw [Finset.prod_singleton] at hd
  apply C.led
  have hshift : 3 ∣ r+1 := by omega
  exact (show 3 * 243 ∣ (r+1)*succProd X from
    Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

end ThreeFifth

namespace ThreeFifth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
theorem initial {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 64 ≤ padicValNat 2 n)
    (hbig : 1048576 ∣ padicValNat 2 n) :
    ∃ P, Ctx P (padicValNat 2 n) ∧ St P [61,31] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hm8 : 8 ∣ m := (by decide : 8 ∣ 1048576).trans hbig
  obtain ⟨r,hr,hd,hr3,h16⟩ := ThreeFifthRoot.root_of_eight (by omega) hm8
  have hr2 : r ≠ 2 := by omega
  obtain ⟨b,hb⟩ := hbig
  have hd' : r ∣ (2^b)^(2^20)+1 := by
    rw [← pow_mul, Nat.mul_comm b]
    change r ∣ 2^(1048576*b)+1
    rwa [← hb]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hd'
  norm_num at hk
  have rem (x y : ℕ) (hxy : x = y*2097152+1) : x % 2097152 = 1 := by omega
  have hr21 := rem r k hk
  have hrP : r ∈ P := S2 r hr hr2 (hn3 (by omega)) hd
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) :=
      (show 3 ^ 6 ∣ _ from hd).mul_left _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      root := ⟨r,hrP,hr3,hr21⟩
      hm := hm }
  refine ⟨P,C,fun x hx => ?_,by decide,fun y hy => ?_,fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end ThreeFifth



namespace ThreeFifth

/-- A linear lower bound for the reciprocal of the tail product. -/
private theorem linearTail (a k : ℕ) (hk : 2*k ≤ a) :
    (a+4)^k * (a-2*k) ≤ (a+2)^k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hs : (a+4)*(a-2*(k+1)) ≤ (a+2)*(a-2*k) := by
      obtain ⟨b,hb⟩ : ∃ b, a = b + 2*(k+1) := ⟨a-2*(k+1),by omega⟩
      rw [hb]
      have h1 : b + 2*(k+1) - 2*(k+1) = b := by omega
      have h2 : b + 2*(k+1) - 2*k = b+2 := by omega
      rw [h1,h2]
      nlinarith
    calc
      _ = (a+4)^k*((a+4)*(a-2*(k+1))) := by rw [pow_succ]; ac_rfl
      _ ≤ (a+4)^k*((a+2)*(a-2*k)) := Nat.mul_le_mul_left _ hs
      _ = ((a+4)^k*(a-2*k))*(a+2) := by ac_rfl
      _ ≤ ((a+2)^k*a)*(a+2) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [pow_succ]; ac_rfl

def targetMass (pi : ℕ) := 486 * 2^64 * pi
def prefixMass (s : ℕ) := 244 * (2^64+1) * s

/-- If the least missing prime were at least this endpoint, the tail would be too small. -/
def upper (count remaining s pi : ℕ) : ℕ :=
  max 5 ((2 * (count + remaining) + 4) * targetMass pi / (targetMass pi - prefixMass s))

theorem upper_closes {s pi : ℕ} (O : List ℕ) (h : prefixMass s < targetMass pi) :
    lowOkA O s pi (upper O.length (ledgerLeftA s) s pi) = true := by
  let e := O.length + ledgerLeftA s
  let t := targetMass pi
  let z := prefixMass s
  let d := t-z
  let k := 2*e+4
  let N := max 5 (k*t/d)
  have hd : 0 < d := by dsimp [d,t,z]; omega
  have ht : t = d+z := by dsimp [d,t,z]; omega
  have ht' : 0 < t := by omega
  have hN : k*t < (N+1)*d := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le (le_max_right 5 _))
  have hkN : k ≤ N := by
    apply le_trans _ (le_max_right 5 _)
    apply (Nat.le_div_iff_mul_le hd).mpr
    exact Nat.mul_le_mul_left _ (by omega)
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hN5 : 5 ≤ N := le_max_left _ _
  have heN : 2*e ≤ N-3 := by dsimp [k] at hkN; omega
  have hpow := linearTail (N-3) e heN
  have hp4 : N-3+4=N+1 := by omega
  have hp2 : N-3+2=N-1 := by omega
  have hps : N-3-2*e=N+1-k := by dsimp [k]; omega
  rw [hp4,hp2,hps] at hpow
  have hlt : z*(N+1) < t*(N+1-k) := by
    have hsplit : N+1 = (N+1-k)+k := by omega
    have hd' : k*t + z*(N+1) < t*(N+1) := by
      calc
        _ < (N+1)*d + z*(N+1) := Nat.add_lt_add_right hN _
        _ = _ := by rw [ht]; ring
    have hex : t*(N+1) = t*(N+1-k)+k*t := by
      calc
        _ = t*((N+1-k)+k) := congrArg (t*·) hsplit
        _ = _ := by ring
    omega
  change lowOkA O s pi N = true
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨hN5, ?_⟩
  change (2^64+1)*244*s*(N+1)^(e+1) < 2*2^64*243*pi*(N-1)^e*(N-3)
  calc
    _ = (N+1)^e * (z*(N+1)) := by dsimp [z,prefixMass]; rw [pow_succ]; ac_rfl
    _ < (N+1)^e * (t*(N+1-k)) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    _ = t*((N+1)^e*(N+1-k)) := by ac_rfl
    _ ≤ t*((N-1)^e*(N-3)) := Nat.mul_le_mul_left t hpow
    _ = _ := by dsimp [t,targetMass]; ring

end ThreeFifth

namespace ThreeFifth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- Every odd factor of the successor of the least missing prime is either three
or an unused prime of the prefix. Each unused prime occurs at most once. -/
theorem factorShape {m p U : ℕ} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m)
    (h : St P X Y p) (hp : p ∈ P) (hpX : p ∉ X) (hpU : p < U) :
    ∃ i j d : ℕ, 1 ≤ i ∧ j < 6 ∧ d ∈ subProdsLe (U / (2 * 3^j)) (opens X) ∧
      0 < 3^j*d ∧ p+1 = 2^i*(3^j*d) ∧ (3^j*succProd X) % 729 ≠ 0 := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by have := hpp.two_le; omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hmem : d ∈ subProdsLe (U / (2 * 3^j)) (opens X) :=
    mem_subProdsLe _ _ (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1)
      d hdD (by
        have h2 : 2*(3^j*d) ≤ 2^i*(3^j*d) :=
          Nat.mul_le_mul_right _ (show 2^1 ≤ 2^i from Nat.pow_le_pow_right (by decide) hi1)
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        calc d*(2*3^j) = 2*(3^j*d) := by ring
             _ ≤ _ := h2
             _ ≤ U := by omega)
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  exact ⟨i, j, d, hi1, hjL, hmem, hw0, hpw,
    fun hzero => hled (Nat.dvd_of_mod_eq_zero hzero)⟩

/-- If this prefix and the new prime spend the fifth factor of three, then the
distinguished divisor of the Fermat-type seed is among the included primes. -/
theorem spent {m p j d i : ℕ} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m)
    (hs : St P X Y p) (hp : p ∈ P) (hpx : p ∉ X)
    (hshape : p+1 = 2^i*(3^j*d)) (hi : 1 ≤ i)
    (full : (3^j*succProd X) % 243 = 0)
    (old : (X.any fun x => x % 3 == 2 && x % 2097152 == 1) = false) :
    i = 1 ∧ p % 3 = 2 ∧ p % 2097152 = 1 := by
  have h1 : 243 ∣ 3^j * succProd X := Nat.dvd_of_mod_eq_zero full
  have hd : 3^j ∣ p+1 := ⟨2^i*d, by rw [hshape]; ring⟩
  have h2 := h1.trans (Nat.mul_dvd_mul_right hd (succProd X))
  have hnext := incl hs hp hpx
  by_cases hr : p % 3 = 2 ∧ p % 2097152 = 1
  · refine ⟨?_,hr⟩
    by_contra hh
    have h4 : 4 ∣ p+1 := by
      rw [hshape]
      exact ((pow_dvd_pow 2 (show 2 ≤ i by omega)) : 4 ∣ 2^i).mul_right _
    omega
  · exfalso
    apply reserve_kill C hnext
    simp only [reserveOk, succProd, List.map_cons, List.prod_cons] at *
    have hm : (p % 3 == 2 && p % 2097152 == 1) = false := by
      apply Bool.eq_false_iff.mpr
      simpa using hr
    simp [Nat.mod_eq_zero_of_dvd h2, List.any_cons, hm, old]

end ThreeFifth

namespace ThreeFifth

private def sieveSaltGroup0 (k : Nat) : Nat :=
  (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 0x12702032408060d040024051d1f0700000200000f00032900060806061a1c130c07020f0b041701040e0301030008000000230001080f0c00070d0400040a00 else 0xe00060005060a02030005091b000204020903000d002d0007141a060804030002000c0e0305000510070003060e14020b010603100e040002170b0000010005) else (if Nat.blt k 3 then 0x2b000003000500001102051b0008010906441017160100011500040f02020b000200140e040106211f22000000000409330d0f0201020707070600060b06000b else 0x1209062101050319000f0901190d0a000307030d070000050400250018000431120e032206013d0f04020302000306490a040f0003050e00010c1d0a01330716)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 0x8102318000d09031f2f08020806360200090f0013001406001d0031040d1b040a0412060002170a0201073d010e0301011a0001030a00060c05000506001b09 else 0x203011803010900940311032205000809181f002a0b03075000010805010c031205000801032304131b13000001071d000a0406181d25143b02041e03090215) else (if Nat.blt k 7 then 0xb12030002000e550f05110300080a0b03240303420a040d020e060b001802100e0702050404051906010806080a020318061804041002080c060b0300060300 else 0xd0012094042300b2d0202131000000001194f163c02211d01110f06250b021c00070c090406000001110234070d08180411010300050d000b120701050a0005)))

private def sieveSaltGroup1 (k : Nat) : Nat :=
  (if Nat.blt k 11 then (if Nat.blt k 9 then 0xf130003030e05020615010516060100181d14030003350c0f0a0a363b060a09060912200605140b022d19060800030e0600230035000e0403042d0100000000 else (if Nat.blt k 10 then 0x20603321e02021000450003184b0514181406160c010a03131b0a1c460a1c0a20240200000a07030800030610180f0c0b080304090304340415090008220200 else 0x10501391147030a06170c080042000d030155033600080a011817165001003314080a1e17003406000f0000232d03021c1f0105070c10391a003b1107140600)) else (if Nat.blt k 12 then 0x5140c0404040d080400073601170a0338023c0f62112c000202090207041d0e0b3c1444110008000303220a000e091a04120205024a270f0d09231404020400 else (if Nat.blt k 13 then 0xd0a010b2709160000580d3e00083f182a041a000005430937315400030203080649020a00020d140103000005010a0b02390c082e0833031c16190803070911 else 0x80e31027b2040010d303b320908112800220200070e1c060c003e8b001906000205022506301000430608020a)))

private def sieveSalt (i : Nat) : Nat :=
  let k := i / 64
  (((if Nat.blt k 8 then sieveSaltGroup0 k else sieveSaltGroup1 k)) >>> (8 * (i % 64))) % 256

private def rowKeyGroup0 (k : Nat) : Nat :=
  (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 0x72000004c6d11c000000000108000019fec7f00000000006e0000000000ac000001902368000001345ff0000000322ea00000000d2d400000134f65800006378ea1000001776e660000046e90f40000000000000000000000d00000000005e00031b3fffdc0000000001280000000002900000000000000000000000000000000011800001a506e100000000004e00000000000000003152412800007b9fc2300000012ff1a00000fdf7b0c0000113474080000000000000000000003a0000000000000000000000000000000347500000000002e0000364f49d40000000000880000000000900000000000000000000004c000049d310f80017fedff3f00000654f0260000000000140000016ef4880000202a7f700000000001e0000247ed8940000000348080000000000b00000000000200000000d20400004a6e82a80000000000000000000000e000000645fd400000757bcc800018cd5fc700000000000600000000000000009a7a2c0800000000000 else 0x693d86fe000000000000000486cffff8000015ff47b0001279084820000000001dc0000005fa1e800000000000000331766a92006335869b4c000134f15078000000000000000000000e20000000000000000000003780000000006d00000268281e00000000019c004a6f508758000009f609d00004051d702003dcd1fffa4000000804e0800008d9fdff0000000346ee00000000000000000899bb2800000000000000080fa9faa00226690fa4400407f73e818000247ff927000000000076000000000000000026e42d38000000000000000000046ba00000000013c0000000002980000000000000000000000000198c1ffffc0000000002a80000023689f00000000009a0000400edffc00000000000000000000045000000000000000001627cdc0000000002480000024fde900000000000000000693ef5c00000000023800006ebfd170000723a312a0000171ddff400004d0503b800080f9ffbf0000000000860000000000000000000002080000000003f) else (if Nat.blt k 3 then 0x4a92a2a00000004a93c000027aeda480000000350b00000000017600000807e65c000000000000004f8db8f81000055fd3a6e00000000025c0000ee27bff800000a002b5000007b41942000000000000000000129c680000000000000003710ed7e00000000000000004f929a18000000000a100005553d55600000b8e60a400000000000000007711fff00001015353e00000000000000000000051800002ffc801000048fbb80e0000005cfb7c00005dffcf880000000000000044cc598be000407d4ff54000002548a780000000008d0006bd11a03e00000800c84c00005d43f80800000007b1f0000025be3ae000000000000008d69c7e7e8000000280210000928a937e000415fffffc0000000000000000000008900002545effe00000000020c0000000003f80001bafa5f70000000000000002776d92fc0016ef7bb3180000000d26d0000000000000000000000000000be7711c800000000000000256958606000000ee1e6c00000000040800000026523 else 0x24b96d0fe001a8495332400020076f7e80000129c67f0000000001c60000000000000000112a65b8000000046cf0000000001ee000000000000000254843ed80000000125b000002245f3a0000025483dc00000000000000000000000000000bbffa202ddff765a440000000000000000000000000000000d3e20000000002fc00066dfcaf480000000000000003b89e7fa000002dfffa4000bfffdbff8000009a38c500000000000000002f9dc4740000000006d8000000000dd0000067c89fe0002ffdfa004000000000000000000000000000006a5fb601bbe310617c000005f2bff8000000768d90000000001a20000002471d4000019e4b6f8000000170530000067cdda600049fb6196c0000022eee88000005c14ff000000322e9e000000b8ea4c00006211fbf80000000000000000000000000002d019204055fbf4ea83800000dd956f000001345fee031b5a7ffffc0000066b340800002d039f100000ee2447600000000023c000000000000000000023bf)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 0x4ac0000000009a800081ba7f8100000000486e000000004abc000005bffd1800001b75dd30048ffffff6e00000004aad400000000000000ee23853570000000000000000033c9b7400000000000000000000119000000000000000000004a8c00000000000066b1d0b4261000005c757ba000000004a9400005fbff4080000c66b01100000000d1de00000002fd7c0004d3dffff80000000000000002ddff7660000093bdd94000001d8a4080000000359b000000173eea0001fbef617c0000000a45b80000000010100000000023600000005bffc0000439ffef8000005f1d0700000004a7e60002f9dc46fc00000016ff480000000000000000000020e003ffcdf018c0000caa76c680000000010f0024ea3dfefe0000000000000000000000000059533cf81000000008de2000000000000000000950108002296c4db5000000000000000000d3e1fc000090d335c80000b8e665d0000000001fa000006ebeb94001ed1886c0800044ce7fff else 0x129943d20a0000000005f40000000123f800000000000000000033e660004531d646400017dff3b080000000016f00000004a8a60000000000000066faa170b8000000000000000001a3fe600000114ca9c000000000000000862af5b1000006553b020000157dfe0c000008ddbcc8000000000000000000000000000004b7da40000020aefa8000000012e90000000b7f76003318fff01c000000000000003958107c700000004ef0e00000000000000000027c9680000004f8e3000019f377ea00000000000000000000000000310774a7700003526bffe00000dd67544000000000000000235bdf93000012ff1bfe0000000004dc00000112a25800000000000003ffdfbfffe00000064498c000036410618000016faec30018d9a9be0e00000dd6d344000bf47dc228000109e5bc90002aa0d85860005befd207c0000000000000007a50c0e10000025fff8e00000000050c000002e3bbf80636b4ffdff000005cf918200009a3fe314002dcffa182800269001d1b) else (if Nat.blt k 7 then 0x26d9b6000000000000000000000dd8000127ffc8700007b8a7efe000000011df4000013d87b8800000000000000003fffdee000096d746bc0005fa3f40b8000000000000000006ebbe20000000000000000000000000003699dc8100000005f2be0000055fff540000000000000000025bded0000000000000000200306d40001344ffdb8000006efa7f000037b2dbea0000000000000000005cdaa800044d1fd09000000008eea0000007b49fc000000bf7ff80000000000000000000000000005bbe8714000000000cb80000004b6af000000131e760000000000000000007b9db8000000000000000004946fe00005b9ffffc00000000000000008ef9fff0000000994960000377ffffc00000dd7cc8800000451b4900000000000000000000000000aabb0c34880000cc60fdf0000be79cc0200000028c67c0000000000000000ec512f9000b6087733e0000000005d40028629373a800000000000000000000000000000004b7c000000000bf800000012aff else 0x9a44bc6000080db7904000555db1fb80000000000000000000496a0000000000000000090dbc080049ffdaeb3000000d0c826000000000000000bb713f48800000003677000018d9bffe00000004aa640000067cbe680005f2fee27000000000000001299272a040000213cc06800004446491000000375c820000000164b40001a84ebff800395907b11000769b2d6020000034a0ca4000abf7dfc18000000000000000000003c20000377c660c0000000000000000000134900000065f04200000004ad740000c6cf9c9800004abfcbd0000bff9fffe000000000000000009f191d800000008dd7000006efc5e600000001653c0000171d78b80000093fb3b0ffffcfffffe000000099824000000000000000000000000000009a446e006a1268b0a400000b135c98000000001c50000057ffd2a0000000c552400000012a2f8000000000000007622e2cb60000000006d40000017ef408000000000000000055f950200000016b664002dffe8304800000009f21)))

private def rowKeyGroup1 (k : Nat) : Nat :=
  (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 0x377fe3620000000008ec00001ea9b0f800101f7efff0000000d66a2000000012094000125cb68f800000000000000000000000000127aee25c000004b682480000000f715000006ebc52e000000000814000085fa6d880000000134500000000043a000000027d9c00006effea0800003150ecb00000000000000001b887ffc00001df07368000003a47a9000000177ee600000092d67c0123ffc93db802d82baccab000044a66572000000004dcc00000349b0c80124ff0c21f00000019e502000000004c6c00018859ffe80000202063f000005ddffee00000024db3400000012a9d8000000000000002538fffe60000004a68540017cf4002e8000032046a30000000783fe00000013ff6c0000003ffde8000000337ff000114cfa9be0000075b11cc000000000000000000f2f0b0000009f64fa00000000d9b4000d93d274f80000000134f00003da21c4200000076281400007ff8015800001e0089f00000000000000000bbffdcc02afdea764080000024e869 else 0x4be000001b814e4000025ffec6800015411217000000000000000486cffff40000000d3168000000d9dbf0000000000000000000000000000000013a80002dffe8310000000004d200001d2441fc001ed27a388800000012a2d0000589f2b620000b7dfe90400019f24ae58000000fffbb000000004ada00269138c4c400000002436800000caa76d016efffffd220008077ffffc0000011b3fa8000000000000000407fdebe0000fa45717c000050c52db800000171d5f00000000000000000000088c000377e2f2e80125a3d09810000dbc5ab4a000000000000000000000000006efffffbf000000377d660017eee0bffc00005951cdf805f3fcee281000004a9087e00006efdf7fc00000000000000000000000001ed2701b7600001fff6ffc0000078698780066ffac80100000025c382000001d6c50c000000001198005bbfd209100000000045e000006efa7fc0157dfe0140800011772dff000000004a72000008c6d364000008d9fff80000000020b) else (if Nat.blt k 11 then 0x2651c2000006e20dac0021c21ffde80044d1ffbaf000000004b7a000152c993bc000001917ff8000023b101d00000bff9cfe000017ef3a840000080f9de800000000000000001a0301200001259ed2c00002689ffb80127fffffdb000024afea5e00000431860c000046e68a5800000000000001257b0135600000337fe6400000000131c96b7ffbfffd0000000000000000068e9ffc0000000000000000001b8090000000000000000254953540005ffcf6ff800000000000000000000000000007ffdfbc000000000000000000000000007b462582200004a8f4d7c00000000000000bf768605f00000000000000000000000000000000000000002aa801f00007624c14200000375f5fc0000899ff4880000000254700000f0010f200000000dc4400017cfffff8000037afff30000076280f6000034f372940000000000000000000000000000ddff90e02f9fefffffc0000001647c8003b8911c030000000000000000000000000006a5fb4ff80000000255b else 0x636b4ffe000000000b8400000b40e7c80000055ffd50000000005ee000ddffffefc000000000000000000970e100027d923fe600000000000000d28238f4880000000000000004f929a160000000000000000000016e80000001da730000003b127e16ef742c81fc000082bfefa8000000002db00016c165ef200000000000000000000000000002a82243000000dc41ba000004dcbcb400000b0d9c3800000fff003000000164722000e56417aec00000000000000000aa0f170000927ed4be0003da312cd40000024d1eb80000000375b000004ef151200011bab3e7400002e39d2d80010e7ef7ff00000000000000017e7511ac0007efa0bc0824b5bae9481000076264fa600005ffcf9fc0000002548a80001d5ef6df00000002fdfe000001027ffc0005fffce4e800000000000000000000000000024b35a5c00157efdf538005ffcf9ffd0000008a618e00000006ddd40000496bfff80000000000000011b4cfee200165473bffc00000fdff80800203fffbff)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 0xfffbffaa1fff3c8017ec00025b5d197800021baf8890000000000000002266e9864000087087ff800009281a6100000000066e00000000000000000008da280000000000000000000000000127f6ad7fc0000157ffbf80000086016100017fff39fe0000000000000000000000000000007629d000000268fee0000000000000000203ef1e8000269ff8c10000000005de000000000c8c0000ddfffff80000012f02900000c6ccffe0001177729cc00003ffc02e8000002ffe6f0000007b19460000353009cc00000800c5a8005dffd0fe700067c92a73a000000229954000000000000000cfa884910000005c7776000cff96c7fc0000000000000000000377f0000000000000000010153fc0000003480880000001b875000000940fd200337ee5728400001d5ef7b81d88f34ee1100004ad041ba00000028c574000025b2379800125ad6d29000000000000000000000be40000000f551800000693d870000000000000002ddd242640017eff39c480000001954f else 0x6ee000007ff5f04000000001be8000000000000000023a29d2000000000dcc00000093c8480000001da3700000006cede0000dc39140400010bf4da0800050c526bb000000027d0a000019bffb2c000000eb50f80000000033100000415df4e0013bbc4eb6400ffff7bfff800043843a41000000cff93200033ffe52dc000066dcaf48000006408af0000066fbb96000000000000000000024b48000888cbff9000000011dfe000015540004000011b44c0800000005adf000001ab9a5a000101f2e80c000000b8e84800000000000000000000000000c42a9ff54000000024a480000ee288c300000009de1a0000000000000001a18a1aa80000037b0470000000006a6000101bfcfac000044cec628000000000000000003a47f20000020ae77c0000005ffce80000002acb300000067cd3202d833c4f97c0000095a58b8001ffe7c00300000000000000000006c8240000000131a8000010e7351000004bffffe00000005c1bc0000cdb944d80000004a93f) else (if Nat.blt k 15 then 0x2f9e7320000269ebc84000d42528dd800000007d830001274b34420000006e216c001ec7bffea8000014314b700198bb3548e00fdf8001ffc000000001da80000005b08700000000000000000002ca6c0000000000000000000000000000017cffe00000004fab400000000000000645cc3e750000000000000001ffe00afc0000024b96d8000000451e70000c853e12e0000621266ec000496bf6d2800114c31bdf00000000000000000b13a2140000016535f80000134f655000009f5d37a00001777ffb40000000134f8000002ca8e700bf7705800600000066fb2c0000375e41480000140053f0002298637fa000125acf7fc00000b7da4080000002223300002aaed766000002fd07fc00000000000000010e1f78f0000000d4c3200049d230a44331835eb7418000000000000000001554fe000000000000000006941c180005c75cd610000000006ce00000000000000024b59e7b8000b7ffa0c30000031528be000000000e040002d9c0fc0800005dfd073 else 0x19fec7effe000090d9fffc00055f92fe18000018a922500000000000000000064e49c00000000000000000000000001122808bfe005bbdfffffc0002688c20d8000cd66807f0000000000000000004b7bdc0001626ca8b80000009a7fd000009ec02fa000000000000000000024f880093f6846c10000000000000001bad7ecec000000000000000000109e7000013ebc7c200000001f894000000000000000044464dd000001b87722000010573bdc000000001ee80000002bfdf0000011d7fbe0000000310b40022efedfae80002d8341ff0b610c887d320000d8fe290c024367fbfff8000000000000000bff5effe0000000055540000203ea6a8000031528bd000000000000000377e2f2e400cc576974180000004973f00000134313200044d1f765c000090d9ffe80000000000000000b99d7ee000009dde274000005f3fdf8001a3fe5fd100000127e38e00000004b48400000cc60ff80000001dc5f000033fd8fe6000000c5503c0000000000000007a4da5f9)))

private def rowKeyGroup2 (k : Nat) : Nat :=
  (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 0x8ecca60000005ffff4000158162d580000000a189000000023786000077c1cd9c0000000021c8000000ddbff000000000000000000000000000000000000000027aeda50000000000000087087ff7fc000d113b43980000000b23d000000000000000000d1140c00000000000000032d7fbf7000005bbe6320000004772bc000003abdef80092cf99f230000b7dfdd860000000000000000c853e1280000001738d0000004fe4d601ffef7ffffc000017cffff80000000268f0000bf768606000000000000000127ed08e8000002da3ff0000aaa00ffe000177ee5f44000349b3fcc8000000b5d170000000008120000000000000000000000000000aab567300000fdf80020000000055fc0004003383c802d842887cf00000123ff6e00000000000000bbf6d20468000000681cb000001653b9e00035094a6540000017dee18000000004070001a4f54ab2000123ffdb7c000005befff80000000000000000002bfea0000000ce40400000150d9880000019b7ff else 0x113400000000000000002aaed7b00000000000000000fc33844000000000000000016d1ff700000033ffe60000000011b400000037a5880000009714700000000000000000000118c000003214f880000000000000000f73b6fe00000000000000002aa800f8000000ddf5f000005bfcfd60000000000000000000369b800000427981000000080faa00589c43c3ec00001ed110f8000001d89a500000001a936000000589f5c00024b59e3f800006eb0bb500000000083606d11ae63a840000000022e80000990b7f700000003dcee00000121b3f400003b864778000000000000000033c96fe0000026d9c6400008bbfee8800000000445000006d147ee00000010c03c00005951b4d800698a26f6900000000089e00008dde07fc000cdf33055800080f6982b0002ddd7fd46000001a9863c000005ffcf6800025b54655000049d47bfe0000172422040000fdff7d08000000222e3000049fff6760000000010fc000346edf928000005951cf) else (if Nat.blt k 19 then 0x349a3a8000000000000001a287683e00000b77fa440000000255980001bbf1f41000000000000000000009e1400000002534800000000000000000000000000002aa9ffc0000089998c8000000000000000000000000000000000000000000000000000bf41fff000000011de200000004b8a40000a002dfb80000b8eee91000000dd78a6000f49b4bf1c00000bf7fff80000000000000027d8a87ca00000001705400000b139b08000a964c97700000be3fa0e00001627187c0000000000000000001736b00000dbda4520049fff675fc00000000000000a18a4dcdf00002548bffe00004635c184002537d2baa80026e5ffe5f002267ee312600000009a0e40003b8bffed80000001ff79000000000000000000000000000002548438000000b29af00009a0a076e00000d113b4400000000000000000000000002e39d0e23e00000112510c00000000000000001372ff300000377ffb6000002266ecc0000025b7c880000255fe5f else 0x1117b41c0000000027c800000017491000134f31ffe0000000000000000010e7ef80000003d8f7000203fef5ee0000000000000000000000000000c550e5500000000000000009f59344c0000000000000000000000000000000000000000813ffdc000860160ff8000000129c7000005bbe90e0002afdfaa04000000000000003f7d05fff00000004a8f6000000009f3400000000000000000b13e390000be7f9dc6000000000000005bbd1c43f80000000000000000ed3cffe0000095213d400002fcfc228000015411d90000000c54260000000012f40000000026c800001372fff000000000000000067ffca5c0000048e59480000092d1b7000125a6645e000000868e640000000000000000000000000000693f88a0000000a309c000094e3fff800005d43f8100000cf935960000000000000033e4953ff8000000268ff000000000000000000000000000000036de80095a5617f30013eb662b86000000000000001baff455880000011bbc1)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 0x8d9fd30003e11afb760000005c7774000008eeb8880000337e50b0000000000000000f733d4040000024e86280049fff675f00000be7fa0600000001b34c0101fffdfff80000349eac9000011dd485e000000000000000000000000000004a29d90000000000000000001e5ee40001e936cb78000fff380050000000000000000024fdabc00010e7fcd4800000000000000000000000000002fd1ffc000012751ef80000247ffb7000134ffe63a0000004dcbcc00006429f098000000b2a3f000024fdb32e000021560df4000000000000000000000000005ffbffefe00000007fffc0002ffe73f78000b73fa183000000000000000000000000000256958608000000000000000349ea9b200000007ffdc00000002574800000000000000000095026000762812cec000009de27e8000000000000000000350ae0016eff420c40477cfff7bf8000000a000300000203efde000001015354000134f7fff800000ddff91 else 0x415db5020005ff8fa204000000aabb68000080df7ff00000000dc3e00000006ebe4000000002ba800091ffb46f0000001e570e0000bf41fffc000007ff8058000024b96c9000000000000000afffa4e5400000970e0f80001e0089ef00000000000000004d3ff184000013e35d08000002aad6b00002e6c0c7e0000022242dc0000000000000189b6b84db000000000000000000000000000000757bf8000000000000000000000000252da429f2c0000004c7dc805bfcfd7fdf000002fbfe820000002ca77402ddee8590380127ffc87db00000000000000000003574c0001372ffec85b065510a3f0000049fdab600000001733c00203eb1ea18000000000000000101ffda60000000801dc00000000000000002ca8efd0000000000000000000000000000000000000000bf79bc300000000dbfa0000000000000000000000000002efff9f10000067c92ba0000022671dc00000951bfe8000009f62950000006e1d0a00000000000000000000000000000064dcb) else (if Nat.blt k 23 then 0x407ff7e000000005cfc00000000000000113374ac300000000000000000200322c000c8bfda568000101f27a70000005fffee0000009b66d400000006bd3800000000000000000068666000000066124000000000000018dd769367000002ca77fe00000010bfdc00000000000000002547ba700000000000000000001736c000350ae57a800000000000000044d1ffd200000cdffffc0001274c43f80000f5460f1000002ca8f220000037106dc0008a618fff800000253f150000016ff3f60000123f6cdc000899d6c51800008ef54c3000000000000000000035d94000012a41ed80000c6baaed00001d23da3200003152767c00008a63acb81fff3c8017f00000633362600004d3ff4bc049ffffff6b800000ec499100000d143b42002ffffffffc0000000000000007effefa10007628764a600000018a99c00000000000000004d3bf39000000000000000001a4043c0000000000000000d0152970000050c52da000000000000001177fdbf880000134feff else 0xdd7e00000757bcc400000000000000000006efb001917ffff6e000008ecb36400000000000000000012f1d0001539ed1a6000000000000000017cee23800000000000000000000be600000001bb8c000022671ff80000171dc91000124ff0c2200000004772c048ffffff6c80009b97ff970176e27e90fe0000012a3dd400001dea59280000dd7445700000031543a0000000000000044a83c40080000005a03d00000eff903200322fe605fc0000000000000002036f22b000002c8f78a00477cfff7fc0011347cc628000000000000000000097be0000337e5f2c00027c95ebf800000001751000000000b7e00080ffbd7bc00055ffd4ea8000fff0157f00000400620600000affa74c0000008888c800005502f790000007713fe00000006eccc00000fff0058000014314df00000118cd8a0000000faa6c0000427980f800000000000000004fb0cfe000000000000000001274b8800000000000000062a9167600045dfdbf8400000000000000000143167)))

private def rowKeyGroup3 (k : Nat) : Nat :=
  (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 0x157efe0000bf47a05c000001e9363802e484402410008a67fffee000000028b4c000100ef7f88000000000000000000000000000003bfe44000000000000000001b44e90000002ffe6e00004004207c00002266e148000000000000000002bffea0000000d310c000057fd37a8000ee23ffdf00000006e1ee0004775215fc3ffdcee11148000000005e300000000000000000100191c0009ec2da0080005bfb70030000ee288be60000001987fc00017fff391802afea2a02b000000000000000000591f1c00760447a9480000994affb0000000000000000000017ec0000000000000000000807700101b69160600000021a50400000343fd1800004a67b65007ff9ef80c60000000cf3040017cff3b8b80000000000000000407fff60000a1c3aa840000009901a8000000000000000019f37ce0000028e6964000020afefa800000037107000000000000000000518abc00048fc93db800000206e9f00000000000000000a002dfc00000001463800000abfa75 else 0xf074ba0000005f7d040000000000000000023b6090016c2109ef20000000000000000176e11080002f9e7f8700009de091ee000d283a7f6c03b87356a3a800000d268e90000019ff2e6000034c35dc400009a7ff318000aabb32f5000439fbfffe0000134feffc00091ffb46e8000198c00df00089a344402000007a534bc00006426cb480002ffde8010005ffff3ff60000000000000000000000000000000000000000f0044fa000000000000000000000000000000ba4090000682c540a00123eec4e0c0000000032d8003da30efdb000203fafe02000633391f8400001133fff822ee5e7ffff000022232d2200000006efbc0000021cfff800000dc43ff00000019ff2e000000269e64000094cf8f0800000000000003b144be332000000005ddc000000000000000000017cb00000155760200050c526e5400000439cd480000000000000247e49ed8e000044a5647c00009347aff800007b4625b0001177729ca00000000000000000113348800000000000) else (if Nat.blt k 27 then 0x1a98060000009f64fc000044465ff800037b021c700024feca1ee00000004fb04000127f650f800000cf9bff000000928fb200000000000000000663003800049d47bfd0004635c17ea000000000000000000000000000002c89bb0000493e2afe00004d3d790400d42bd82c48000000017e90000092d678e000003f7fe040091ffb46cb800000033c9703212a2068be0002ddd859040000000b24780005cf900e10000054ebba6000000091ffc007fffb00008000c549047b000330d934060000000000000000000000000005553d52b0000ddf8d79e000000c540640016eff420c8000082bbc95000000046cea000097ffb15400000000346800017cf40030000127aee260063681bcaac0000000034780000050c6ad0005bbbb2d220000873b460400000000000000002f9fe830000247efffe000000000000000000003398000014314a5000000000000000000005ffc0000003109b800098e28e0100000dbc25e60000033937fc0000000031b80000000067f else 0x6211e6f2000000000000000000000000000000000000000000a31aa000000000000000000bf43f800027c827ff0004051ff502000000000000001bbe310618000bbffa1fd00000000000000001bbffc842ffde7e100080000000000000000405201e00000000000000000000000000000000000000000000000000001da712c0008dcd14a480000001ee69000ed397ff2e0007effc07fc00001a4d9ef80003150eca7000000b8eefa000000000000000000000000000051897c1000008bbfffe00094e3b4d6c000000000000000000006cb000000000000000000101efc00016ef4659800016e74029000000000000000000001b340152bb39eeb800093ffb5db0007ff9e8012000000000000000002325f380000fff005d000000000000000000000000000c6cd4df08000000000000000001d5e6e0000003d8f7c000007b474f8001baea5e650000bfff9cfe000000031b3400006e213f7800000010c630000000d9406000000000000000249fb4b78000b7ffa3ff)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 0x16ffffffd20000040030d40000000000000000000000000000000000000000000000000000000000000000000000000003d8f7be000000000000000000000000000005c73330000188359ca00000024fe44000046eacfa800093a8d21f0000127ff6760000000000000000cd6345880000000000000000024b46e0000076044c4000001117a680000000000000000021b6a20000024ea3dc000000000000000000000000000247fed2e00046369b1fc000337ccc1580000000000000000000000000000000ee2400000000000000000000000001bbe3286060000127f6a44001bd90200c800000027c830000024afea60000c8bfda5c000000d3145800213cc067f0018dd7693ce00000000000000005bbff488000000080ff00407f5ebe42000000024b5c0000114c759800005f7ff41000000cdb99200000000000000000000000000000001885000000000000000000000000000000d283a8000000000000000014314a600000008089c000000000000000002ca8fb else 0xabfa8fe00000006e21400000000000000001a83dbf0000000c55220000b8ed8b4400002ffff9c8000003452110000000310be000407d4d47c000bffffffe8000000018d900000895126a00001a4043fc00000000000000000049b6700000000000000001bae5e0400000000000000019bff2b900000000000000000370f7fc0000001dc4f8000001e00090001dc39ac3e0006901071040000157f53f800000004d2700000092d3fe000477df71040002ffc7410800002fdfe8100000000000000000000000000016a8a0e780000000000000000067fca6000049eb824c00123f24f6c80000000000000000094cfa60000000803d40000b5746308000000000000000007ff80600000000000000000013eba80017050087f000008586c9e000000cf9b540000ba87f0080001a0b15030000621266ea0002ddd25f140000012e1c08000000000000018cc3a2b1200350923c4ec0000001954e80001ab99243008c6d363a460000050006740000dc43dff800000000000) else (if Nat.blt k 31 then 0x4f6016d20000013ebf2c337fe6300008002dce8d34700000055071e000000000000000337e54008002aa801fff00000000000000000000000000007717bff800000000000002267eec3660000008c9aac000000003d5800000000000000000589c620000000c6d6c0000002fffe80005f3cfd0f00000bef9c060000000000000003958107c8000000007a50000001baee2000001b8876c0000177644480000000936d0003ffdfbffe0000000000000000093fb2880157fffffff00000001b3560000010e10fc000000000000000eaf7ff99000000000000000000000000000d90477fb8000001fff5500001133487e0000000cf91400000000000000000000000003b89f85336000000affa540022232ff4880000002652b000000c540620000091fb3940049d22cbeb800000000000000003ffefaa0000000000000000016273c800000591f1f0000000000000000001a19940000000000000009f62a1f300000b2a35fa0000d05ad45c0024b48c8dd80000000b611 else 0x3ffcffe004dcbffcb7c00203e7b4c380002bffffff00000c8ba7fe0000002f9e0400000000000002aa801ffff000000000000000000000000000000000000000000000000092d6fffffe000002533b8c0000496b3cf800021c2e96f00000006e0ae00000049d47c000000000000155400fff7f0001c8e8c4a20002298637fc00001b87bfd8000000007e500000000000000005506f87c0247fffffb6800004533ea7000000098fba0000000000000022541e200800a0009cca5000000269ff20000000065740000c5470e980000009f1ed000033e46b020009a798fe64000001aec8f80000000000000000ddf8d7a0000000000000000000000000003a47b599000018a8f7520001259a52e400000000000000000000000000000000000000000024ea40016e7fd0c180000000000000125a4c0352000019f24ae40000d5ce20e800000003c1f00000067cdfe0000003c011400036f6910880000000000000000ddffdfa000003ffff7c0000aabb63f800000013151)))

private def rowKeyGroup4 (k : Nat) : Nat :=
  (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 0x257937e000000256964000004d1fff80017eff405f0000000000000000000066c400005fbd01f8000000000000000003f840e0000000020d40002df7e903800000000000000093ffb36600000000000000000b9fa5d8000000bff5f000019f24ae600000131e75c0000000271880000000000000000024fc7200000000000000000000000000000005fa100000000000000000c54909400017fff3f9addfffffa41f0000002266be00000abfa95400000000000000000994aff00002e386c8e000000000000000000000000000abf7ffff00000000000000000000000000000000000000031b665a700000000101e000000050c540001d893eff800000000000000000000000000000000000000048fc93f80000002e70f00003fffdfee00000031528c000000000000001ffefa00300000015fef6000005dfcecc0000006bb2680000269fecb0000134ffffa00000006ebec007b4434882800000b8ed9100022232ff0200000080a40400007a536808001554007ff else 0x5f3b88d0600000096f8ec000026858078000000000000003361db1420000000251540000000000000000001e0f70000000010e2000000017fec00000486cff800000000000005bbfd206320000000000000003108f37880000006986f0000bfff9fca00048fb9cb0c00008a63ab6800000375f9d00000ddf902200000000217c000017effef800012a418bf000009ec3d6e00002f9ffbfc0016c169eb08000000000000000171c4bc6000024d1eb7c00000000000000000050017000000b73a460000000000000000093fb3a800757bffcc70005f3fffffa06ec160eb99c00000d015298000000d1497000044465ff60000001ffffc0000310777b8000000000000000d42192a6000000224b5400000a4583980092d66da5300000000000007b4625821fc0006429f09380000013eba7000001d5ef6e0000000000000ffff7fbfff801ffe70009f000000009b7e000000310aa40000b7da1308000015ff4df00000000000000000003669400024b96d1e80002299eeb3) else (if Nat.blt k 35 then 0x12745d42000000247edc000006630ff8000000000000000018db39200000000000000035727ef68000a18a4d87000003cac82600000000000000000000000000002dddf3300000bfff9ca000050e660e4000873ba42f80000cf935950000000000000000000000000000000b2a3800000000000000cc60fdefe0000000cadd400000000000000000005ffd000000407f7e00000000227c337fe63ffcc800093a46149000001d8a64200019bffcae40007effbe44800002fdfffd0001e0089f3e00000000000000222329fff8000002223270000000000000000019f366400000322e6e800090d9b79300129c76674e0005fa3ffff4000000000000000268580770000000000000000000438440000000000000000091bd630000000000000001ab9a59fc000002aacb38000000d058b0000000d764e000049fd9d7c00000074910800017fff3ff0000000000000000051cd2dc00000268fef80000000000000003b13c20600000000f30400000000000000031b7ffff else 0x9f1e1f22000000b829f5ffff9ffbfff80000770e6b100000bf43ffe0000afffa7d40056058b8998000000fdf810003b88f88ee0000cfff97cc000055ffd3a800022e7fbf700007715acfe00000004c85c0000762812d80003d26dadd00022659d6d20000000000000000645cc3e800000000000000000000000000000006904003ffbf080e800066fdcc8100001133f76600080fa9a87c000092d6fff800001a50471000004ef15ee0006941947fc0000000000000092cf67601000337d50b8600000203fffc00000496b3c800002268fe90000000000000000000000000000000000000407d2fc0d7000002546fae00000000000000001bbf1af8000003570c900000000000000000000000000001a628a4800000863101000000dd6ae60000000000000000000000000000006409300000000000000000095209c0000012fff6800005bbb221000000000000000000000000000005bed2080000000000000000000000000000195bd1c0018a8e127080000fdf7f83)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 0x4adbc8b80000269ecaf00006cd55e2e0000005c90e400002548bff8000000000000000000000000000560454dc00024fdb31b80000000000000023bdd4a0600dbae50ad840000007fffe800000031caf000004ef12f60000370f6ffc000009f1ecf8000019ff2d90000001d89760000037109fc000080fa9a8800006ebab39000003318f02000000096f7c00277897afe800009a446970000003eb69600000000000000000254831800000000000000000012a4e00004532a7fc000011333188000000000000000c6e8622e0011dd3ed294000000000000000201ed7f900000224c07e00000002540c000024ea34880000000000000000000000000000020206c00000000000000000000000000000012a2e0000000000000000ef86a78800000028e9d000000009e1e0000000769b40000004f03b8000000008ef00000000000000004d3fffe40000000000000000019f2ff00002fd0816e00002800330c0000004533f80000005fa1f else 0x114cffffe0fff79f0110400000000000000000001af50002ffe7fff6000001541b540000171d07a8001111922d1000000000000000019bf30640004f8f0f90800000217fb7000000000000000000000000000000b29db8000000870f700000011d1b20000025fffb400000451e6f800000003dcf00018859ffee00003ffe7f040012a2c6ae9800000269ddf000000314d9e000016e7f48c00000cd8774800000171c7100001555e2ae0000000000000000006efdf800024fe69d500003dcfe0c2000407cfaa04000016546bf800000dbc2850000114c31be00000067cd54000007ffdff800049d2e1ff00011adefbea00000025b9640000000000000000000094100009a1601fe00001b3601b4000008bb96f8000101f3bcf00000e91e9ae0000000b5bdc0000899bfef80000000000000000b7ffa12000134fefffc0001bbffaca80000000000000000067d5b2000000eb4fd400000004aa6800ee2fb5fff000006efff2200004f616d1c00123f7c94180000134565d) else (if Nat.blt k 39 then 0x375f4ecc000cc63ffc0800000000000000000001366375d0e59801c00000006de280000044a9970000000000000000004abffc00000abfa5f80000000000000000000000000000ec4f09400002a837c380009a77058100002299f53e0000001baffc0000a18a4d7800006effeb3000000000000000c42cfff7c0000033183f80001057771f00000000134a000000092d1c0004d3cc7cc800007715adf0000001ffefe000000000000000331800ff80000dc395290000ffffcffe00000010d2840000000000000000092d67f0000000000000000000000000001539dadc80033e697307000010102b3e00000022ee5c0000012b577800006977d130000000000000000000000000000101ffea80000000096d000f68887bfe0000000255a40000006ecab802ddfe8418d000025452ffe00000009b6740006ae83d1e8000000000000001dc5f6bfe00157ef4ea840125cb687ef80000000000000000000000000000067cdf40055ffd37ba800ffff7ffff else 0x13f200000000000000113468880800000033e6b0000004d3bfa000000000000000000000000000000363a900000005d242000000f11b9c000062a819f800004ca5683001133318766000003ffef9c0000f00135a80000000dbbb0000b610cffe000000080f9c00002bfff7a800173efba430000003da2220000000cff640000096ffb48000011347ff00000000000000000146137c01d5ef6dfbf800ec4c95a43000002da292e000000748f6c00000000000000000002ca90000000000000000000000000000dd72f018000000000000000003d29b60000003c0284000000000000000002efdcb0000bf43cdee000123f6600400000000000000dbc5ac217000003da4ffe0000d30d83fc000000fdf418000001d5efd000000b7fa1200001bae586400001accbe5800000001b37000000dc391600000000268c00000000000000000004f09000000dd77de00000003b4dc000fdff7c8880000047752d002ddfe8418e0000066fcae4000000000000000aaa7ef7f)))

private def rowKeyGroup5 (k : Nat) : Nat :=
  (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 0x49fff21fc066faa170bf80000000dc3b0005ffcf6ffe0000000c9c9400000004a7e80000000000000003b13c15200000049fcd40000b29dfdf8000007ff8030000000000000000002254cc000000000000000000bffff0000000000000000000000000001652b411800171ce969500000000000000002dde7fcc0201ed7ee408000000000000002ddefa44200000080f9f4000000000000000055fd3a7198c1af5ba0a0000000000000002afc9d508000005aa6bb00003ffc057e0000024a00fc0000021cef1800000b73769000350af95ea0000000000000000047752180000008a6190000390c5e0a000000036f1c0012fff633f8000000000000016ef742c8200024ea3dffc0024b59efff800cdf657fff005ffff3ff7e0000000000000000000000000000555ad5f0000019f24aa0000004771ac00000000000000000001b7900002f9ff90e0000013e3c44000008a618f80000008d9fd00000016c21a0000ec50276c00000000000000000b29dfd else 0xcdffe6200000095276c0003b113e9c8000000000000000009e159e000000000000000000000000000000000000000062a4796005dfff7fffc00000000000000000000000000004a2d1ca000000000000000111197ff8000019f2fef00017fef4006000000cc6004000bff9f00080000000000000486a9acf12000001fff7ec0000000000000000066fcc70001da72ffe6000002c50714000001251f68000007715ad0000002549ea0000448be77c000002ffff6800000001bb90000001a62a2000000006efc0377ef510208000000a3a710000000000000001baff4564000000000000000089998c7000007efa0be00002e7dff4c00002e38d68800000001b9b00007629006200000000000000000000000000000010e1f00091f927efe00000000000000004972db480004d3fe3ff0000000000000000000b5b34000000000000000010e178f00000143163e000000126f64001a5df41e08000007ffdd5000000000000000019c9bfdc0173efffffa800000010e7f) else (if Nat.blt k 43 then 0x2f95efe000012daa13c000000000000000d14d975900000000000000000000000000000000000000000125cb700000002436e009a115fd8d400000000000000054b2e9b500000000000000bf437ffffc0071cfb7a12800000be771100000034525a00000771447400000330fff8000121b7fff0006efc5e5ce00000000000000000012b5780000177ffd100000868b75200021cfff7fc0000028000b80000000000000004ef150d600007629006400001917fff80000000b8ef0001d5ef6dfa0000000661b400003416cc680000095a58f00000000000000000005599400000748fe380000000000000019e4b6f3e00000000000000004a5ec658000000ede5f0000013e4af600000001885c0000269ec15800019f24a9d000001953c26000322ff684c0003b8ad6ff80000000000001ffefdfffee000001b807040000586cddc8000000000000000000000000000636ccba40000033ea21800002fd0dff0000fff3800600000003b7940125a4646eb800000000000 else 0x127f95c00000006e0f800000000000000000000000000000d27dec0001b208eff800000d4b6070000000769be00000a000b4c00002dde8588000000000000000031548b600001bbf182c00000be5fff800003ffeff7000000012a4600000090d9fc0001015353f800017effb8300000093f8ba000001a3fda400000012f05800090d9ffe700000000000000fff79ffffc00000000000000000899bff000000035d9200000000000000009a7b22580000002f9ff00002fde75060001ed110f7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cfba54024fdaa68a580049d2308d9000000b17e9a008efbb881fc019bf28644080044cff5f6f00000022547600000352fffc000157ef54080000000000000000100108200007800992400000000000000005ffb7fd00000000a19600005f3fee2400000066fcc800000000000000009b6717600000000fcd40000086016080000006d171)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 0x9281a5120000310b7ffc00017cf3f4480000009f54d00006941b83e0000cc576b740000155761880003ffbf08100002d82d3de00016ee6cc5c0000000000000057ffef7f50000348087fe000b139ddffc000049f8e3f8000000000000002e3bb9ffe00000000b77c000000000000000723b26570000016546be00005bbff4843b11cf8ac14800928cb960100000000000000000000000000000203e7c8000091f5283000000000000000024367ffc0000b73fe918000006986ef00000188553e00001e570dfc05dfff7fffb800000369a010000400edefe0000018d9ffc0000009521480024b34c9850000001aec8e0000017069440000000000000004530b281000000000000000000000000000000c66b1800ddf8bcb8f000019be4b0600000000f69400770f37704800000198c010000000000000000000000000002aa9eaaa8000066fac810000000000000019ffffffcc000001baeae80337fe658030000011331aa0057ffef5ffc0003da4e12d800336e62801 else 0x50c59a000005befff400000004b8c80000203e7ff000002642dfe0000000518b40000001fff780001fbeff05000000005ce6000000002da400000000000000002ca77f3000100efdfe200000000000000000006ebe8000009a27ff00000000000000000000000000000000000000010c627ff0000b73a34d2000013295e640000001ffef80000000000000000000000000000002e72c00066307fbf80000000000000000000000000000000000000000000000000698a291e90000007ffd020015ffffffd40000000000000001a935fdb000000000000003318e5a71c0000000000000000000000000000000000000000870bc74003ffc02ffe800000377eff0000002d03aa00006793a11c000346d703f80000894b74f00000000000000000023753c0000007628a800004a9369b000035e88d0200000012ff1c0000008e821800024afea57000000000000000000002d040000057ffef800000000000000001e0ff7a000d01528104003da21a441800018cd617d) else (if Nat.blt k 47 then 0x2003218c80000000403f0000080ffefe00000000fff4000000000000000000000000000001bad7e0003b8bf885400000269fdf800000000b97000000c549da000000000000000377ff8d8800001986caf000000000000000000cf909400000000000000000000000000000000000000000002e94000000000000000000085ff000000000000000b7f9faffc0000000000000044cd77665000000000000000101eb7064000093a2ea0800000049fdb0001883b5bae0003da1bae2c0000025b4bf802ffe7fff5f000004969b4a000000032fa4000009a7af8800000000000000092d3448a0000000000000000024ff2c8000004db39300000000000000000000000000000001749800101fdf7bd000000000000000007efbe8400000b141c480000000ed3d0000019fff2e00000004ca4c00000000000000000003fff00005b043b9a0000006a618c0013ec91fec800000000000000000000000000000000000000cc60ffff8000065aff7f else 0x899cefbffe000b7ffa3cc4001a29bff488000077fc87b000000359a860000000101f400000000000000000025ef70000000b8f460000cf9254fc0000c8bfffa80000000000000044a83c402000247e3a00c00000000000000157e5407f000253246c660000009524a400001627cb18000000000000002298e9066000254430b8c00000000000000000dc427d00044cd21d22000044a6619c00001776fff8000081ba7ff000000000000000000018d9c0016ffe48008000000000000091f927effe0000026e5e5c0001d89e0a88000062a81b5000003570c8e0011aded7e240000011772f80000000000000123f7697420000001b8754000001b208e800004a8a5ff0000006ebc5600000000000000019acd00f802efe78402100000000000000000031509400000006edf80000cc5a6b50000002549b60000000000000000c42cfff800001a503030000100f4bbe0000203d7e0c0000000000000021c21ffdf000001da7f2e0000000000000000092e5b48000024b96d1)))

private def rowKeyGroup6 (k : Nat) : Nat :=
  (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 0x203efe00000000000000048fda5bf800013e413ff0000bbffa1fe00000d14da4400000000000000000001d5f000000000000000034c5137c00000000000000000c6cdff00017065cbc2000ba87f01fc247eed2e83f80000001007b000000d2f1ca0000bfff9c9c00203fbbf8080000003f0fd00000000000000000000000000000000000000003710fff000006a0f0ba0000084f301c00003b13c128001d8a375290000020021020000002864d40001ec7bfff8000000000000000b77ba44200000d2f05a4000000000000000049fdab50000089508560009a7bffffc000000005fa80000002d9c10000dc43b5fe000203fbef7c000000000000000000000000000000dbd0a000000be7a0c0000000000000000bf7fa03000100107f2200044432c93c000002ddf488000000363fb0000000000000000000000000000000000000000c6ee6b100000000000000001e0089ec00001ffe005800048fc93f70000ddf9021e000037106d54000000000000000006d147f else 0x6a6017f4400000aaa7fe8000008917cf00000046ef020000000103f40000d1443058000000000000000000018da0000001ed1d400005bb9b3180000c5490490009a7cecb0600001a83dbfc0000486de0380002c4f9aff00025b52368e000000c9b95c00091f927b68000000000000000112998ce00000000000000000aa0baa8000009a44250000017fff3a0004d3df658400000000000000000f000450899a43a43fe00000000000000000000000000024fdb0db000000f709820000006379240013489fb4b800000000000000024b99bd2000001274c44000000000000000fdf8001f0000000000000000000000000000000000000198c1fffff000001b87bfa0000000000000000000000000000c54902500000d26cbea0006792dbdfc00005fffce4800000000c43000003676e82000005bffeec0002268ffdd800000001dc500024b95473e00002ca76dfc002aaeccb1c800000001da70000000000000003d28607040000004a808800000000000) else (if Nat.blt k 51 then 0x27c82800000000000000000cfffe600015fffd3fc00003199b1280000f526d5f00000001317e0000000000000000019f2fe8000155702c5000006793a1200000171e2c40000012a37d80000000871f0000000000000000001541ec000124ff0388000000000000000000768da0000000101540000001bbed80006efff6bf00000952248e00017ff377fc000001b2084800000000000000000228f3e000001554004000bff7a002800000198c1f000004b79a42000000dc0a74000101fdf7b8000032b39c3000125a6881600000fdffe0400000dd7d73800021c21fd1000000000000000000951ebc00000000000000092bfa95f0000000202520000002e6aec000000d9047800001a18a2b00000c666bf600000004d3fc0013e41e57a80094e3fff7f000006792dfa00045dfffffc00000113474800000023b7f00001a9805fe0006eba22ac400000006efa8012502cd7790000014629be0000010102b4000050c526e8000000218c5 else 0x7ffbc000fe000000518a94000002fddc1800001bbf21f00000d058a820000693ed12400001ffd7c08001bbff1a0d000000000000000011d0ddd400006f5ffe58000cf93418100021c3ffffe00000407f7dc00000cf9bbf800000000000000093f90fb600005bbd1c4400000000672800000097451000000be7712000007713dfc2b00c78f2d48000009a18ff000000000000000377ff8cf40080fbf7000800004531d650000000000000000017ff3dc000000017e880000005ffb7000005ffff3a000000000000000006828e1800001d896e100004947030e000003570c8c0000000000000000095214d0000016d1f02000007ff80ac0002266eecc80000000869300005951cffe00152b36e8a4000165473fe8000045cff7f0000037109f2000000000000000002bfe9f80000000ddfb000000000000000000ffff7c0000000065a800121b7ff8100000000000000000004d3bc000000201ff80000019f24b000000000000000000000000000000224c0800011d7fbdf)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 0x5ffbcfc2002000000000000000000f54d880000000000000000078022a00000000000000000eff90f800013489fb700000000000000006e213f740000094cf9a800000025fed000000000000000034c515a4017cf398c10827af97513cb00000000000000000000000000000010d2580049d09368f0000000000000000000795c40000000000000000494703100000000000000000aaa2aac00004f638d580000003416300000b8f3e46000001a97ed4000017e840b8000027f1d0b00000000000000057ffd3e740247eed2e83800049fb6197000000b29dfe0000028629d40008a67ffd480000000000000016ce07e020000000034340000024b5bf800067ffcb7f000000000000000000000000000033c96de818d9a9be07f00002299fbfe000000000000000b7743e2b8000bf47ffff000054af82a2000008d9fd3c00000888ca780000000000000000012a422000000003364005bbbdafaf80000000000000000c543b2a003b12258a04000000000000000000101ff else 0x11d880efe0000000000000000246f57680055fd3a7ff000003359a02000000cf280c0000000000000000124ff0f0000036410620000000637ac00000000000024b3cc142430000269ffb2600000000000000000000000000000000000000000001ace000000033184000000000000000000000000000780227aa000000891c1c000092cb1e2800439fdcffb00012751eff20000000000000000000000000005f3b88e3000000000000000000000000000027782498000000000000000000000000000000000000000002245180001653ebdb0000336ff9920000dc43dff4000000000000001da6cb581000007a535c2000000136cb400000000000000000aa0df1000000afffea0000018d99fc0000000000000001d23d4370000000dc43e00001d89132c003b4f74e1180000019f2d3000004ffdb76000031b7e7240000016fff48000000000000000b774909a001b8729f204000375e4147800003b12d43007effffff020006b3506e0400000000000000012a3dd37) else (if Nat.blt k 55 then 0x10bf4de0009ec2da0040000117772e8000000000000000000000000000eaf7b6f40000000000000000000000000002c8f8fb60000000000000226737b318800000000000000003358e8600001257f52c00000000000000093d76569000000000000000000481874000000000000000000000000000be79f92600be7feffffc00002253333800005f3cee300000771447200000cdf98dc0000000000000000127ffdb00001177fffa00012a45fedccdffffbffff8044cec6059700000000000000006effefcc00000000000000003ffef9d0000009a16020000cbdd7e240000ec4d2cc8000000621550000000000000000033e47c400034c51370800000000000000000001b2200000044485c000000957f980000000000000000002d746000000000000000049d2e3f800000018e5d00000000000000000000000000000028e69800000000000000000783ffe000006e21f6c0000000000000000002fd7f00002503e63e00000011b3fc0000cf969ff8000000cade9 else 0x13ea8920000001654fc000080ffe67800023a29cfb00000000ede600ee1cd5a8ec00000090d808000b667b2bd0000000000000000033e5fd400000000000000055fbf7ff00023b101dfa000006986bc40000000000001fffeb800210000000a3a7200000027d92400496933a40800000055fd5000000000000000000044ce400abffdfbea80000000000000000004b8c60000375ada7c0017efe40808000093f6b61000000000000000003dcd1a40011295873080004d3fd82b00000000ed3e000000000000000000213cf800003d2860b000000001bb60000000eaf7c00001bad7ed80093f679c57000004940ca2000000400edc000002e3bb9804530c7ff99000019fffca600000022673c000a18a4d868000152c0815000000bbbffe03fffdfffffc00235bdf92f8001fbff018100000800c602000157efdf54000000fff7e80004b6a954d0000018de34600337e4720840000ec5025a80000092c06900001fff6ffa00000004db5400000000000000009a7f7fd)))

private def rowKeyGroup7 (k : Nat) : Nat :=
  (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 0x132960000315337540000247ff928009a7c92c190009a77f2292000000000000000000000000000004a913700000002d5f600001fff7ce4000003650168000024fe5f300055f9481060000000d1144000000000000000008a67d50000000000000000001654740000015576c800000d9aa3100000127908e000403bf7f8400049fc87da800000cfffd90000004f8e7a0000012a4494000000197d3800017df380b00000477521605bbfffff4840000336fe6480000000f07900000cf9aefe00000000000000006378ea080001e936d6f000000cf97f600001fbffa0c0018d9a9be080004d3d7907000008914046000000033934000000000000000000000000001ffefc0020000c5523e44000c5523fea800000bbf9f100000000000000cdf5f104d4000000000000000000594fb000554ff810600000000c42400000000000000000000000000477df2986000044a895540000d5c323780000023770300000d3144f600016fff47a400000000000000000001f7f else 0x80faf4082000000007ffc0001ffef00080000b9b0325000001ea8c2e0000009f20fc00000377e31800002652bff000000dd72f60000000000000049fdab5fe800000ffef99000006eb0bb6000000870f7c000066c3b6480000aaa000100003dccf502000004fae9cc00000023756800001fff7fd00000000000000000b8280440000024ffed8000000000000000000206ea0000000000000000006ebeb80000007b49f00000000000000002268e8fc0000000000000049d47fe9100000009f54e00000b9f7fd4017ff377fbf800771223803000001281f32000134f2c004000013d85b48000477ddc4100000000000000000000000000000ddf8d880002f967167044d1dc614ee00b77fe907fc000050006738044d1dc614f0000cf93597e0000006211fc0000000000000007ffbc001000000000000002df7e83524000109e5bc880000092e5b50000000000000000034a08e40101f51fc1580000801dbdf007ffbc800c60000000000000000026816c80000093f97d) else (if Nat.blt k 59 then 0x17fffc7e00000000805400000000000005b9fd2163b000018cd62320000000000000000000000000000000ddc50000000000000000000269fc000000018d8800000375f5d0000002546fe0005bbff42c40000000000000000873ba430000003dcd1e00000045dcb400000000000000000006631000000fff0160000310aa7fc000000000000001133efe85000000000000000062a8194c0000055965f80000000000000000000000000000000000000091ffb6db80003b8ad7ff00000000000000007883a27400000011df380000000000000001dff21ea000000ede5fc0000003cfb48000000000000000093f6cde000006bb23dc0000770e6b0800003fffdff0000000437620001a5046c440002267fafb800000009a7d01d88f34ee1200002873c14c00cc5d9aa46800002652bfb00010153f4ea000001df074c0000027d8a88000004940d700005b9feed20000269ffb2c000000000000002ddffffff00004a8f4d7a000025452ff40024e9887bf80000ee279ff else 0x17ff3e40000269ffcc8000044cbd99000000000000000017fefffc00000000000000018cce78b0024b59fbffe0000000000000000027d827800043843f7300002002103a00000005fa1c00018de345f800000000000000001251f620000555001fc000129bdb1c80000f6887110000080fefbe000000010d8400abfa4a015800046b7befb0000000594d60000269e6264000005c7423800019fff28b000000001dc6000000d30d84003b4da1cf0800015fff49d000000000000003212a2068c0000078031480000002716301ed27b25b020000033e6fec000000433298000049f0cc90000006eb5b60000013e3d5400000359be880000000204500000008dd220000000000000000003b89e8000000020470000008079fa0000b8ebc5640018aa1cfea80000036eacb000011d0daf60000011772f400224517e918000928186f9000555000ffe0000000bb71400000027d86800000009a4500007ff7cc7e0000000000000000000000000049fdaff7f)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 0x31b3537c0e00000d90412c00000a005248bff7fffe8010000757bdb3e00044ce7fffc0012b4ac2fe800003be0e73000000801dbe00003573883c000c6e8622d80000000000000000033c96e0005951ceffc00002bfe9bd800000000000000002e7dbde00000000000000000049a3d80000004fb2b00003b8823ae00007626b6a4000004a8f4d800004d0c68100002d843ffe00000346d704000000000000000000065f5000000000000000001bad6d4000000d26cf800899fb8c4b000000000000000000010de4000095ddc0b800000000000000009281876000000049a44000002d6ccf8002ffdfdfff0000693e75660000000226740000000000000000000899b05bed0983ffe000000aaa00400000000000000000000000000000b139de00016eff42c4000000000000000000000000000001a199200005bfff4240000407d4d480000800c493000000001e0e000000d05dfc00032f2ecff800000000000000000f714fe00000002f80411ad90c90b080000008b9ff else 0x121b3ffcfe0000000000000000202a7ea800000000000000008a5ee0200000f49b1fc00000004d0c800000000000000000affa3e0000013bc57c0000ac0b17580000005951b0000000000000377ef510204000003d8f6f80054aece7bb00000012a4aa0000123eee04000000497338015fff49cff00000634a906000003ad8a140000080ffbf80000000783d00000051cd2e0000538df53c0000000000000000000000000000dd7d73a000001b354640000375f5cd80024367b7930000486cfcfe00000dbc22940000177f4288000001a83db0000000c6d6a00000023b9040000000000000000000cf9b0000000cf96a000001626b9400000091f928000033ffe5300000025483e0000009f1b44000018cd5fc800005fbb82f00000000000000127aee25fc004533f7fbf80008a67ffd5000019b0ee3a0157effffdfc001bbf179728000000da2990000000000000000b13e60d40000000000000000012b8c300000010bf7a00000006798400000009375800000000000) else (if Nat.blt k 63 then 0x1fbff017120000005550040000486a9ad800077c1ce3b00000036468e0000022ee5cc0000096d52180001dffcd77000000017cfe0000000000000049ffd9b1d8000000067270fff77f011460001fffffffc000016ff45d80000645fcdd00001117a67e000003d29ab4000439fdd2180000000000000023be7ffbe0055fbf4ea840000000000000000000000000000000000000006ae521c4000cdfbe64080005c75e2df0000000000000000005b0684000693ef49080000594ee7d000000203e5200001e1a5fe40015544ffec800000019ff300000000000000066ffcc6640114c31bfff8000002569630000000000000000000000000000006e1e08000002ca8db0bbffeffff6e0000025459fc00002f9ffc08176e27e90fd000000000000000337fe5584000018cd61a800000024fd9000067cb950200017eff3a84000000000000000024fff91000017e879be0000377e407c00003abb3f18000002862950000c6d0894a00000afffdec00000b7fa348000009a7bff else 0x87092b460000004446540092d25b83d80000005dfd100000b77a43e000004ca5664000068a1da0800003c004d70031b5afffb60000000228f400004fb150980000000445f000000f526d60000001e0f7c00000cf9359800000000000000000363a8e000000000000000000202a78000000000000000000000000000ee2788ec000032a784b80001372fff300000a9cf68e00002ca8f21400253356bd1800050e75aa100000000000000055f94ac040000057fd3a800001554fdf0000000439fa00000000000000000000000000000000000000000a39a5a00000000000000000000000000000c6ec3f0000007e1f22000012a41ed4000092d2694800148b06a8100000000000000001a980544000349f7a488000518a6f7f00009a7ff31e000000000000000000000000000005fa1e7000019f34bb200000be76f240000003b8ad800000000fc50000001bbf220000000000000001541be1b80000000000000c6d67ab7c20000000084f400000000000000005d3fa0d)))

private def rowKeyGroup8 (k : Nat) : Nat :=
  (if Nat.blt k 67 then (if Nat.blt k 65 then 0xb60b2417f2000018a8205c0000000000000000000000000000247ed2e0000000000000000019fbff80000000d0c30094ccf10f62000000000000000000640928000005bbbb300000022671e0005951cff9c0000034332f80003213a62100000017e8fe000496bf23bc000000269f38000001274b900000000203e0000001281a40000040402b8000067cd5ff0000000000000000000eb62400000002aa18000022673bf000000000000000000000000000000808058000000033190000003ffefe000000010e3400000004db88000078876af00125acffffe0000001e93640000004ae508000b77a38870abfa49c2b02002dcfe90c8c0001fffef6f80000000000000005ffcdffe00000f73fffc0000000000000002df67f0300000000201e000001df0e6400003b8723b800000000000000047434c52000000171d3400000026c608000000000000000005f3f7e0001a024aafc00000032b5f800002636845000000376fbe000000075b2c0005ffff3ff800349f7a487 else (if Nat.blt k 66 then 0x2652afc0000000000000000002ca8f0000000369260000000344140000005c7778000000000000000003ffc06000000000000000000008348000000021c7000000000000000000000000000093f6c3780000002ffe70000006ca02e0000093d77140003abdedbf8000001251f70114c31bdefe00000748f51c000088bd33e80000013e3670000000000000000000000000006366b6f78000000000000000000000000000000000000000000000000000032048b000000000000000000ee2b5c000000000000000000475ff0011228beed2000000000000000157ffd3a8000000368dd0000f49b62de00013216fe040000000000000000cd63459000cdff98ffe000000000000000bfffdbfe800001057fff000034c513d60000050e1d6400000000000000024e88505000002d8433e006efffff7dc00322fe6062800092d1b69700000092b8ee0000010374f4000000000000000217e2e0300000132950200019f34b984034510c0f8c8000002ffe7d else 0x2aa8007ffc0025b5d1977800000098e7f0000000000000000080f93d400377fe34078000001dbcbd0000000000000055ffffff540000017fffc8000000000000000000000000000004f8ec40000000000000000012ff190000000000000000636364cc000000082bf8000fdffffff00018da0d29600000000cdfc0002e7dff4a80006211cef700000101f79a000407fbfffc0000000000000129c7ffd2300000762813e000024fed7fc000000bff7f800009de2a710000000d1d3e016ef46597fc000000000000000000000000000006c7f5e00080df3f9040000024b59e8000000000000000101f7efa000cc60ff7fc00000eaf7b680001652b4130005fbb82d02000f49b6b1c4002fd1e757b8000000067cd00005bfbafd20000000000000000000000000000000000000000000000000000000000000000a2d2db80000d0ff45f0000000000000000000000000000b8e9890800000000000000000000000000001177ffc0000001318b8000067fffff)) else (if Nat.blt k 69 then (if Nat.blt k 68 then 0x2d039f400000000000000000000000000002638a3e000019f2febc000000000000000000101bf0000000067ce00000000899c000005505d580023bd54a4900000000000000000ee2fb5c0000134f15080000001177f000000024b5a000049d2315c0000003ffb0800000000000000001ab9c420231b4d8dda4000000000000000000022690000000021ce0000002aa80400000bf5eff80000f49b76f0000dba79b2e000001d8a26c0000044a8eb8000017fefff00177ee5fffe0016e6ed148c00009a3ffef80000171d5c50000000d42760165473fe6fc000000000000000000bbfff0000000000000035741e756c000b136071c80000012377b000002edc2220018a8e0d10c0017242203f803da4f04b6100001dc4b84a00000021807402f9e6e898180000195a7a1000000b29b2600005fffecfc00000025b418000001d88f70000e4746252000000045d540000036ea0b80000000000000006efffffe000157ff4df40000000000000000bbf72ff else 0x4a71fffca00000093f1bc0000000000000000000000000000000000000000032d7fc0000000000000000000000000000f3e982200001cac83e400000000894800067fff2970000002e0a7e000000000000000002d9c0f803ffce0013d0000005adac600000001a29c00000fc338480000000000000001da6cffe0000007ffdf400000748f6b8000000cf9af000001274c42000000000000000000000000000000000000000000000000000007ffdd4000007629cf800000000000000310b3fffe00000336d96c00000000000000000044d1f0000008dd59e00004fae9bc400093f90fff8000000000000000011ba43e00000002b8ec0000000000000005228551300173e40382a000002545ffc0044cfffffe800001bacea900000ed3f8960000000000000000899d8c480009901a20d000000366cfe00002fffe7f400000000000000001953c130000012a44920000000f49b400000024a2380000001177300000000000000000000000000000fe17da800018d9ffff) else (if Nat.blt k 70 then 0xfff780010c000000000000000000ec4d3000000050c5a000005f3d05c00001b3601b80000d1bb2410000000000000000003abc64000013eba6f800000138b17008a67deb30200005f3ce44400000005ffb80008998b317000022662cc600001b27a4ec00000000000000000080fff000873fffffe000006efc62c00000000000000000000000000000000000000004f92bd400005befd20803da2f3ba630001177f6fe2000000000000000000000000000000000000002268ffffe004533f7144c0000123ffff800003b8823b00000000000000000cc364cc0000003507b80bf770540090000000000000000000f079c00002fcf81780000337ff99000000000000000001dc5f6c0000366aaf18003da4fdfff000000b5bcfe000027d74de4000000008a680000000113d0000003b4fe600000000000000000000000000000dd7c110000019024a60000011d77140000589a2ac800134ede4630000496bdb4a00004d3bfffc0002aa8a0058000011d880f else 0)))

def rowKey (i : Nat) : Nat :=
  let k := i / 64
  (((if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then rowKeyGroup0 k else rowKeyGroup1 k) else (if Nat.blt k 24 then rowKeyGroup2 k else rowKeyGroup3 k)) else (if Nat.blt k 48 then (if Nat.blt k 40 then rowKeyGroup4 k else rowKeyGroup5 k) else (if Nat.blt k 56 then rowKeyGroup6 k else (if Nat.blt k 64 then rowKeyGroup7 k else rowKeyGroup8 k))))) >>> (47 * (i % 64))) % 140737488355328

private def rowBitsGroup0 (k : Nat) : Nat :=
  (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 0x800000000003e0000000000320000000017fe000000000004000f7fffff7e000000000ffe0000000003f6000000003bee00000000000200000000006e00000000001c00000000000200000000007e0000000000000003ff7fff760003ffffbfee000000000002001ffffffffc00000000000a0000000000000000000000000000000000020000000000de0000000000f600000000000000000000000c000000000006000000000ffc000000001fde00000000007e00000000000000000000000e0000000000000000000000000000000077de00fbffffefae00000000001e0000000000aa0000000000340000000000000000ffdfffd400000000007e00000000003e00000000000200000000002a000000000fde00000000000e0000000000080000000000060000000007fe000ffbfffffaffff7ff5df5000000000003c00000000000600000000000000000000001c0000000003fe00000000000400000000000e003bfffbf7200000000000000000000000fe000000000000 else 0x1e00000000000000000000001c0000000000060000000001fe0000000000020000000007f600000000000000000000007600000000001e00000000000600000000000000000000000e0000000000000000031fff320000000000020000000001f6003ffff7f776000000000006000000000ffe0000000000fe00000000000200000000003e000000000006000000000ffe00000000000000000000001e0000000000000000000000fe00000000000e0000000000060000000003fe00000000000600000000000000000000000200000000000000000000000200000000000400000000000200000000000000000000000000000000003e00000000000200000000000600000000000200000000000600000000000000000000004c00000000000000000000001e0007fff7f77e00000000000600000000000000000000000e00000000000a00000000007e00000000000400000000003e00000000001600000000000600000007fdde000000000000000000000006000000000002) else (if Nat.blt k 3 then 0x60000000003fe0000000000060000003ffff600000000001c000000001e7e0000000000000000000000060000000003fe0000000fffde00000000000200000000000600000000001e000000000000000000003f7e0000000000000000000001c000000000000000000000000a0000000000020000000000040000000007fe00000000000000000000005e00000000000e0000000000000000000000020000000003fe00000000003e0000000000ee00000000001e00000000000000000000000200000000007e00000000003e00000000000800000000000600000000000200000000000c0000003f7fd600000000000200000000000000000000000200000000000e00000000003e00000000000200000000000000000000003a000000001ffe0000000001fa003ffdfffffe0000000000fe00000000000000000000001e00000000001e000000007fde00000000000000000000000000000000000a00000000000000000000003e00000000007a00000ffeecc4000000000002 else 0x7de0000000000020000000000060000000003fe00000000000200000000000000000000000200000000000e0000000000060000000000000000000000020000003f7ff400000000000600000000001a00000000000000000000000000000000fefe00000000003e000000000000000000000000000000001f46000001fffffe000000000006000000000000000000000002000000007ffe0000000000020000000000fe00000000000000000000000c00000000003e00000000000a000000000002000000003fee000000000000000000000000000000007ffc00000000000600000000000200000000000200000000000200000000000e00000000037c0000000003fe00000000007e00000000000600000000000e00000000000e00000000001e00000000007e00000000000e0000000000000000000000000000000000060000000000020000000001fe00000000000200000000003e000000000ffc000000000006000000000006000000000eaa000000000000000003fffffc)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 0x6eee000000fffe4c0000000003fe000000077ff4000000000006000000001ffe00000000001e00000000000c00000000001e0000000000000000000001e000000000000000000000000600000000000000000000000a0000000000000000000017d600000000000000000000000600000000000e0000000003a600000000007e00000000003e00000000001e0000000005fe00000000007e0000000000000000000003fe00000000001e00000003fffe00000000003e0000000003fe00000000001e00000000000200000000fbae000000000006000001fffffe0000000007fe0000000000fe00000000001e00000000000e0000000001fe00000000000000000000001a00000000000200000000000200000000007c0000000001fc00000000000000000000000000000000000200000000001a0000000000000000000000fe00000000000600000000000000000000000e00000000000e00000000000e0000000003fe0000000007fe00000000000200000000003c else 0x2000007ddf57800007fff7ffe00000000000000000000001e00000000000e000000000006001ffdffffdc0000000035fe000000000000000000000002000000000000000000001ffe0000000000fe0000000000000000000000060000000000f80000000003fe0000000001fe00000000000000000000000000000000000e00000000007600000000003e000000000ffe00000000007c00000000000000000000000600000000000400000000000000000000003e000000003ffe00000000000200000000000000000000000000000000000200000000001e00000000003e0000000000000000000003c600000000001e00000000007e00000000007e00000000000000000000001600000000000e0000000000020000000003fe00000000000600000000000200000000001e00000000003c00000000001e0000000000060000000000000000000000040000000007fe00000000000200000000007e00000000003e00000000001e00000000000600000000000e00000000001e) else (if Nat.blt k 7 then 0x3c0000000000000000000003be000000007ffe0000000000020000001fdff60000000000060000000000000000001fffde00000000000e00000000000200000000000000000000003e0000000000000000000000000000000000fe00000000077e00000001fffe0000000000000000000007fe00000000000000000000000600000000001e0000000003fe00000000001e00000000000000000000001e00000000000e00000000003e0000001fdffe00000001ffde00000000000000000000000000000000000600000000007a00000000001e0000000000f6000000000000000000007f7e00000000000000000000000e0000000001fe000000000000000000000dde00000000007e0000000003be00000000000e0000000007de00000000000000000000000000000000000600000000037e00000000003e00000000003e000000000000000000000ffe00000000000200000000001e0000000000020000000000000000000000000000000fffdc000f8ffeeefa0000000003f6 else 0xe00000000000600000000000200000000000000000003fdfc00000000000000000000007600000000001e00000000007e00000000000000000000037e0000000000ae00000000003e00000000000200000000003e00000000000600000000000000000000000e00000000037a00000000003e00000000000600000000000200000000007e00000000003e00000000000200000001fdfe00000000003e000000000000000000005dd600000000000200000000000000000000000e00000000000600000000000200000000000200000000000600000000003a00000000000000000000000e00000000007e0000000000fe00000003fafe0000000000de0000000003dc0000000000060000000000fe00000000000000000000000000000000007e00000000000600000000000600000000000200000000007e000000005ffc0000007ff7fe0000000000000000000000060000000000020000000001be000000000000000000001f7e00000000007e000000000006000000003fba)))

private def rowBitsGroup1 (k : Nat) : Nat :=
  (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 0x600000007fdf600000000000200000000000600000000007a00000000000600000000000400000000000000000000000000000000003e000000000006000000007f7e00000000000600000001dffc0000000000060000001ff7fe00007dffdf7600000000000e00000000000600000000001c0000000000000000000000020000000000160000000000360000000e8efa00000007ddfc00000000000e0000000000fe0000000007f800000001effe0000000000fe00000000000600000000003a00000000001c000000000ffe0000000000020000000000040000000000fe00000000000600000000000000000000000400000000000200000000000e00000000000200000000005e0000000007fe000007f7fffe000000fffffe00000000000600000000000600000000000000000000003e0000000003f800000000077e00000000000200000000ffee0000000000020000000003de00000000000200000000006a00000000000000000000000e000000000002000000000002 else 0xffdc0000000007fe00000000037e00000000000600000000000000000000001e000000000006000000000006000000000000000000000000000000000006000000007c3a0000007fbeea00000000000600000000000e00000007ff7e00000000007e0000000007fe0000000000060000000001fc0000000000060000000000060000003d5d7e00000000003e00000000003c00000000001e00000003ffea00000000000000000000002600000000000e000000000006000000003ffe000000000000000000001ffc00000000001400000000000e00000000003e00000000000000000000000000000000000e0000000000020000000000020000000000060000000000020000000000fe00000000003e00000000000000000000000000000000000600000000000400000000000200000000000e00000000001c00000000007c00000000000200000000001e0000037ddf7c00000000000e000000000002000000000002000000ff7ff600000000017e0000000000160000017f7f7e) else (if Nat.blt k 11 then 0x1ffe00000000000e00000000000200000000000600000003fffe0000000001f200000000001e00000000007e00000000002e00000000003a00000000002e00000000000000000000001e00000000000200000000007600000000003600000000000600000000007e00000000001e00000000000000000000000600000001f7fe0000000003be00000000000200000000000000000000000e00000000000000000000001e000000000000000000000ffe00000000000200000000000000000000000000000000000200000000000000000000000000000000074000000000000400000000000000000000001e000000000000000000000000000000000000000000003ffe00000000000600000000007e0000000001fe00000000ff7200000000000e000000004bde00000000000600000000000a00000000001e00000000000200000000000000000000000000000000000e0000000000060000000003d600000000000600000000000000000000000000000000007e000000000002 else 0x3dfe00000000007e000000000004000000001ffe0000000000020000000001f600000000000000000000005c0000000000020000000000000000000000f80000000000000000000000020000000000000000fff7fffe00000003fffe000000001dfe00000000000600000000000600000000000200000000007e00000000000000000000000000000000003600000000000e0000000003fe00000000000200000000003a000000000002000000000078000000000000000000001f7e00000000000200000000003e0000000000de000000001fbe0000000001fe00000000000600000000007e00000000000200000000000000000000003e00000000007e00000000001e00000000000600000000001e0000000000ee0000000001fc000000fffffe0000000000360000000000020000000000000000000000000000000007fe00000000001e00000000000e000000037dde0000000000020000000007fe0000000000000000000000060000000000060000000001fe000000000006)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 0x60000000000020000000001e200000000000200000000000000000000007e0000000005de00000000001e000001fff7fe0000000000000000000000de000000000000000000000000000000000004000000001ffe000000000df40000000003fe0000000000000000000000000000000001de00000000001e00000000000000000000000200000000000200000003dff6000007feeffe0000000000be00000000003e00000000000e00000000001c00000000000e0000000ffdfe0000000003de00000000003e0000000000fe00000000003e00000000000600000001fdf60000000000000000000000020000000003fe00000000001e0000000000000000000ffeba000000000000000000000036000000007aee00000000001e00000000000e00000000003e00000000000600000000001e0000000000020000000000020000000000020000000000040000000000000000001ffffe00000000000600000000077e0000000000000000000000020000000007c00000000000fc else 0xbba00000000003c0000000000020000000000000000000000fe000000000002000000000ff600000000000c00000000003e00000000000600000000000200000000000200000000001e0000000001fe000000000002000000005dfe00000000007e00000000000600000000003e0000000007fe00000000000e00000000003e00000000000600000000000e00000000007e000000000000000001fffff600000000000200000000003e00000000001c00000000000600000000003600000000017e00000000001e0000000007f600000000000000000000000000000000000e00000000000e00000000000e00000000000200000000000000000000000200000000007e00000003bffe0000000000020000000000040000000000000000000000360000000001f600000000077e0000000000b00000000003fe00000000001e00000000007a0000000000fe000000000000000000003fee00000000001e000000000002000000000ffe00000000003e00000000003e00000000003e) else (if Nat.blt k 15 then 0x1e7e00000000000400000000000200000000000600000000000600000000000600000000000600000000001400000000000c00000000000200000007ffd6000007fffffc000000000000000000001fae000000000000000000000000000001fbfefe00000000000200000000000000000000001e00000000000000000000001e000000007f3c0000000000de00000000000200000000001c000000000002000000003d7e00000000000000000000003e00000000003e00000000003e00000000000c0000000000060000006afbfe0000000000be000000000002000000ff7ffe0000000003ee00000000000200000000000e000000001ffe0000000001fe00000007ebfe000000003efe00000000007e000000000000000000000006000000000fea00000000000600000000000400000000000000000003ffde00000000000000000001fffe00000000000600000000007400000000000000000000000e00000000000e00000000000400000000000200000000001c0000000001fe else 0x200000000000e00000000003e00000000001e00000000000000000000000600000000000000000000000000000000000200000000007e00000000000600000000001e0000000000000000000001fc000000000006000000001ffc0000000000060000000000000000000000fe00000000000e00000000000000000000003e00000000000000000000001e0000000000060000000007fe00000000000000000000001e00000000000200000000001e0000003effee0000000000fa0000000001de0000001ddffe0000000000060000000000060000000000060000000000020000000000fe00000000000000000000001e0000001ff77e00000000003c00000000000200000000000000000000000e00000000000600000000000200000001fffe00000000000200000000077600000000000000000000000600000000007e00000001fffe0000000000020000000001e000000000003e000000007d7e00000001f7fe00000000007e0000000003fe0000000000000000000003f6)))

private def rowBitsGroup2 (k : Nat) : Nat :=
  (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 0x400000000f5fc0000000000020000000000060000000000060000000000060000000000d400000000000200000000000000000000000000000000000000000000000c00000000000000000000000200000000001e000000000002000000000000000000000006000000000000000000000006000000000006000000000002000000000016000000000002000000007ffe00000000000000000000003600000000000e00000000000600000000007e000000000ffe00000000003e0000000001de00000000000000000000001e0000000000160000000001fe00000000000600000000007c00000000001e0000001ffff600000000000000000000000000000000001e0000000017de00001ff7fffe00000000001e0000000000060000000003fe00000000000000000000000200000000003e00000000003e00000000000200000000001e0000003fffbe00000000000200000000000200000001fffc00000000000000000000ffbe0000000000060000000003fe0000000ffffe else 0x1fff7ff60000000000000000000000fe0000000000000000000003fe0000000000000000000000060000000003f600000003beee00000000000e0000000003de00000000000000000000000200000000003e00000000000000000000000e0000000000000000000007fe0000000000fe0000000007fe00000000000000000000001e0000000001d60000007ffffe00000000000e000000000dde00000007fffe00000001dffe0000000000060000000007fe000000003f3e000000000006000000000006000000007dfe000000000006000000001ff6000000000f7e00000000000200000000000000000000000400000000000e0000000000020000000001fe00000000001e000000001ffc00000000000200000000000e00000000007e0000000003fe00000000001e00000000001e000000000002000000000002000000003ffe000000000002000000001f7c00000000017e00000000f7fe0000000003fe00000000075e00000000000200000000000200000000ebfe) else (if Nat.blt k 19 then 0xc0000000000000000000000fe00000003cffe00000000001e0000000000020000000000000000000001fc00000000003e0000000000000000000000000000000003fc0000000000740000000000000000000000000000000000000000000000000000000007fe0000000000020000000007f600000000000e00000000000200000000001600000000003e00000007fffc00000000000000000000001e0000000006ba00000000000e00000000001e00000000000600000000000e00000000000000000000007e00000000000200000000001e0000000000000000000000020000000000fe00000000001e000000000006000000000006000000000002000000001ffe0000000000020000000000060000000000000000000000000000000003fe00000000007e0000000000020000000003fe00000000000000000000000000000000000200000000001e000000000000000000000006000000000fbe00000000001c00000000000200000000000c else 0x1e0000000003fc0000000000fc0000000000020000000000000000000017fe0000000000de000000000002000000000000000000000000000000003ffe0000000000000000000000060000000000000000000000000000000000000000000000060000000000060000007ffffc0000000000fe00000000007e00000000000000000000001e0000000000ee00000000000600000000000000000000000200000000003600000000000000000000000600000000000000000000001e00000000000600000000000e000000000002000000000ffc00000000007e0000000000020000000001fe0000000000000000000001f6000000000002000000001ffe00000000000200000000000600000000000000000000000000000000003e000000001fde00000000007e00000000017c000000003ffc00000000000000000000000e0000000000560000000000000000000000000000000000020000000000020000000000fe00000000000000000000000e000000007dfc)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 0xfbe00000000003e00000000ec7a000000000006000000000ffe0000000000000000000003fe00000000000600000000000600000000003e00000000000c0000000000060000000000fe00000000000e0000000000000000000000000000000000020000000000000000000000020000000000060000000000de0000000000000000000000060000000007fe00000000000000000000000000000000001e000000001ffe00000000005e00000000000200000000fff60000000000140000000003fa00000000000200000000001e00000000000000000000000000000000000e00000f77fdde00000000000600000000007e0000000000000000000000000000000000fa00000000000000000000003e000000000b8e000000000ffe00000000000000000000000200000000000e0000000000060000000000000000007ffffe00000000001e00000000007e0000000003f600000000003e00000000ff5e00000000003e000000000056 else 0x1e000000000002000000000ffc000000001ffe000000003df60000000000fe000000000ffe0000000003fc00000000070e00000000000e00000000001e00000000000e00000000000000000000003e00000000000200000000000e000000000000000000000004000000000006000000000fde00000000000e00000000000600000000000000000000000200000000000000000000000000000003f3fc00000000000000000000000000000000000200000000000200000000000600000000000200000000006e00000000000600000000003e00000000000000000000000e000000000006000000000002000000007dfc0000000000fe0000000000020000000000000000000000060000000037d60000000000000000000000fe00000000000000000000000000000000000000000000007e00000000000600000000000000000000000000000000000200000000001800000000003e00000000000600000000000e000000000006000000000000000000000000000000000016) else (if Nat.blt k 23 then 0x1e000003fffffe00000000000000000000001e00000000000000000000000e00000000007e000000000ffe0000000017fc00000000003e0000000000020000000000000000000001dc0000000007fe00000000000000000000000e0000000000fe000000000ff60000000000000000000000f2000000000000000000007ffa00000000000200000000000000000000000e00000037fffe0000000000060000000000060000000000fe00000000003e00000000001e000000000006000000007bfa00000000007e00000000000200000000007e00000000000000000000007400000000000c00000000007e00000000000e00000000001e00000000000e00000000000a000000000004000000000006000000000006000000000ffe000000007fdc00000000007e00000000000000000000003e0000000000060000000007fe0000000000000000000000020000000000000000000000020000000000000000000000fe00000000000e000000000000000000000002000000001ffe else 0x7c000000000002000000000000000000003fdc00000000001e00000000001e00000000000000000000000600000000000e0000000000000000000001be0000000000000000007fbffa00000000fffc00000000001e00000000007e00000000005e00000000002e0000000000020000000001ce00000000000400000000007600000000000e00000000001e00000007fffe00000000000000000000000200000000000e00000000000e00000000000200000000000000000000000600000000003e00000000000e000000000fc00000000000000000000000f600000000000e00000000001e0000000ffffe000fffffdffe0000000000020000000000fe00000000000e00000000000e0000000007be000000001ffe00000000001e0000000003de000000000002000000001fbe0000000000f000000000000e00000000000200000000001e00000000000000000000000e000000000000000000079dfe00000000000000000000000600000000000600000000000000000000001c)))

private def rowBitsGroup3 (k : Nat) : Nat :=
  (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 0xff7fe00000000000e0000000001fe0000000000060000000000060000000001fe0000000000020000000000000000000000000000000001de00000000000000000000000600000000fffe00000000000e00000000000e000000000000000000000ffe0000000000fe000000000002000000000002000000003bfe00000000000200000000000200000000000200000000000000000000000a00000000007c0000000001fe00000000001e00000003fdfe000000001ffe000000000006000000000000000000007ffe00000000000600000000000200000000000000000000075c00000000000000000000007e00000000000e00000000007e000000000fde00000000000600000000007e0000000000020000000000060000000000000000000007fe00000000000200000000003e00000000000000000000000200000000000600000000001e000000001ffe00000000000000000000000200000000003c00000000007c000000000000000000003ff600000000002e0000000037f6 else 0x200000000000200000000000000000000003e00000000000e00000000000000000000038600000000000200000000001e00000000000200000000000200000000000600000000000200000000003e00000000003e00000000000e00000000001e00000000000c00000000001e0000000003fe0000000003fe00000000000600000000000200000000003a000000000002000000000000000000000000000000000000000000000fc600000000000000000000000000000000001e00000000000600000000000e00000003fdfc00000000001e0000000000020000000003fe000000003ffe0000000000060000000000020000000007fe000000007dde0000000000fe0000000000fe000000002ffe00000000000e0000000000000000000000fe0000000fdffe0000000000000000000017de0000000001fe00000000001e00000000000400000000000000000000000e0000000007fe00000000001e00000000003e00000000001e000000000000000000001fbe000000000000) else (if Nat.blt k 27 then 0x1efe00000000003c0000000001fa00000000003e00000000003e0000000001fe0000000000f600000000000600000000000c0000000000000000000007de0000000007fc00000000000e00000000000000000000000000000000007e00000000000600000000000e000000000006000001f7f77c0000000001fe000000000dfc00000000000e00000000017600000000000200000000000e00000000000e00000000003e00000000000600000001fffe00000000001e00000000000200000000000e00000000000000000000000000000000000200000000000600000000000c00000000007400000000000e0000000000060000000000060000000000020000000000fa00000000017200000000003c0000000000ee00000000000200000000003e00000000001e00000000000000000000003e000000003ffe0000000000000000000003fc0000000000060000000000000001ff7faefa00000003fffe000000003f0600000000000e0000000000f600000017fffc0000000077fe else 0x7c0000000000000000000000000000000000000000000000060000000000000000000003fe00000000000600000000003e0000000000000000000000de0000000000f600000000000000000000003e0000000000020000000000000000000003fe0000000000000000000000000000000000000000000000000000000000060000000000020000000fffee00000000000600000000000600000000000e00000000000200000000001e0000000000000000000000000000000000fe00000000001c00000000000e00000000000000000000000e000000000000000000007ffe0000000005fe00000000000600000000000000000000000200000000000200000000001e00000000003e0000000000000000000000020000000000fe00000000000000000000000000000000003400000000000000000000000600000000005e000000007ffe00000000000e00000000007e00000000777e00000000000400000000003c00000000001600000000000000000000003e000000000006)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 0x600000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000fe00000000000600000001dffe00000000000e00000000001e00000000003e000000000000000000000002000000000000000000007ff60000000000020000000003be00000000000000000000001e00000007fffe00000000000000000000000000000000000e00000000000200000000003a00000000000000000000000000007801dffe00000000000000000000000000000000000e00000000f9fe00000000003e000000003ffe00000000006a00000000007e0000000001fe0000000000060000000000020000000000000000000007fc00007e7fffbe0000000000f80000017fdf7c00000000005400000000001e0000000001fe000000000000000000000000000000003ffc000000000000000000000000000000003ffe00000000000000000000000400000000000e0000000000000000000003fe else 0x7fe00000000077e000000000000000000000002000000003ffe00000000000e0000000000fe0000000000fe00000000000e00000000000e00000000000e0000000001fc0000000000060000000001fe00000000000000000000003c00000000000000000000007a0000000000000000000001fe0000000000000000000001fa00000000177c00000000001e00000000000e0000000000060000003fc7fe0000000000020000001ffffe00000000007e00000000000600000000007a00000000000000000000000000000000000200000000000000000000000e0000000000060000000000360000000000000000000000060000000000fe00000000003e00000000000000000000fffa0000000000000000000003f600000000000200000000007800000000000e00000000000600000000000400000000000e00000000000200000000003e0000000000000000000000060000000000060000000000fe0000000000060000000000060000000000f6000000000004000000000000) else (if Nat.blt k 31 then 0x200000000000e0000000000020000000001fe00000000000200000000000000000000003e00000000017e000000000000000000000000000000003ffe0000000000000000000000060000000000060000000000020000000000000000000003de0000000ffffc000000001bfe00000000000200000000003a0000000000000000000000160000000000fe00000000003800000007febe00000000001e0000000000760000000000fe000000000000000000000fde0000000001fe0000000003fe000000001ffe00000000000000000000003600000000000000000000000000000000000e0000000000060000000003fe0000000002fe00000000000000000000000000000000000e00000000fffe0000000000020000000007be00000000000600000000001e00000000000e0000000000000000000000020000000000000000000000060000000000fe00000000000000000000000c00000000000000000000001c00000000000e000000000006000000000016000001ffdff6 else 0x1ffffe00000000001e00000000000e000000000ffe00000000001e00000000000200000000000000000000001e00000000000000000000000000000000000000000000000000000000000200000000000200000000003600000000000200000000000e0000000075d600000000000000000000000200000000000200000000000400000000000e0000000001fe0000000000000000000000020000000000040000000000de0000000000040000000000000000000000040000000000060000000ffbfe000000001ffe00000000000e000000000fde00000000000e0000000001fe00000000001600000000000000000000006e00000000000000000000000000000000003c00000000000e00000000003e000000000000000000000000000000000000000000ffffde00000000000c00000000000000000000000e00000000007c00000000003e000000001fd40000000001fa0000000007de000000000002000000000000000000000ffa0000003ffffe000000000016000000000002)))

private def rowBitsGroup4 (k : Nat) : Nat :=
  (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 0x200000000006a0000000003de0000000000020000000000000000000000060000000000060000000000000000000000020000000000040000000001fe00000000000000000000001e0000000000000000000000fe0000000077fe00000000000a0000000003fe00000000001e000000000000000000000176000000000000000000000000000000035dfe00000000000000000000003e00000000003e000000000002000000001ffe000000001ffe00000000000000000000001a000000000002000000000000000000000000000000001f7e00000000000000000000000000000000000000000000000200000000001e0000000007fe00000000003e000000000000000000000000000000000000000000003776000000000002000000007ffe0000000000de0000000000000000000000020000000003fe0000000003fe00000000001e0000000000060000000000040000000007760000000000020000000000fe00000000007e000000001fee00000000001e000000000006 else 0x60000000000160000000000f600000000000000000000000200000000000e00000000000000000000001e0000005fffde00000007ffde0000000f7ffe00000000000000000000000200000000000000000000000e0000000000ee00000000003e00000000000600000000000600000000000e00000000002e000000007ffe000000001ffe000000001ffe000000001ff000000000007e00000000000600000000000000000000000600000000000e00000000000000000000ff7e0000000000fe000000000000000000000ffe00000000000e00000000001e00000000000e0000000000f60000000001fc00000000007e000007ffffdc00000000000200000000000000000000000200000000000600000000000200000000000200000000000000000000001e0000000000060000000001de00000001ff5c0000000000000000000000020000000000040000000000020000000007fe00000001df7600000000000a00000000000000000000001e000000000006000000000006) else (if Nat.blt k 35 then 0x1fc0000000003fe000000001ffe00000000000000000000003e00000000000000000000000e00000000001c00000000003e00000000000000000000000000000000007e000000001ff40000000000020000000000fe00000000000e0000000000000000000000000000000003fa00000000000000000000000e0000000000060000000000000000000efff600000003ffd600000000000e00000000000200000000000400000000000e000000001ffe00000000000400000000fffe0000000000380000000000000000000000060000000000fe00000000000000000000000200000000001e00000000001e000000000002000000000002000000000000000000000ffe00000000000000000001efbe0000000000000000000000020000000000000000000000020000000000fe000000000ffe00000000001c000000000ffe00000000037e00000000000e0000000000000000000001e000000000000200000000000000000000000e00000000003e000000000000000000000006 else 0x1fc0000000000020000000000020000000000dc00000000000200000000000e00000000000200000000fffe000000000f0000000000003e000000000ffe00000000000e0000000000fe000000007efe00000000001c00000000001e0000000000020000000000000000000001fe00000000000000000000000000000000003c00000000000200000000000e00000000000e00000000000600000005f87e000000000ffe00000000000600000000003e00000000000000000000001e00000000037600000001abfa000000001f760000000003fe00000000000000000000000000000000000000000000000600000000000e00000000000000000000001c0000000000f20000000000000000000000000000000003fe000000000002000000000006000000000000000000000000000000007ffc00000000000000000000003e00000000007e0000000003fe00000000000000000000000000000001fffc00000000000000000000000000000000003e00000000000200000000000c)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 0x7e00000000000e0000000000fe0000000000fe00000000003e0000000000000000000000000000000000020000000000060000000000000000000000060000000000020000037ff7fe0000000000060000000007bc00000000003e00000000007e000000001dfe000000000ffe00000000002e0000000007de00000000000e0000000007fe0000000001f600000000000e000000000006000000000002000000000000000000001fbe0000000000000000000007fe0000000003fe000000003ffe00000000000000000000007a0000000000020000000000000000000007fe0000000001fe00000000000e0000000007de00000000000000000000000000000000000e000000000000000000000000000000007ffc00000000000000000000000200000000001c00000000000200000001f7fe00000000001e0000000ffffe00000000000000000000000200000000000000000000006800000000000600000000007e0000003ffdfe0000000000fc else 0x3600000000000600000000000000000000001600000000005e00000000000200000000007e00000000000e000000000000000000003f7e00000000007e000000001ffe00000000000000000000000000000000017e00000000001e00000000000200000000000e00000000000e00000001fff600000000001e00000000000200000000000200000000007e000000001ffe00000000003e00000000000200000000001e00000001e0000000000000000000003fddfe00000000000e00000000007c00000000003e00000000003c00000000001e0000000007de00000000001e0000000000fe00000000001e00000000000600000000000e000000000000000000007ffe00000000000e00000000000600000000003e00000000000200000000000e0000000000060000000003fe00000000000000000000007e00000000000600000000001e0000000000000000000007fe00000000000200000000000400000000003e00000000001c000000000006000000000006000000000002) else (if Nat.blt k 39 then 0x1e0000000000f600000000000000000000000a00000000000200000000000e0000000000060000000000000000000000060000000003fe00000000000000000000000000000000003e00000000003600000000000e00000000001e00000000000200000000000a00000000003e0000000000000000000000060000007fffde00000000000600000000000400000007fff600000000000600000000000e0000001ddffc00000000000000000000003e00000000001e000000017ffe00000000007c00000000000000000001dffe0000000000000000000000000000000000060000000000060000000000020000000005dc00000000000600000000000200000000000000000000000000000000001e0000000ffffe0000000000060000000000060000000001ee00000000001e0000000000060000000001fe000000000f000000000000000000000001fe00000000000600000000001e0000000000000000000000000000000000160000000000060000000001fe else 0x200000000000000000000007c000000000dfe00000000007e00000000000000000000000000000000007600000001fffe00000000000600000000000600000000003e00000000000e00000000003e00000000000e0000000000fc00000000000e0000000ffffe0000000000fe00000000000e000000000fde000000007f7e0000000000060000000003fe0000000000000000000001fe00000000000200000000000200000000000200000000007600000000000000000007ffa60000000000000000000000000000000003fe0000000000000000000003fe00000000000200000000000000000000000e0000000001fe0000000000020000000000000000000001f0000000007ffe00000000000600000003dfde000000000f9e00000000007e0000000000fe00000000001e00000000001c00000000001e000000007dfc00000000000000000000000e0000000000020000000007fc00000000000200000000001e00000000001c00000000007e00000000000000000000001e)))

private def rowBitsGroup5 (k : Nat) : Nat :=
  (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 0xe00000000000e0000000000fc00000000007e00000000001600000000003a0000000000000000000000040000000000fe0000000003fe0000000000fa0000000000000000000000760000000000000000000ffffe00000000000000000000000000000000000200000000000600000000000000000000007e000000000006000000000000000000000f0200000000017c0000000000000000000007f600000000000200000000000000000000000600000000000600000000007e00000000001e0000000000fe00000003fffe0000000000020000000000000000001f00ea00000001dfd600000000001e000000000006000000000006000000000000000000000376000000000ffe00000000001e00000000000e00000000003e00000000000000000000000000000000001e0000000037be00000000000e00000000000000000000003600000000001e00000000007e0000000001fe0000000000fe0000000037de00000000000e00000000000000000000000a else 0x1fe00000000001e00000000003e00000000000000000000001e000000000000000000000000000000000000000000001ffe0000000003f600000000000000000000000000000000000200000000000000000000000600000000000600000000003c000000003dfe00000000007e00000000000000000000000e00000000001e00000000000000000001fff600000000003600000000000400000000000c000000003f7e0000000000060000000000020000000003be0000000000fa00000000000e000000003fea00000000000400000000007e00000000000000000000000e00000000000000000000001e0000000000fe00000000001e000000000002000000003f3e00000000000200000000000000000000000000000007fbd600000000000200000000000000000003f00e0000000007fe00000000000000000000005c0000000000000000000001fc00000000000200000000000200000000003e0000000000060000000000000000000000fe0000000000020000000dffdc) else (if Nat.blt k 43 then 0xe0000000000020000000000000000000000020000000000000000000000000000000000000000000000fa000000000ffe00000000000200000000000000000000000200000000000000000000000600000000000600000000000e00000000003e00000000000400000000000200000000003e00000000000200000000000000000000002e000000007ffe00000000003e00000000003e00000000fffe00000000000000000000000e0000000000040000000001fe00000000ff6e0000000000fe00000003fffe00000000000200000000000600000000000000000000000600000000000600000000000000000000000200000000000000000000f1fe00000000000c00000000077c00000007dffc00000000000e00000000003e0000000000760000000000060000000000020000000000000000000000020000000000020000000000fe00000000000000000000000000000000000e00000000001e00000000fffe0000000003fc0000000007fe000000000002000000000000 else 0x1e00000000000200000000000000000000000000000000003600000000003600000000000200000000007e00000000007e0000000000fe00000000000000000000001e0000000000fe00000000003e00000000000200000003d7fe000000003ffc000000001ffe00000000f87e0000000003fe000000001ffe0000000000020000000000fe00000000000000000000001e0000000000000000000007de0000000001d6000000000000000000000002000000bfffbe00000000000e00000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000000001e00000000001e00000000000200000000000200000000000600000000000e00000000007600000000001e00000000007e0000000000000000000000dc000000000006000000000000000000000f9e0000000001f600000000000600000000fff600000000000000000000001e000000000ffe000000000006000000000006)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 0x7c00000000000600000000000200000000001e0000000000060000000000020000000000fe00000000002e00000000001e00000000000600000000000000000000001e0000000000fe00000000000200000000000200000000000000000000001e0000ff7ffffe00000000000000000000000600000000007e0000000005fe00000000000200000000000200000000000000000000000000000000000e000000000006000000000000000000003fbc00000000000e00000000001e0000000007fe0000000000f800000000003600000000000e00000000000c00000000003e0000000000fe0000000000020000000001fe00000000000e00000000000000000000007e00000000000000000000000000000003cffe0000000000020000000001fe000001fff75e0000000001e0000000003ff400000000000000000000000000000000000200000000000600000000000000000000000600000000000600000000000600000000003e00000000000200000000000600000000007e else 0x7e00000000fffe00000000001a0000000000be0000000003f600000000000e00000000007a00000000000e00000000000a000000007bfe00000000000000000000000200000000003c00000000000000000000001e0000000001f60000000000000000000000000000000000000000000000020000000000f6000000000002000007dffffc0000000000000000000000000000000000020000000000060000000000000000000000000000000000000000000000000000000000020000007c007e00000000001e00000000000000000000000e0000000000000000000000020000000000000000000000000000000000000000000001fe00000000000e00000003fffe0000000001fe0000000000020000000001fe00000000000600000000000000000000003e00000000003e00000000000e0000000000de000000001dfc0000000003fe0000000003fc0000000000000000000007fe000000003ffa0000000000000000000000020000000003fe00000000007c00000000000e) else (if Nat.blt k 47 then 0x2000000003ffe00000000000200007ffff7fe00000000000000000000000000000000003e00000000000200000000007e000000000002000000003fde00000000000000000000000600000000001e00000000000000000000000e00000000000000000000000000000000000000000000000a0000000000000000003ffff60000000000000000000000de00000000000000000000000600000000000000000000000600000000007e00000003fdfe00000000000e00000000001e0000000000fe00000000000600000000003e0000000001fe00000000007e00000000000000000000000600000000000000000000000600000000000e00000000000000000000000000000000000200000000000e0000000000000000000007fe0000000000020000001ff7fe000000001f7e00000000003a00000000000000000000fb6600000000005a00000000003e00000000000600000000000000000000000000000000000000000000001e000000000036 else 0x200000000001e00000000000600000000000c0000000000fe00000003f7f6000000000000000000007ffe0000000000fe00000000000200000000007e00000000000000000000000400000000000200000000000000000000001e00000000000200000000000600000000000200000000000000000000007e00000000000600000000000000000000000c000000000dce00000000000600000000007e00000000007e00000000000000000001ddfc00000000003e00000000000000000000000600000000003c00000000000200000000003e00000000002e00000000000e00000000003c00000000000000000000017600000000000600000000000e0000000007dc00000000001e00000000000000000000003e00000000000e00000000000000000000003e0000000001dc0000000003e0000000003ffe000000000000000000001ed400000000000600000000000e00000000000200000000000000000000003c0000000000060000000000000000000000dc000000007f7e)))

private def rowBitsGroup6 (k : Nat) : Nat :=
  (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 0x6c6e0000000000000000000000fe00000000000e00000000001c00000000001e00000000000000000003ff5e00000000000000000000007e0000000000000000000003fe00000000001e00000000000200000000000200000000003c0000000000fe00000000000e0000000007c00000000000fe00000000000000000000000000000000000000000000000600000000000200000000001c00000000001e00000000003e0000000001fe00000000007e00000000003e00000000000000000000000e0000000003fe0000000000000000000007fe00000000003e00000000000e0000000001fc00000001ffde00000000003e00000000000c00000000000000000000000000000000000600000000007600000000000000000000005e00000000000200000000007a0000000000f60000000007ee00000000000000000000000000000000000000000000000e00000000000000000000000e000000000002000000001ffe000000000002000000000006000000000000000000003ff6 else 0x3c0000000003fe00000000005c00000000007e0000000000020000000000040000000000000000000df7f40000000fffde00000000003600000000000e00000000000200000000000600000000000e00000000000600000000000e00000000000e0000000000fc00000000000000000000000600000000000000000000007a00000000003e000000007e7e00000000000600000000000000000000003e0000000000060000000000000000000000000000000000020000000000fe00000000001e00000000000200000000000000000000000e00000000035c00000000000000000000003e000000000000000000000000000000000000000000000002000000001f9e0000000000000000000000000000000000fe00000000000600000000000600000000007a0000000001d40000000000fe0000000f81fe00000000006e00000f7ffddc00000000001800000000000200000000000600000003ffd600000000000000000000000200000000001e000000000000) else (if Nat.blt k 51 then 0xff3fe00000000000000000000007e00000000000200000000000200000000000e00000000001e00000000000000000000003e00000000000600000000001600000000000e00000000003600000000000600000000000000000000001e000000000006000000000000000000000004000000000eee00000000000e00000000001e00000000000e00000000077e00000000001e00000000000000000000001e00000001d7fe0000000001f600000000fffe00000000000600000000003c0000000000fe00000000003e00000000000e0000000787fe00000000000a00000000003e00000000000000000000001e00000000000000000000000e00000000000e00000000001e000000001dfc00000000000600000000001e00000001babe0000000000020000000000020000000000020000000000060000000000be0000000000020000000000fe00000000000e000000003d7e00000000001e00000000017e00000000005e0000000001fe00000001f7fe else 0xfe00000000001e000000002fee00000000001e00000000000a00000000000600000000000200000000000200000000000000000000000e000000000002000000000002000000000006000000000ffe00000000001e0000000000000000000000040000000007760000000003f60000000000020000000000f400000000003e00000000000200000000001e00000000000000000000000e00000000000e00000000001e00000000000000000001f5fc000000005f5400000000fffe0000000007fc00000000000000000000000200000000003e00000000003e00000000007e00000000000000000000001e00000000007c000000003f7e00000000000e00000000003a00000000003e0000000003c00000000003f200000000007600000000000600000000000000000000003e000000000ffe0000000000000000007f7ff600000003fffe00000000001e0000000000000000000003de00000000007e0000000007fe0000000000000000000000000000000003be00000000003e)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 0x400000000000000000000005e0000000000000000000000fe00000000000000000000001a00000000007e00000000000000000000000200000000000200000000000200000000000000000000007e00000000003e00000000000200000000000000000000000000000000007e00000000003c0000000000000000000003f600000000000000000000007600000000000000000000000e000000000ffe00000000007a000000000002000000007dfe00000000003600000000001e00000000000000000000000600000000000600000000001a0000000003be00000000003e00000000000e00000000000000000000000e0000000003fe000000fffffe0000000000fe00000000000000000000000000000000005e00000000000200000000077e0000000000000000000000060000000000040000000000060000000007fe000000000ffe000000000000000000001fb600000000000c0000000001e000000000000000000000000600000000007e00000000000000000006fffe else 0xc00000000000000000000000200000000000e000000007f5a00000000003e00000000000000000000000e00000000000a00000000000200000000000000000000000200000000000200000000000000000000000000000000000000000007fffa00000055fd5e0000000000000000000000000000000000020000000003fe00000000003e00000000003e000000007ffe00000000000000000000000000000000000200000000000000000000000000000000001e000000000000000000000000000000000000000000001ffe00000000000200000000003e00000000000600000000000000000000000400000000000600000000001e0000000000000000000000560000000002fe00000000007e000000000000000000000006000000000bfe0000000000060000000000060000000007fe00000000000200000000000e000000001bfa00000000000000000000003c0000000007fc00000000007e0000000000020000000000060000000000060000000000000000000000fc) else (if Nat.blt k 55 then 0x7e00000000003e00000000000200000000000000000000000000000000000e00000000000000000000000000000000000200000000000000000000000600000000000000000000007e0000000000d60000000000000000000000fe00000000000000000000000200000000000000000000000000000000001e00000000000e000000000006000000000006000000000002000000007ffe000000000000000000001ffe00000000001e00000000000600000000000600000000007e000000000000000000000002000000000000000000000004000000000eee00000000000e00000000000600000007fddc00000000000000000000001e00000000000e00000000000000000000003e0000000000360000000000de0000000000000000000000760000000000000000000000020000000000020000000000000000000000000000000001f600000000000000000000000e00000000003e00000000000000000000007e000000000006000000000dfc00000000007e000000000076 else 0x600000000000200000000000200000000000600000000035c000000000004000000001ffe00000000000600000000000000000000000200000000000000000000003e00000000000600000000000e00000000000000000000000e00000000003c000000007fe60000000000fe0000003fff7e000000000000000000003bee00000000000600000000000000000000000600000000000e00000000001e00000000001e00000000000000000000003e0000000000060000000000020000007ffffc00000000000000000000000200000000007e0000000000fe0000000003de00000000001e00000000000e0000000000fe0000000000020000000000fe00000000003e0000000003f60000003fffbe00000000001e0000000000020000000000160000000000fe0000000000fc00000000003e00000000001e0000000001f60000003ffffe0000000000020000000001be00000000001e00000000001e0000000003fe00000000000200000000007e00000000000000000000000e)))

private def rowBitsGroup7 (k : Nat) : Nat :=
  (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 0x1afa00000000007e000000003ff600000000000200000000000200000000000000000000000000000000001e00000000000e00000000000200000000000600000000000600000000001e00000000001e0000000000000000000001d60000000000000000000077e600000000077e0000000000060000000001fe00000000000200000000000200000000001e00000000000e00000000001c00000000000600000000000e00000000017e00000000005e000000000006000000001ff000000000000600000000000000000000003e0000000007fc000000000fee0000000001fe0000000001760000000000020000000005fe0000000003fe0000000000000000000000000000000007fe00000000000200000000001e000000000002000000000000000000000006000000000000000000003ffe0000000000060000007fff7e0000000000000000000000000000000000020000000007fc0000000000020000000001fe0000000003fa00000000000e000000000000000000000002 else 0x1e00003fffff5c00000000007c00000000000200000000000600000000007e00000000007a00000000000a00000000001e000000000000000000000006000000000fbe00000000001c00000000001e00000000000600000000001e000000000ffc0000000000060000000007ee00000000000600000000000000000000017e000000003ffe00000000000000000000f7de0000000000000000000000fe000000fffffe0000000000000000000000060000000000000000000007fe00000000001c0000000001fa00000000001e00000000000600000000ffde00000000000600000000001600000000017e00000000000000000000000000000000000e00000000000e00000000001e00000000000200000000007e000000000076000000000002000000003f7e000000000000000000000f7e0000000000000000000007fe0000000000fe00000000007c00000000000000000000fffc00000000000e0000000003ce00000000007e00000000000000000000007e00000000000a) else (if Nat.blt k 59 then 0x7e00000000000e00000000000000000000000600000000001e0000000000000000000000000000000000020000000000000000001ffffe0000001ffffe0000000000360000000003be00000000007e000000000000000000001fde0000000007fe00000000003e00000000000000000001fdfc000000001fba0000000007fe00000000000000000000000200000000000000000000000600000000000200000000000000000000000000000000000000000000001e0000000000020000000000000000000000020000007ffffe00000000000000000000000600000000000600000000001e00000000000000000000000200000000000600000000001e0000000f7ff6000000007ffe0000000000fe00000000006e0000001f9ff600000000001c00000000000e00000000000600000000000600000000001e0000000000060000000007fe000000007dfe0000000000060000000000020000000000000000000001fe00000000000600000000007e0000000000020000000007c4 else 0x1fe00000000002a00000000000600000000000000000000ff7e00000000000000000000000e00000000000e00000000000000000000007c0000000000060000000000060000005ffdfe0000000000060000000000000000000000060000000003fe0000000000020000000007fc0000000001d600000000000e000000000006000000000004000000000006000000000006000000000ff600000000000e0000000fffdc0000000006fe0000000000020000000006fe00000000000000000000005e0000000000fe00000000007600000000000200000000000e00000000001e00000000001e0000000000fc0000000000020000000000fe000000000006000000000fde000000000000000000003dfe00000000000200000000000600000000001e00000000000600000000003e0000000001fe00000017ffde0000000000020000000000060000000001fe00000000fffe00000000077e0000007ffffe0000000003fe000000000000000000000000000000000002)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 0x7800000000003e0000000000fe00000000000200000000000e00000000000600000000000a00000000001e00000000035000000000001c00000000007c0000000000000000000007de00000000000e00000000000400000000000000000000001e000000000000000000001df600000000000e00000000000200000000003e0000000000de00000000000e0000000000fe000000000f7e0000000000000000000000340000000000000000000000de0000000000de0000000000060000000000000000000003fe00000000000e00000000000000000000003e00000000000600000000000600000000003e00000000001e000000057fec0000000000000000003fffde00000000000e00000000375c00000000000000000000000000000000171e000000000ffe0000000000000000000000000000000000060000000001fe0000000000dc00000000001e000000007ffe00000000000e00000000000e0000000000000000000000fe000000001ffe000000000002000000001f7e else 0x1e00000000000000000000000e000000000000000000000ffe000000000006000000000efe00000000000000000000007a00000000003600000000000600000000075e00000000000000000000000200000000000e0000000000160000000003fe0000000000760000000003fe00000000000600000000000200000000000600000000003e0000000007f400000000007400000000000200000000000000000000000000000000000200000000000c00000000000200000000000600000000007e00000000000200000000003e00000000001e000001dff7fe00000000000e0000000000000000000003ea000000007bfa000000000012000000000f7e000000000ff6000000000ff600000000001e000000000ff60000000003fe00000000000000000000000200000000001e00000000007c00000000000e00000000000e00000000000600000000003e00000000000000000000000600000000000000000000007e000000000002000000000004000000000002000000000000) else (if Nat.blt k 63 then 0x60000001ddfdc00000000001e00000000000200000000000200000000001e00000000007e00000000f0000000000000be00000000000000000000007c000000007dfc000000000006000000007ffe00000000003e00000000000200000000001c00000000001e000000000002000000000000000000001f7e0000000000160000000000000000000000000000000000000000000000060000000000fe00000000000e000000000000000000f01dfe000000000006000000000002000000001ffe00000000000e0000000000020000000007f60000000000000000000001fe000000000006000000000076000000000000000000000000000000000002000000000ffe00000000000600000000001e000000000ffe0000000000020000000000000000000000020000000000fe00000000000600000000000200000000003e00000000000000000000077600000000fff600000000000200000000000400000000000a00000000003e0000000017fc00000000001e0000000001fe else 0x1e00000001bfee00000000000200000000007e000000001ffe00000000000e0000000000fe00000000003e00000000001e00000000ffd60000000000060000000001fe0000000000de0000000000020000000000ba0000000000000000000000fe0000000000000000000000fe00000000000000000000000000000000000200000000003e0000000000d600000000007e00000000000600000000000200000000000200000000000000000000001e0000000001fa000000001f7e000000003ffe00000000000000000000000000000000000000000000000400000000000000000000000000000000000200000000000e00000000000600000000000e00000000000e00000000000000000000003e000000000034000000000002000000000004000000000000000000000000000000003fde00000000003e0000000000060000000017f600000000000e0000000001de00000000000000000000000e00000000000000000000001e00000000005600000000000000000000001e)))

private def rowBitsGroup8 (k : Nat) : Nat :=
  (if Nat.blt k 67 then (if Nat.blt k 65 then 0x200000000000200000000000000000000000000000000ff7e00000000000000000000001e000000007ffe00000000000600000000000000000000007e00000000fffe0000000001f60000000001b800000000003e0000000003fe000000000ffe00000000000200000003fffe00000000017c000000001fbe00000007fffe0000000000fe0000000000060000000000000000000000fe00000000000e000000005ffe0000000000000000000000000000000000f6000000f9fffc00000000002a00000000007e0000000000060000000000060000000000020000000003760000000000020000000001fe00000000000200000000003e000000007ffe00000000000000000000003e00000000003e00000000000000000000007e000001dfeff40000000001fe00000000000600000000000000000000001e00000000fffe00000000000a00000000000000000000000600000000000400000000007e00000000000600000000007e0000000000020000000007aa000000000006 else (if Nat.blt k 66 then 0x7e000000000000000000000ffe00000000000600000000000e0000000000fa0000000000000000000003fa0000000000000000000000020000000000fc0000000000000000000000000000000000060000000fefee00000000000400000000007a00000000017c00000000000400000000000e00000000000600000000001e0000000000fe00000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000001e0000000000000000000005dc00000000000000000000ffde00000000003e0000000000000000000001fe00000000000200000000007e00000000000200000000000000000000000400000000003e00000000000000000000000200000003fffe00000000000200000000003e0000000000000000000000780000000001fe0000000001e000000000000200000000003e00000000000600000000007e0000000000000000000000fe00000000000200000000003600000000000e00000000ff7c else 0x3e000000000078000000000ffe0000000000000000000001f600000000003e00000000000400000000000000000000001e00000003ffbe00000000000000000000000000000000000200000000000000000000007e00000000000000000000000200000003fffe0000000000fe00000000000600001ffffffe00000000000200000000000600000000007e00000000000e00000000000000000000001e00000000000e00000000007e00000001dffe0000000000020000000000fe00000000000200000000000000000000000000000000003e00000000000200000001ffdc0000000000000000000000020000000000f00000000000de0000000000060000000007c00000000000060000000000060000000003fa000000007c0e0000000000000000000000000000000000000000000000000000000000000000000000060000000003fe00000000000000000000000000000001f3fe0000000000000000000000000000000007fe000000000006000000007ffe)) else (if Nat.blt k 69 then (if Nat.blt k 68 then 0xc0000000000000000000000000000000000020000000000060000000000000000007ff7fe000000001af80000001ffbfa00000000003c000000000002000000000000000000003ffe00000000002e0000000007fe00000017ff5e00000000001e00000000003e0000000000000000000000ee00000000000200000000000000007c17f7de000000001ffe00000000f7fc00000000000200000000000600000000000600000000003e00000000007e0000007ffffe00000000000e00000000007e00000000007e000000000ffe0000000077fe00000000000e0000000000000000001dfffe00000000000000000000000600000000000e00000000001e0000000001fc00000000000600000000000200000000000600000000007c0000000003fe00000000000600000000003e00000000001e00000000001e00000000001e000000f001fe00000000000400000000001e00000000001e00000000000000000000001e0000000000fe0000000000000000000001fe else 0x200000000000200000000000000000000000000000000000000000000077e00000000000000000000000000000000003e00000000007e000000000006000000000ffe00000000000400000000000000000000007e00000000000200000000007e00000007fffe00000000007c0000000000000000000003ce00000000007600000000001e000000001f7e0000000001fe00000000000000000000000000000000000000000000000000000000003e00000000001e00000000000000000000001e00000000000600000000000000000000fffe00000000001e00000000001e00000000003e00000000000000000000003c00000000000200000000000000000000001e00000000000e00000000000200000000000e00000000001c0000000000020000000000000000000000020000000000060000000000fe0000000007fa00000000000000000000000200000000003600000003fffc000000000fde0000000003d600000000000000000000000000000000000e000000000006) else (if Nat.blt k 70 then 0x60000000000000000000001fc0000000003f600000000000e00000000000c00000000000e00000000000000000000000600000000007c00000000001e00000000000600000000001e00000000fff600000000001e00000000005400000000001c000000000000000000001fbe00000000007e0000000001fe000000000000000000000000000000000000000000001ffe0000000000d600000000001e00000000000c000000000000000000000000000000000000000000000002000000000006000000001ffe00000000001600000000000000000000000200000001feba0000000000020000000000000000000001fe0000000000020000000000fc00000000000000000001ddf6000000000ff600000000003e00000000000e00000000001c000007f7ff7e00000000000e0000000000f600000000000000000000000000000000000200000000000200000000000200000000000200000000000e00000000000600000000000200000000000200000000037c else 0)))

def rowBits (i : Nat) : Nat :=
  let k := i / 64
  (((if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then rowBitsGroup0 k else rowBitsGroup1 k) else (if Nat.blt k 24 then rowBitsGroup2 k else rowBitsGroup3 k)) else (if Nat.blt k 48 then (if Nat.blt k 40 then rowBitsGroup4 k else rowBitsGroup5 k) else (if Nat.blt k 56 then rowBitsGroup6 k else (if Nat.blt k 64 then rowBitsGroup7 k else rowBitsGroup8 k))))) >>> (48 * (i % 64))) % 281474976710656

def rowIndex (w : Nat) : Nat :=
  (w % 4481 + (1 + w / 4481 % 4480) * sieveSalt (w % 877)) % 4481

def blockedBits (w : Nat) : Nat :=
  let k := rowIndex w
  if rowKey k == w then rowBits k else 0

end ThreeFifth

namespace ThreeFifth

private def rowOffsetGroup0 (k : Nat) : Nat :=
  (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 0x3e607b80f581e003be06f80d981ab0340067c0cd0197032c06400c8017202a60548097812d025a04b409601260240048008f011c0224041c080810101fc03f807f00f2019e032c06380c4018802a4051809e013a0268048008d01180228040005f007200d401980330060009c0130023000e001c0000000 else 0x5ec0bd817982f105d20ba016f82df05b40b5816a02d405a20b4415f82be056e0a5814a028905040a0413e027a04de09bc135826b04c8098412f825604a80950129825304a40944128025004a0092c1250248048e09141228242048408f810f821d043a086810c021204220830104820703ee07dc0fa81f4) else (if Nat.blt k 3 then 0x85c1094211840f08181008201040007ee0f941f203e207bc0f781e903d2079e0f3c1e683cc07960f041e083bc07720ee41dc03af07540e901d003a0073e0e641ca039307220e401c7037c06f60dec1bd037706e40dc41b8836d06c20d6819b032f065e0cac193831a06340c6818c031806260c3817d82fa else 0xa7614e829c052f0a5c14b8296852a0a5014a029385150a26144028805100a0413f427e84fd09ea137426d84db09b4133026584c40988130825e84bb097412b825704ae0942127c24f049d0938126424904890906120423f047b08ee11c4237046e08dc11b0235846308c411742298451089e11202240430)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 0xd0219d8332065b0c98192831f063a0c7018d031a06300c6018b8317062c0c58188c31186210c3c1860309060d0c1218002fd05fa0be217b42ee05d70b9c17282e485bd0b76168c2cc85920b1c162c2c185830b0015fc2bf05790ae415c82b905710adc15b82b385650aca15882af855c0aa615242a40544 else 0xf541e5c3bd077a0eec1dcc3b887500e8a1d143a207440e701cc4398872f0e541c8438c87190e321c58388870c0e021bf037e06fa0df21be437a06e70dcc1b9837306e50dc21b7036e06d60da41b3036306c60d861b0035f86b60d681acc35786ab0d4e1a9435286a40d341a64349868e0d141a203428681) else (if Nat.blt k 7 then 0x1206240c47d88ed11d8236846c08d8118a230846088c1117822f045e08b51158227044e089211242240446088310fe21fc43d887810e62180428885110a2213c4250846108021004198833106020a0414081f103220444070805100a201440187fb0fec1fc43f887e60fca1f843f007e00fc01f3c3d987ab else 0x1436286450c0a18141228245020a0013f427e84f909ed13d0279c4f109e013c027744eb09d1139e27384e409c3138426cc4d709ae1348268c4d189a0133c26744ce099a132c26584c9898d130c25dc4b8896a12d025844b0896112b625644ab895612a02510497892f125a24b04928925123424504890907)))

private def rowOffsetGroup1 (k : Nat) : Nat :=
  (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 0x16fe2dbc5b70b6c16ce2d945b20b6416c82d7c5ae8b50169c2d0059f0b2b16222c385860b0916122c205828b0115e82b945710adb15a62b1055e8abb156e2ad05548aa8154e2a8054f0a9e153a2a7054c8a9815262a245380a5914ae295452a8a501492290051f8a31146028a05138a231446288050f8a1e else 0x197032b86530ca41948328064f0c9c1938327064d0c9118fe31f463d0c6918c6316462b8c50189c313061e0c37186630bc6100c20183a306860c0c0b181630005ff0bfb17ec2fd85fb0bf317e42fc45f78bee17ce2f885f10be217c02f7c5ef0bdb17b02f4c5e90bce17742edc5db0bb517402e645cb0b81) else (if Nat.blt k 11 then 0x1b3a36686cc8d971b0c36006be0d761ae435b86b50d6a1acc35946b00d5c1ab435506a80d501a9c34fc69b8d361a6c34cc6998d2f1a5e34906918d231a4634886910d221a3c347468e8d191a32346468c8d0c1a14341067e0cf019da338c6708cdf19b6336866d0cda19ae33546670ccc199833306630cc5 else 0x1dae3b447680ec41d863af075e0eb81d6e3adc7590eb21d623ac47498e821cee39d47398e721cd839b07360e681cca397072d8e571cac39487290e471c8c390471d8e301c5038987100e1f1c3e386870a0e101c1c38287020dfd1bcc37886f08de11bc2375c6e98dd01b8437046db8db71b6a36cc6d58da9)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 0x2050409c81110212042406c809900f1ff03fe07f90ff21fe43fc47f28fdd1fa83f507ea0fcd1f923f247e40fc71f703e807cd0f951f243e3c7c60f7a1ee43db47b30f611ebe3d447a88f501e8e3d0c7a18f331e663cbc7920f201e3a3c6078b0f121e223c407878f0e1e1c3be877c0eef1dde3bb87748ee3 else 0x228e450c8a11142227644e8898112e2252449c89311252242446488c110c220c441087f90f521e443b487590e821c4438886590ca218a430886010bc216a42c485410a821504294851109f213c427884e9097210e42188429085210241e8838906e20ca418482e105520aa41248229044207240d0817902a) else (if Nat.blt k 15 then 0x25384a6c94d1298252c4a509491290251c4a3493e926424c8496892d125a2488490c921923f247e48ec918122a24524898912921a24344854908120b2412481c8fa91ef23dc47608e811cf239847008dc11a8233846588cb1194231646248c4118822f045e08b4116622c445888af915c22b645688ab914f else 0x279a4f289e293c127824efc9df93bf277c4ee09db13b227644eac9d4939e27384e709ca939227244e349c69389270e4df49be937926f04dd09b0935b26a84d089a0133e26784cec99a133426604c7898d131926324c5898a131326064c0897d12fa25f04bc897112e125ba4b6096612bd256e4ab895712a6)))

private def rowOffsetGroup2 (k : Nat) : Nat :=
  (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 0x29e6539ca7314e429c45380a6e14db29b6536ca6d94d929b25360a6a14d329a65344a6894cf299a5330a6494c8297452e8a5b14b3296252aca50149b29285250a48148d290a520ca3f147a28ce519ca33946328b250f8a1d1438285e50bca1714292848508ca0f940b281450249fd13fa27d84fa89f093ce else 0x2cf05978b2f16572cae5938b27164c2c8858d8b19962b2c5658a8b1296252c445888b0c16112c0e581cb0195fd2bce5790aed95c92b7456e0ad715a32b42567cac915902b0a55ecabd157a2af255d8aba956d2ad25578aae955a2aa8552caa395432a845504a9a15332a525488a8a150b2a065408a8094f4) else (if Nat.blt k 19 then 0x2ea05d40ba7174e2e8e5ce0b9a17332e665cb0b9397272e4e5c7cb8d971b2e365c6cb8d97112e205c1cb8217032e005becb7516ea2dcc5b7cb6e16d82dac5b4cb6996cd2d985b20b6416c72d805af0b5d16b82d6e5aacb5516a82d505aa0b4f96992d305a3cb47968f2d1c5a28b4516882cfc59ecb3d1678 else 0x307c60e8c19182c305660acc10181a30326064c0c980c30186028c05180a30146020c0317f12fd45f90bf217e02fb45f60bec17d72fa65f4cbe897d12f9a5f2cbe417c72f7a5edcbdb17ae2f5c5e9cbd3179a2f325e5cbcb97972f245e1cbc0977b2ede5dbcbb617682ed05da0bb397662ebe5d7cbae1750)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 0x32aa6554caa994b328c64f0c9d192f325e6498c921922323a646cc8c9912321e643cc87990e321c6434c859905320a640cc7c98f931f263d4c7498e431c66354c6998cb31946318c6318c6318662b0c5518a431486290c4f189e31326248c439887310c620cc40988130d6619cc30985930a8611cc21183e else 0x34466888d0c1a0c340267e8cf799e733c26778ced19d733ae6748ce899ce339c6734ce599c1337c66f0cde19bb337666eccd699ad335a66b0cd599a93350668ccd0999c33386664ccb99963314660ccc11982330065d8cbb196f32de65bccb7996932ce659ccb3996632c8657ccae995a32b06560cac1955) else (if Nat.blt k 23 then 0x36926cc0d981b2c36586ca4d919b18361c6c24d841b0836046be0d7c1af535dc6b90d721adf35be6b48d689ad1359c6ae8d5c1ab6355e6aa8d531aa435306a48d489a8b35166a1cd429a7f34f869e0d3a9a7334e469c0d371a6334ae6944d289a4c34946900d201a3f347e68f8d1f1a37346868d0d199a27 else 0x39047204e409c7638e471b8e371c6c38d271a4e311c62389c7100e1e1c36386270b4e161c26384a7080e0e9c19380e701ce031c0338006ffcdff9bfd37f06fd4df79bef37d26f98df11bcf375a6eb0dd29ba2373e6e58dc51b8636fc6df4db91b6e36d66da8db31b6636c66d8cdaa1b5436a46d40da81b4d)))

private def rowOffsetGroup3 (k : Nat) : Nat :=
  (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 0x3b2a7648ec51d883b0c75f8ebe9d7d3afa75d8ebb1d743aca7588eaf9d5f3aa87534ea61d4b3a7e74f8e9e9d3c3a7874e8e9a9d2d3a527464e869d0b3a1673f4e7d9cfa39f473cce799ced39d47390e6d1cd839a47344e679ccf398a7310e5f9cbf397c72f0e5c1cac395872ace539ca239447258e491c87 else 0x3d6c7ad4f5a9eb03d5a7ab4f541ea73d467a88f509e9f3d3c7a64f4a1e913d1a7a2cf439e7e3cea79ccf391e6e3cda79b4f369e6d3cca7994f329e613cbe7970f269e493c9078fcf191e303c5e7894f0c9e123c1677fcefe1dfc3bea778cef19dd93ba27734ee61dcc3b9276fcedd9db63b6476c8ed39da7) else (if Nat.blt k 27 then 0x3ff87fe0ff89fec3fce7f7cfec9fd73faa7f54fe61fc33f807f00fe01fba3f707ed4fd99f9f3f2e7e38fc59f853f087e04fbf1f793eee7d9cfb19f623ebe7d7cfaf9f5e3eb87d68fab1f533ea27d3cfa71f483e867cfcf9c9f383e667cbcf979f2a3e3a7c74f8a9f133e267be0f739edf3db87b58f621eb7 else 0x419a8335066a0cd4196832d06120c0417682ed05aa0af415e82a9054a0a94140828105020a04140827904ea08b4112821d042208340fe81fd03fa07840ea81c9039206f40de818502c205640ac815502a20504096812d02520434086810d0202040407c80e5015a0284044805900aa011401c8039004a007)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 0x43d687a10f421e843d087a10f421e843ce879d0f3a1e043bc873d0e621c84386870d0e121c2436a86d10d621ac435086590cb2196432686490c7218e431c85ed0bda17b42f085ad0b3215942aa853d0a3a1454288851109da1204236841d082210041f083e107c20ec41d883b106fa0df41bc836d06da0d2 else 0x45ca8b7116e22db459c8b2d16222bd45748add15a22ad45568a8d151a29f453e8a6914d229245248a2d141227e44f689e5133a26644a489311252245448a89151222244448288fd11da23b447288c9116a22d443e887d10ba2164424883d106a20c44128821101a203440287fd0fc21f643e887b90f6a1ed) else (if Nat.blt k 31 then 0x4808900520023f847ee8fdd1f923eb47d68fad1ef23de47b88f691eca3d947a28efd1da23b3475e8ebd1d623a547448e491c7238947048e091bc237046ce8d6d1ada35746ae8d5d1aa235246928d051a0a341467c8cbd197232546468c7d18e231c46368c6d18ca31246248c41188230d46148c21182a2ef else 0x49f493d9279a4e849c8938d271a4df49be937d26fa4df49bc937526ca4d849aa932d265a4ca49929321262a4bd497a92f125da4b5496892d1259a4b1493e924d2482486490691ed23c247848e691cd239a46f48d8919d233a46748ce9145227a44f4898911d2212439486490a52142428483c90252032405)))

private def rowOffsetGroup4 (k : Nat) : Nat :=
  (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 0x4c1498192ff25fd4bfa97ed2fca5f94bf097dd2f7a5ef4bd697ad2f225d74baa97312e425c84b8497092e125b44b6896bd2d525a94b3a96452c8a58e4b1a96352c6a5824b0496092c125814afa95cd2b7256e4adc95b92b225634aaa953d2a7a54e4a8a94f129c25364a6a94b529625254a3e9451288250e else 0x4e849cfd39ca7394e709cd539aa7314e3a9c3137d26fa4df29be537b26f04dd69ba5373a6e44dc09b4936326ba4d629aad354a6a94d4e9a9135226964d1e9a3d34226814cfa99e933a266d4cce993d327264e4c9a992d32526494c929915321a63c4c5e98bd317262d4c58988930aa6134c26983d306a60b) else (if Nat.blt k 35 then 0x5082a0e1416282c504ea09d41228215038a07140e28165018a02d40228015002a0053fca7f94fec9fd13fa27e34fa89f453e827cf4f989f013dfa7b04f5a9eb53d5a7a44f489e8d3cfa79b4f349e653cca78e4f1c9e013c0277f4efe9df93bba76c4ed29d793ab27534ea69d3d3a7274e4e969d193a32744 else 0x528aa5114a1a93e527aa4e949ca92a524ca48548b29135218a3fd47e28f851eea3dd477a8ef51dea3ad47528e751c8a38946aa8ca5190a30d461a8bf5170a2b145128995132a26544ca8975128a251448a88c5118a231441a8825100a201440287350e6a1b9434285f50bea17d428285050a0a12d4252848)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 0x550eaa1d540aa7e54eea9c1535aa6b54d6a9a95342a6854cca9955272a4c5488a8fd51caa2e5446a87d50b2a135412a8094ffa9fd53f8a7f14f8a9f153cea7794e8a9d15398a72d4e5a9c15372a6d94d6a9ad535aa6a94d529aa533aa6754ce29995330a6254c2a97252e4a5c54b8a96e52d8a5994a9294c else 0x5722ae3d5c7ab8c570eae195c02b7d56faadc55b5ab5f56bead7d5ac2b5456a6ad415a6ab3e5674ace559c2b32564cac855902b1c5630ac61582ab0255faabe157a2af055ceab8d56e2ad855acab4d569aac55584ab0155daaba556eaad55562aac554caa915502aa0552caa5554a2a8f5518aa295442a87) else (if Nat.blt k 39 then 0x592ab245645ac8b5912b221642ac835906b20563c2c7858f0b1cd637ac6c58d0b19d632ac6058c0b179624ac47588cb0d5619ac30583eb07d60d2c16580eb0096012bf357e6afcd5f8abef57dcaf9d5f2abe457c8af915f02bcd5796af255e12bbe5778aed15d82bb05750ae995d12ba25744ae7d5ceab95 else 0x5b92b7256e22dba5b68b6d16da2daf5b3eb6756cdad965b26b6396c5ad855b04b5bd6b42d655ab6b5396a62d435a86b4ed69d2d395a70b4cd699ad245a48b49168dad1b5a24b445688ad0e5a0cb415682ad0059e4b3c1670acd859a4b32d663acc45980b2d165a2cb15960b29d6532ca2593eb26564cac95)))

private def rowOffsetGroup5 (k : Nat) : Nat :=
  (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 0x5daabb49767aec95d86bb0175e2ebc5d76bad1755aea55d4aba817502e8d5d1aba357462e8a5d14ba117412e825cfab9dd73bae6e5cdab9b5735ae695cc6b97d72c2e475c8cb91971e2e2f5c56b8a5713ae275c40b855708ae0e5c12b825704ae055bf4b7dd6fbadf35bdeb7a56f0adda5b9eb7316e62dca else 0x5f9cbf297e2afc55f82bf057e0afc15f6abeb57d6afad5f58beb17d52fa85f48be617c92f925f1ebe2d7c5af7c5ef0bddd7baaf695ecebd997af2f585eaabd297a4af435e86bd017a02f3c5e6abcc57982f255e48bc917922f155e28bc51785af015e02bbf577eaef65deabbd1777aeed5ddabb99772aed5) else (if Nat.blt k 43 then 0x6196c32986530c96192c325864b0c36170c2dd85bb0b6616cc2d185930af6154c2a585430a36144c28984f30906116c21983bb07760e8c1cd835b05e60aec119822b0436086c10581fb03f607cc0f981930306050c06180ab0106016c0258043008600ec0197ffafff5ffebff17fc2fe95fc2bf5d7eb2fd6 else 0x63c0c7718edb1db63b6c75d8e9b1d26398c7198dfb1bf6376c6d18d7b1ae633ec64d8c3b17c62e6c59d8b3315f62bec56d8adb1526298c5318a5b1366266c4b5896b12d625ac4b5896b12d625ac499891311e623ac47188d31176224c43988431086206c405880b0f861e2c3bd870b0e161bac34986830ce)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 0x65bacb6d96d32d665a8cb4d96632c86588cb0996132be656ecad995ab2b56562ca4d949b2916516ca09940b2806500ca0193eb27b64f6c9c1936b26964bec96992b325364a2c931922b2446478c8e591cb2336466c8cd91232236436c81990131f763eec7dd8fb31f463e8c7c98f831ee63d2c7a18f331e0 else 0x67d0cf659eb33d06790cf159e033bd6776ceb99d733ad6752cea59d2b39e673cce799cf339d672ece599bf337e66fccdf59bdb37b66f6cded9bdb37a66decdad9b5b36866d0cd9d9b3b36766cecd7d9ae334b6686cd0999d33386670cccd997332b664acc6d989330a6614cc0197a32f465e6cba9972b2e2) else (if Nat.blt k 47 then 0x69d6d3ada7534dd69b8d2fda5fb4bf6974d2e5a59b4b2694cd299a5234a06940d275a4eb49d693ad26da4db487690ed205a40b47f68fed1f5a3bb46768c8d181a2cb45768a4d129a2234446884d109a20343d687ad0f5a1e34396872d0bda17341b6820d031a06340167facfe19fb33f667eccfd99f933ee else 0x6bb4d759aea35d26b96d6f1ade35ae6b4ed699ad035a06b3ed679acf359a6b32d65dacb35966b20d639ac7358c6b08d609abe35766aecd5a5ab235646ac4d579aaeb5586aa8d545aa6b54d6a8ed515aa1353a6a6cd4d9a98b52e6a5cd4a5a91b51e6a22d445a84b5076a08d40da81b4ff69fad3f5a7c34eb)))

private def rowOffsetGroup6 (k : Nat) : Nat :=
  (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 0x6d94db29b61b6c06d7adae5b5cb6aa6d54da91b52369b6d2eda59b4ab6916d14da1db41367b6cf6d9edb3db6796cf0d9d5b38b66c6cc8d979b2cb6596cacd935b26b6436c7cd8edb1a36256c40d879b0f361e6c38d85db0bb6126c22d831b0335fd6bfad7f5afeb5fa6bf4d7ddafb35ea6bd2d79daf3b5db else 0x6f9adf25be037bc6f6cded5bda37b46f4ade4dbc7b78c6f16de25bc337846f02ddf9bbc37786eecddd9bb8b76c6ec0dd79baf37596eaedd5dbabb7566e9edd2dba5374a6e8edd05ba0b73c6e78dcf1b9e373b6e62dcc5b98b72a6e50dc99b90b71c6e2adc21b81b6ec6dd4dba5b73b6d86db0db5db69b6d3) else (if Nat.blt k 51 then 0x71d6e3adc6d38da71a8e34dc6938cf7196e32dc6338c47182e2f9c5d38b87170e2d1c5938b27162e2a1c52b8a1713ce255c48b891711ae1fdc3c386970cee18dc2e385770a8e119c22383f707ee0edc1db838706ae0c5c13b8257042e055c0a38137024e041c0538097004dffdbfa37f06fd2df91bee37cd else 0x742ae845d033a027400e7f9cfeb9fc73f8e7e5cfc39f773eae7a9cf339e673cae775ceab9d4739ee729ce4b9c5738ae709cdfb9bb7376e6b9cd2b996731ae635cc639877304e5f1cbe397872e6e59dcb2396072b6e55dca8394b7292e525ca239397272e495c8a39107220e421c8138f871f0e3e1c7838eb)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 0x7626ec4dd873b0e760eec1dd823afe75fcebf5d7e3afb75f6ebd5d783aef75deebbdd74bae575caeb75d6ebad875b0eb55d653ac57588eaddd59baaf755eeab5d55baa87540ea6dd4c3a98752aea31d3aba6e74dce9b9d34ba6874bee97dd2eba5c74b4e941d22ba457476e8e5d1aba357466e8b5d16ba1c else 0x77d6efaddf53be777b8ef5ddebbbd477a4ef45de8bbd0779eef3dde7bbcf777ceeb9dd73bae775aee91dcfbb9a7718ee31dc63b8b7716ee2ddc3bb87770eee1ddbdbb7a76eaedcddb9bb7276e0edb1db63b6876c0ed69dad3b58769ced31da53b40767eecf1d993b32765cec95d8fbb1e7638ec69d8d3b14) else (if Nat.blt k 55 then 0x794ef289e50bca17942f279e4f3c9e793af275e4dbc9b792af241e483c897912f221e443c887908f205e3fbc7d78f8f1b9e373c6278bcf171e2d3c5478a8f14de29bc527892f119e223c35786af0c5e173c2e7852f095e0fbc1f7834f069e0cbc187830f061e08bc11781cf025e04bc037802efe1df93bed else 0x7bc0f77deef3ddc7bacf755ee4bdc77b8ef719ee33dc17b7ef6f1ede3db97b6af6a5ed13d8e7b1cf60dec0bd817afef5f1ebc3d747ae8f5bdeb6bd6c7aaef55deab3d507a92f505e9ebd3a7a66f4c9e95bd267a3cf429e833d057a04f3ede7abcf079d8f395e683ccf7990f311e603cb7796cf2c1e583cad)))

private def rowOffsetGroup7 (k : Nat) : Nat :=
  (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 0x7dccfb81f6a3ed37da4fb49f693ece7d96fb29f643ec67d84faf9f5f3eb87d70fab5f523ea27d34fa65f4c3e947d22fa39f463e897d04f9f5f3dbe727ce0f9c1f35be627cb0f941f253e497c80f8ddf1bbe377c5af8b1f143e277c4ef895f12be187c2cf805f00be017c00f7ddefb3dee7bccf78def1bde2 else 0x8061005a008c010801d0022001c0017ffafff5ffdbff17fdcffa9ff43fe47fb4ff61fe7bfcd7f9aff19fdcbfb97f58feb1fd2bf8e7f1cfe31fc63f827efefde1fba3f727ec8fd89fafbf587eb0fd61faabf527e9cfd35fa3bf427e82fcd5f9abf2b7e56fc85f8d3f157e2afc1df823efd7deefbddf78beef) else (if Nat.blt k 59 then 0x82c105760aec15b82af055e0abc15682ad050a097412a8245047208e4111820f040a08140f481d5038207040df81bf037606e40dc81b9037206c40d781af035a06040c0817d02f205c40b8816f02d6058c0a08125022e043407580e501be036c06b80cf019602dc04e8099012e025c043808300ee01d4034 else 0x85550a8a14fc29d853b0a3e147c28c85130a261424282850109b2135426a84d1097e12f4255849f09321254249848f091611dc238844f087a10ec2148429083e1044203840507fe0fdc1f783e307c20f4c1e783bb07760e8c1d0839d072a0e441c3837706a60d441a6833d063e0c3417082cf059e0b3c166)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 0x87850ef61db43b587650ec21d743aa874d0e8e1cf439e872b0e4a1c8c391871b0e361c1c38086ff0dea1ba437186d50d821b0435d86bb0d5e1a8c34f869f0d1a1a1c343867d0cf219d433586630c8e191c30f86190c0e181c30385f70bc217842f085dd0b9a170c2dd859f0b32164c2c985850ada15ac2aa else 0x8987130e26044c0896b12ce254c4a98949128224f4496892d1256249448f890d120623c447688eb11ce237446688c51186230c46188c1117a22ec45b88ab1152227c44b886b10ca219442b883f1076209c40987ff0fee1f8c3e887d10f9e1f1c3de87b70f621eb43d187a30f3e1e7c3c987910f1e1e343c6) else (if Nat.blt k 63 then 0x8baf171e2e1c5c28b8316f62dbc5b38b5b16b62d4459c8b3516322c3c5868b0715fe2bf457e8ae715c22b845708ae115ba2b3c5648ac915562a9c5528a8d150e2a145398a7314c6297c52a8a5514aa294c51e8a391462286c50c8a19142e28245028a0313f227e44f489cd139627244e289bb134e267c4c7 else 0x8d871ad635a46ae8d451a7e34c46938d1f1a0a34046788ce519c6336466c8ccb199632f465e8cbd197632c46538c9b192e32546498c93191631f46338c4d189a31346268c4b1896312c6248c43187e30e46198c331852308c6108c1f183e307c6038bfd17f22f945ef8bd117a22f2c5e58bc317762eec5d9)))

private def rowOffsetGroup8 (k : Nat) : Nat :=
  (if Nat.blt k 67 then (if Nat.blt k 65 then 0x9047208a4114822902920524084802900120023fd47eb8fc91f7e3ed47d18f8d1f163da47ae8f471e463c547888f111e063bf47718ee31dc63b5c7578ea91d3a3a6474a8e931d0a3a0c7398e711cce392c7258e411c6e38dc7158e031be637bc6f78de71b9237146e28dc11b7e36cc6d78da31b42364c6c7 else (if Nat.blt k 66 then 0x9213240e481c8f891ed23ce476c8ed91cb239647248de91bd237a46e48cb9195231645fc8be917722e645ac8ae915d22ba45548aa915522aa45548a6914d227e44fc89191192232442488390fb21f243e487b90ed21da43ac86490c7217a42f485a90a5213a426c848908d21024204839907120d2418c824 else 0x94352856508ca06940d27fe4fd49f993f327d64f2c9e593cb27924f249de93bd27764e649c59387269e4d349a4933d266e4cdc9979329263a4bfc97e92ef25da4bb497692e325c24b1496292c325764abc95592a1253a4a64944927924f249e493c927924f249d4931926324c6491c9239247246648bc909)) else (if Nat.blt k 69 then (if Nat.blt k 68 then 0x96ff2df65becb7d96f92dea5bd4b6596bb2d2e5a3cb46968d2ce659acb2b96352c5a588cb1196172c2a5854af495d12b6e56d4ad895ad2b46565cab595652ab25534a9b951d2a2e545ca7894f129da539ca6f94d1299a532ca6394bd2956529ca4e9495291a5214a36946b28c6516ca2d9453288a5114a1a else 0x98cd3196632cc6598cb317262e4c5c98af3146627cc449887310e61ecc3c986d309260fcc1f9831304e607cc0497f92ff25fe4bfc97f92fde5f9cbf397df2fb65f6cbde97b52f5a5e8cbd1979b2f325e64bc8978b2f125e0cbbe977b2ef65de4bba97672eaa5d54ba9974b2e565c5cb8497092e125c0cb7f) else (if Nat.blt k 70 then 0x9abd35726ae4d559a9b352a6a44d459a8b350e69f4d3a9a7134d26934d229a3f347268e4d119a17340e681cd039a0733de6794cee99d933b26764cec99d733a666eccda99b533666664ccb9997330e6614cbc997932be652cca0993b326a6414c7f98f331e663ccc7898ef31da63acc7298e131be6374c67 else 19806)))

def rowOffset (i : Nat) : Nat :=
  let k := i / 64
  (((if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then rowOffsetGroup0 k else rowOffsetGroup1 k) else (if Nat.blt k 24 then rowOffsetGroup2 k else rowOffsetGroup3 k)) else (if Nat.blt k 48 then (if Nat.blt k 40 then rowOffsetGroup4 k else rowOffsetGroup5 k) else (if Nat.blt k 56 then rowOffsetGroup6 k else (if Nat.blt k 64 then rowOffsetGroup7 k else rowOffsetGroup8 k))))) >>> (15 * (i % 64))) % 32768

private def divisorWitnessGroup0 (k : Nat) : Nat :=
  (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 0x180005c00006000070000180000c000060000b0000180001c00006000030000580000c0000a000030000180001c0000600011000018000bc00006000070000180000c0001600003000028000140002e000350000280002c000ca001af0000280f50c0005e004c70000280668c000260000b000028000340008e00005000d28003140002e00005000058000940000a0000d0000280000c0000e000030000280000c0002600003 else 0x180001c0000600005000018000ac00006000050000180000c0000a000030000380000c0000a000030017380000c0000a000030007280000c0000a000030000380000c0000a000030000980000c0000a00003000018024bc0000600007000018006bc00006034370000180001c00006000df0000180007c00006000070000180000c001d2000030000380000c0003e000030001780000c0000e000030000180000c0000e00003) else (if Nat.blt k 3 then 0x580000c003fa000030000880000c000060000d0000180002c0000600011000018004f400006000a70000180011c000060000b0000180000c00006000030000380000c00026000030000880000c0004a000030000580000c003ce000030000180000c0000a000030275a80000c0000a0000300001800014000060000b001b980000c0000a000070000180e1bc00006000070000180002c00006003130000180001c0000600025 else 0x280000c00006001850000180000c0016a000030000980000c0000600035000018001ac00006000070000180007400006000030000380000c00016000030072c80000c0000e000030008380000c000a6000030000380000c000ce000030000980000c0000e000030000180002c00006000070000180000c00006000070000180000c0000a000030000380000c00006000030000180001c00016000050000680000c000da00003)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 0x180001c0000600005000018000bc00006000050000180004c00006000050000180001c00006000050000180000c00006000030000280000c00006000050000180002c0000e000050000e80001c0000a000070000280000c0000a000030000280000c00026000030000280000c0000e000030000280000c00006000050000180007c00006000050000180000c0000a000030000980002c0000600005000018000940000600003 else 0x180005c00006000050000180013c00006000050000180000c0000a0000300001800014000060000b000018ba49c00006000130000180004400006004930000180002c0000600e4b00001800044000060001f0000180000c00016000030000880000c0006a000030000f80000c000060000b0000180003400006000050000180167c00006000050000180001c0000600005000018000740000600005000018000f40000600005) else (if Nat.blt k 7 then 0x180001401a7e000030000280000c00026000030000280000c0000e0000300002800014000060001f0000180001400006000030000280000c0003e000030000180056c00006000170000180000c0003e000030000180001400022000070000280004c000060003d0000180002c00006000050000180004400006000050000280000c00026000030000280000c001ca000030000280000c00006000050000180002c0000600005 else 0x280000c00006000050000180000c0000a000030000380001c0000600005000028000740000600007000018000940000a000110000280000c00006000050000180001c00006000050000180271c00006000050000180002c00006000050000180000c0000a000030000380000c0000a000030004580000c0000a000030001480000c0000a000030000380000c0000a000030002980000c0000a00003000018000140000600007)))

private def divisorWitnessGroup1 (k : Nat) : Nat :=
  (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 0x880000c00006000050000180005c00006000050000180045400006000050000180002c00006000050000180000c0000a000030001480000c0000a000030000180001400006000030000280000c000160000300002800184001de0000700001801b640000600003000018000d40000600005000018000ac0000600067000028000440002e0000b0000180000c0000a000030000280000c00f6a000030000280000c0000e00003 else 0x9e80000c0000e000030000180001400026000030000280000c0015a000030000280000c0007a0000300002800014000060028700001802e24000060000d00001816aa400006000530000280000c009020000500001800044000060000b0000180001c0000600017000018000440000a000030000180000c0000600003000d880000c0000a000030000680003400006000050000180000c0007a00005000098000140002e00003) else (if Nat.blt k 11 then 0x680001c000060000700001800014000060000300002800014000060098900001800014000060002f000018000140000604c730000180001400006017cb0000180001400006000030000280000c00026000030000280000c00006000050000180000c0000a0000300001800014000060002b0000280000c02632000030000280000c000c2000030000280000c00016006f70000180575c000060e917000018000a40000600003 else 0x1e8000140001600005000028000140000600005000018000d400006000290000180000c0000a000030000880000c0000a000030000380000c0000a000030000180237400006006f10000180001c00006000030000e80000c0001a000030000180002c00006000290000180001400006000050000180002c000060000d000028000140018a0036d000088000140007a0001300006800014000760000b000088000140006a00005)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 0x180001c00006000050000180004400006000050000180002c00006000050000180003400006000050000180000c0000a000030000680000c04d02000030000380000c0000e000030001780000c00016000030000380000c00006000170000180001c00006000030000580000c0006a000030000b80000c0004a00003000038000440001600005000098001c40014600005000298001fc0004a0000500005800cf40000a00035 else 0x180000c000060000d0000580001c0016a000030000280002c00006000070000180005c0000a000030000380000c00006000030000280000c0005e000030000280000c001d2000030000280000c00086000050000180014c00006000050000180000c00022000030000280000c0000e000030000280000c00022000030000280000c00006000050000180001c0000600005000018001c40000600005000018000440000600005) else (if Nat.blt k 15 then 0x180004400006003d70004e80000c00be6000050000180007c00006003b90000180001c00006000170000180001400006107e70000180001400006021b50000180000c0005e00003001d680000c0004a000030000180000c0000a000030000380000c0000a000050000180009400006000050000380000c00026000030000280000c010a200003000e780000c0002e0000300001800034000060007100001801d84000060016f else 0x280000c00016000030000280000c0000e000030000280001c000060000b0000180005c000060000700001800044000060000d0000180001c00006000030000880000c0000e0013700001800014000060000b0000180001c000a6000030049180000c0000e0000300001800db400006000070000180012400006000050000180000c0000600003000018b1f7c000060a60d00001800034000060000b00001801c4c0000600003)))

private def divisorWitnessGroup2 (k : Nat) : Nat :=
  (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 0x380000c00016000030003880000c0000e00003000a880000c00076000030000380000c00026000030000180004c00006000350000180002c0000600007000018003ec0000600003000098000f40000608f650000180005c000060001f0000180003400006000bf00001800124000060013d0000180007c00006000030000680000c0000a0000300001800a0c000060000500001800014000060000d000018000140038200003 else 0x18000940000a000030035c80000c0000a000030000380011c00006000050000180001c00006001c900001800014000060003b0004a80000c0007a00003001e380000c0000e00003000058000140000e000030000680000c00bce00007000018001ac000060001d0000180001c00006000170000180000c0000a0000b0000280000c000fe000030000180000c00006000030000580000c0000e000030000980000c0624e00003) else (if Nat.blt k 19 then 0x880001400026000030000180001400006000050000180001c00006000050000180020c00006000030000580000c00006000bf0000180001c000060000d0000180037c000060000700001800404000060000300002800eb40000a000030000580000c0014e000070000180000c000a6000030000380000c0000e000030022a80000c00016000030000380000c000220000700001800014000060000b0000180000c0002200305 else 0x14980000c001f6000030000580000c0002e000030000180000c00016000050000180004400006000050000180002c00006000050000180001c00006000050000180020c00006000050000180004400006000050000180001c00006000030000280103c0000e000030000280000c002c2000030000280000c00016000030000280000c0000e000030000180000c0000e000030000880000c004ae000030004b8000140000e0001f)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 0x180000c0000a000030000e80004c00006000050000380000c0000a0000302d0080000c0000a000030000580000c0000a000050000180001c000060001100001819de4000060000b0000180001c00006000030006980000c0000e000030000580000c0001a000030000380000c0000600003000028004640000600003000018001b400006000070000180004400006000030000380000c003ce000030000880000c0000e00003 else 0x380002c000060000d0000180002c00006000030000280000c00026000030000280000c000a6000050000180000c0001a000030000380000c0008e000030000f80000c0092600005000018001b40005600003000098000340004a000050000280000c0001a000030000280000c0000e000030000280025c0011200005000098000a40007a00005000058001c40002e0000b00001800014000060000b0000180002c0000600005) else (if Nat.blt k 23 then 0x180003400006000030000280000c0000a000030000380000c0000a000030018080000c0000a000030001280000c0000a000030000380000c0000a000030014080000c0000a000030000e80000c00f9e000030000380000c0001a000030000e80000c0000e000030009c80000c0000a000030000580000c0000600013000018000140000a000030000680001c00006003010000180004400006000070000180001c0000600003 else 0x180001c0000600005000018000a40015a000030098c80000c017c2000030000680000c000760001f0000180002c0000600005000018000340000600005000018009dc00006000050000180004c00006000050000180003400006000050000280000c0026e000030000280000c002ea000030000f80000c000a6000030003080000c00006000c1000018000140000e000030000680000c0003a000030000180002c0000600003)))

private def divisorWitnessGroup3 (k : Nat) : Nat :=
  (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 0x180004c0003a000030065c80000c00016000030002980000c0000a00003000018bc16400006095e90000180007400006000030000180000c000c2000030000380000c00006000030000380000c0646a0002f002848000440000a002ab0000e80001400022000050000e80000c0000a000030002980000c004ee000030000280000c00026000030000680000c0000a000030000180002c000060001d00001800574000060000d else 0x180000c0000a000030000180001400006000030000280000c0020e000050000380002c0003a00005005c980013c0000e000050002180001c0005600005000038000140000e000050000580000c0000e000030c84580000c0051a000030000380000c0047600003000018000a4000060000d0000180004c000060020b000018003c400006000030000180001400006000070000183bb24000060003d0000180001c00006006fd) else (if Nat.blt k 27 then 0x280001c000060006b0000180005c000060000700001800224000060cdf70000180000c0003a000030000280004c00006000070000180000c0000e000030000580000c0000e000030000180004400006000050000180068c00006000050000180002c000060001d0000180010c000060000b000018000140000609f61000018000140000a000030000680000c0001a000030000280000c0002e0000313b4180000c0000a00005 else 0x2180000c0000a000030000180005c00006000050000180090400006000050000180003400006000050000180001c00006000050000180011c0000600005000018000144238200003013af80000c0000a000050000180001c00006000050000b80000c00296000030000180002c00006000050000180001c0001a000030000280000c0001600003000018000140000600653000018000140000600003000028000140000600007)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 0x980000c0000e000030001a80000c00c8e000030001580000c0002e000030000380000c000b2000030000280001c00006000110000180011c0000a000030824480000c0000a000030000380000c0000a000030007280000c0000e000030071380000c00e3e000b50000180001c00006000050000180000c0000a000030000280000c0002200003000018026a400006000070000180010c000060003b0000180001c0000600003 else 0x180001400006000290000180001400006000c7000018000bc0008e000030000980005c00006000030000280000c01bca000030000280000c00052000030000280000c00006000050000180034c00006000050000180011c0000600005000018000ec0000600005000018000a400006000050000180000c0000a000030000980000c0000600003000ba80000c00092000030002380000c001a6000050000380000c0007600003) else (if Nat.blt k 31 then 0x180000c0001600003000018002b400006000030003f80000c00016000030000180001400006000470000180001400006000030000280002c0002e000950000280002c0001a000050003680004c0000a000170002480002c0000a0000d0000280009400092000050000580000c0000a00003001eb80000c0000a000030001480000c0000a000030023480000c0000a0000300001800014000060001300001800014000060014b else 0x280000c0016a000030000280000c0000a000030000380000c000060000700001800094000060000d000018000140000600011000018000140000600007000018000140000e000030000980000c0000a000030000580000c00c46000030000380000c0005e000030000b80000c0000e000030000e80000c00006000070000180000c00016000030011d80000c00006075070000180002c000060001d000018001fc0000600083)))

private def divisorWitnessGroup4 (k : Nat) : Nat :=
  (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 0x1800014000060000d0000180001400006000030000280000c0000e000030000280000c00166000030000180002c00006000050000180004400006000050000880000c000060000b0000180000c00022000030002c80192400006000050000180001c00006000030000280000c00006000050000180b33c00006000030000380000c00006002ab0000180001c000060000300b9380000c0000e00003000068000140000600003 else 0x280001400006000110000180000c0000a000030000180079c00006000070000180000c0000a0000301eb980000c0000a00003000018000140000600067000018000140000600dbd0000180001400006001fd00001800014000060000700001800014000060000b0000180001400006000030000280000c0000e000030000380001c00006000110000180000c0000600007000018000d400016000030001e80000c00006000a3) else (if Nat.blt k 35 then 0xe80000c0000a000030000380000c00026000030002780000c0000e000030000580000c0000600139000018001c400006001c90000180001c00006000610000180002c0000600007000018002cc00006001e70000180001c000060000b00001800014000060007f00001800014000060008b0000180001400006027950000180014c00006000050000b80000c0000a000030001780000c0000a00003002f980000c0000e00003 else 0x180004c00006000070000180000c0001a000030000280000c0000e000030000280000c00076000030000280000c0001a0000500001800184000060000b0000180e5e40000600003000bd80000c00022000030000580000c0021e0000300001800044000060000500001800014000060001100001800014000060004f0000180001400006000110000180001400006000030000280000c00022000030000680000c0021e00003)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 0x1800f2c000060000700001800ca400006000030000380000c0126a000030003280000c0000e000030000e80000c0026e000030004b80000c00006000130000180011c00006000030000880000c0000a000030000180001400006000070000180001400006000110000180001c00006002ef0000280000c0000e003c70000280001c0001a0000b000028001640000e000050000380002c000060026b0000180000c0000e00003 else 0x8800014001e200007000028000340000e0006d0000280001400006000030000280000c000e200a7b0000180001400006000030000280000c00006000050000180001c00006000130000180002c00006000030000380000c01492000030000680000c01922000070000180001414042000030000280000c0000e000030000180000c0000a00003000e780000c0000a000030000380000c0000a000030000180001c000060000b) else (if Nat.blt k 39 then 0x180004400006000050000180000c0000a000030000880000c0000a000030024980003400006000070000183a00400006000030000f80000c000060000b0000180000c000060001f0000180000c0000e000030000180002c000060055d00001809d3400006000250000180000c0000a00003000068007ac00006000050000180001c000060009d0000580001c0000a0001700003800ddc0000a0000b000038057dc0000a00007 else 0x1800014000060001f0000180001400092000030000181be0c0000600ffb0000180019c0000600003000018000ac00006000050000180020c00006000050000880000c000ce00003001f280000c0000a000030005a80000c00076000050000180000c0000a0000300021800014000060006d0000180131c00006000e50000180000c00006000130000180001400006007130004580000c003e600003000358000140000600005)))

private def divisorWitnessGroup5 (k : Nat) : Nat :=
  (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 0x280000c00052000030000380000c00022000030000580000c0000e0000300001800044000060003d0000680000c0000a0000300001800014000060002900002801f6c00006000030000180000c000a600003000028000140000e000030000280000c0000a000050000680000c0000a000030000f80000c0000a0000300001800014000060000d0000180001400006000030000f80000c00006000070000180673c000060002b else 0x18001240000600025000018000ac00006000110000180007400006005a7000018000a400006000110000580000c0000a000030003080000c0000a000030000680000c0000a000030001780000c0000a000030004e80000c0000a000030000580000c0000a00003016a480000c00b4e000050000180038c00006000050000380000c0000a000030000880000c0000a000030000280000c00006000050000180002c0000600005) else (if Nat.blt k 43 then 0x1480000c0001a000030000580000c00052000030000180000c00016000030000380000c00eda000030000880000c0000e000030000680000c001c6000050000180002c00006000050000180007c00006000050008d80000c00006000050000880001c012aa000050000180000c00026000030000380000c0000a000030000580000c0000a000030000380000c0000a000030000880000c0005200003002c780000c0000600011 else 0x1580000c0000600003004ec80000c0000600025000018000ac00006000030000180003400006000110000180000c003460000300001800044000060000d0000180009400006001eb00001807c340001a000030044f80000c00296000030006f80000c0001a000030000280000c0009200003000028036f400006000050000180000c0000a000030000380000c0000a000030000e80000c0000a000030001a80000c0001600003)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 0xb80000c000060000d0000180001400006000ef0000180001400006000030000280000c0001a000030000280000c00026000030000280000c0000e000030001e80000c000060000700001800034000060000b0000180001c00006001c90000180000c0000e000030000580000c00006000070000180000c0002e000050000180001c0000a000030000180003400006000030000180000c00016000050000180000c0000a00003 else 0xae80000c000ca000030000580000c0000e000030001780000c00006000070000180002c00006000030000380001c0000e000030041f80000c0000a000030000180000c00056000030000280000c00086000030000280020c00006000030000280000c0004a000030000280000c00006000050000180001c00006000050007d80000c00006000050000180000c0000a000030004b80000c0000a000030002380000c0000a00003) else (if Nat.blt k 47 then 0x180000c0003e000030000880000c0000e000030000e8002cc0000e000070000180020c00006000130000180001c00006000030009e80000c0000e000030000880000c0003a000030000380000c00006000110000180000c0000a000030000380000c0000a000030000180003400006000030000280000c00026000030000280000c00006000050000180002c00006000050000180000c0000a000030001780000c0000a01675 else 0x328000140000a000030000580000c0001a000030003680000c01c42000030004b8000340000e000030003280000c00006003d700001800014000060000d00001800014000060003b00001800014000060000b000018000bc0000e000030000280000c00016000030000180004c00006000070000180000c0000600005000018000340003a0000300001800cf400006000110000180000c00026000030000180004400006001f7)))

private def divisorWitnessGroup6 (k : Nat) : Nat :=
  (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 0x180005c000060000b0000280000c0405a000030000280005c00006000130000180000c0000e000030001480000c0002e00003000a880000c0003a000030054580000c0001a000030008680000c0000600003000058000140002e0003b0000180002c0000600095000178000f40000a0001f000e480002c0000a001370000f8000340000a00059001ad80000c0000a000030000380000c0000a000030000b80000c0000a00003 else 0x180000c0000a0b6db000018000140000600005000018000a40000600005000018000ac00006000050000180000c0000a000030009c80000c0000a0000500001801a8400006000050000180000c0000e000030000280000c19f6a000030000280000c0001a000030000380000c0000a000030011c80000c0000a000030000980000c000060000d0000580000c01786000030000180000c000060000b0000180000c000060001d) else (if Nat.blt k 51 then 0x180002c00006000050000180000c0000a000030000180005c00006000050000180427400006000050000180002c32f36000030000180002c000060000d00001809bbc000060006b00001800074000060000d0000980000c000060001f0000280000c00016000030000280000cae9d6000030000280000c00006030b90000180002c00006000070000180018400006000030000380000c00016000030000180001c0000600003 else 0x2ed80000c05e0a000030008a80001c0000a0000d000038007240000a000070004a80001400166000050002780001400022000110000280004c000ca000050000880046c0000a000710000580001c00006000030000180000c0000a00003000ba80000c000060000b0000180000c0000a000110000180005c0000600003000018000440001600005000018000140000600011000018000140000600005000018000740000600005)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 0x280000c0000a0000300001800014000060000700001800874000b2000030000380002c00006000050000180003400006000050000180043c00006000050000180001c00006000050000180013c0000601b9d0000180000c00006000030000680000c0000a000110000180004c000060004f0000180002c0000600011000018000340000601f0f0000180003400016000030002c80000c0067a000030000b80000c000ce00003 else 0x180001400006000070000180005c00006000250000180022400006000030029480000c00006005270000180000c00006000030000280000c00006002650000180002c000fe000030000280000c00006000050000380000c00006307ab0000180031400006002950000180002c00006000290042880000c0004a000030000180001400006000070000180001400006000030000280000c00026000030000280000c0000e00003) else (if Nat.blt k 55 then 0x380000c00016000030001e80000c0000e000030150980000c048860000309e1c80000c0002e000030000280000c00022000030000280000c0003a001b70000180001400006033d3000018000140000600071000018000140000600011000358000140002e000030000280019400006000070000180013c000060000d0000180001c0000600047000018002b400006000070000180022c00006000170000180020c000060002f else 0x180001400006000050000180004400006000050000185fad40000600005000018000440000600005000018000d40000600005000018000440000600005000018002740000a000030000180001406bba000030000280000c00056000030000280000c005f2000030000280000c0000a00003000088000340000a013bb0000f80000c00006000070000180046c00006000030000380000c000060000b0000180001c0000e00003)))

private def divisorWitnessGroup7 (k : Nat) : Nat :=
  (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 0x180000c0016a000030000880001400006000610000180001400006000030000280000c000160000300002800464000b2032090000280004c009d6000350000680000c055c600003021a780000c00022000030000280002c00006000050000180001c00006336050000180002c0000600c070000180001c00006016b5000018000140184a000030004480000c00006000050000180000c0000a00003000018000140000600985 else 0x180000c0000e000030000880000c0001a000030000380000c0000a000030000980000c000060000700001800034000060000b0000380000c00006004810001780001c0000a00005000018001c400006000050000180001c0000600005008648000140016a0002b0000280000c000062f63500001800014000060017b0000180001400006000030000280000c0001a000030000280001c00076000030000580000c0000e0000b) else (if Nat.blt k 59 then 0x280000c00006000050000180000c0039200003000028000140000600049000018000140000a0001100001800014000060000d00001800014000060000b0000180001400006000030000280000c0001a000030000280000c0089e000030000280000c00022000030000280000c00016000030000280001c000060001f000018186d40000600007000018001b4000060000b0000180001c000060002b000018006940000600655 else 0x3880000c0000a000030000880000c0000e000030000180001c00006000030000680000c0000e000030021280000c00022000030000280000c0000e0000d00001800044000060000b0000180001c00006000050000180000c0000a000030001a80000c0000a0000300003800194000060000d0000180001c00006000030000180565c00006000050000180029c0000600005000018012f400006000050001280000c0000e00003)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 0x380000c04fde00003000bf80000c0000e000030000180000c0000e000030000180001400006000030000283efcc00006000e30000180000c000060004f0000180000c00056000030009b80000c00022000030000180001400006000050000180001c0000600005000018000140000600005000018003ec0405a000030007280000c0000a000030000880000c0000a000030001280000c0000a000030000880000c0000a00003 else 0x180458c00006000050000180004c00026000030001780000c00006000670000180003400006000050000180003400006000030000580000c0000a000030000980000c00322000030000280000c0000e000070000280000c0004a000030008680000c0000e000030000180011c00006000070000180000c000160317300c8a80000c0000a000030000680000c0000a000030000380000c0000a000030000580000c0002e00003) else (if Nat.blt k 63 then 0xe80000c000c2000030000380000c00006000130000680000c0004a000030000880000c00026000030009e80000c000060000d0000180000c000b2000030006380000c00022000030000e80000c0001a000030000180000c0000e000030000580000c0000600029000018000140000600013000018000140000600005000018000ac0000e000050000280000c00166000030000280000c000b2000030000280000c0000600005 else 0x180001c00006000050000180007400006000050000280000c00006000050000180001c00006000030000880000c0000e000030015280000c0001a000030000380000c000e2000050000180000c0000a000030000b80000c00006000030001a80000c0003e000030006980000c00052000030000180001400006000030000280000c0001a000030000280000c0001a0003d0000180001c00006000590000180000c0000e00003)))

private def divisorWitnessGroup8 (k : Nat) : Nat :=
  (if Nat.blt k 68 then (if Nat.blt k 66 then (if Nat.blt k 65 then 0x280000c000e2000030000280000c0000e00003000ad80000c0000a000030000280000c00566000030000280000c0000a000030000680000c06cc2000030000880002c00006000070000180000c0002200029000028000ec00016000070000280000c00006000070000180000c00016000030000380000c0000a000030138c80000c000e2000030000280000c0000e000030000280000c00506000030000280000c0000600005 else 0xb80000c0000a00003000018000140006a000050000380005c0000a0000b0000880001c0000a000030000180002c000060000b0000180001400006016f70000180001400006000030000280000c0000e000030000b80000c0000a000070000280000c00016000030000280000c0020e0000300e2780000c0006a000030000380000c00416000030000180001c00006000030000680000c0003e0002f0000280000c0002600003) else (if Nat.blt k 67 then 0x280000c00006000050000180000c0000a000030001780000c0000a0004f0000180001c00006000030000b80000c0003e000030005680000c000060000b0002180000c0000e000030003280000c0000e000030016280001c0000a0000b0000180005c00006000110000180000c0000a0000300001800014000060000700001800014000060006b0000180001400006000290000180000c00006000050000180000c0000a00003 else 0x580000c00016000030000280000c0fbd2000030000280000c0054a00011000018000140000a000030000380000c0000a000030000280001c00006000050005180000c00a12000030001280000c000060004700001800014000060003500001800014000060413b0000180001400006001010000180001400006000610000180001400006000030000280000c00016000030000280000c0000e000030000380000c0000601079)) else (if Nat.blt k 70 then (if Nat.blt k 69 then 0x280000c0000e000030000280001400016000030000280000c0000e000030000280000c00006000050000680000c0005e000030000280000c0000e00003049a180001c00022000030000680000c00022000030ad5580000c0008e000030008780000c0001a000170000180000c0000a0000300001800014000060000d000018000140000600017000018000140000601cb5000018000140000e000030000f80000c0000a00003 else 0x380000c0000a000030000180001400006000ad00001800014000060000700001800014000060008b00001800014000060021d0000180001400006000070000180001c000060002f0000180000c0000a000030000380064400006000050000180002c00006000050000180001400006000950000180001400006000170000180000c000060000d0000180000c0002e00003000018000d40000600a930000180000c0009200003) else (if Nat.blt k 71 then 0x180005c000060006d0000180001c00006000490000680001c00aae00005000038001240000a00af3000038000140001a00007000098000140000e0000b0000380000c00026000030000580001c000060009500001803d4c000060000700001800fc400006000070000180016400006000530000180005c000060000d0000180001c00006000030000180000c00022000030001d80000c0000a000030002480000c0000a00003 else 0x980000c0000600059000018000d4000060000b0000180011c00006000030000180001c00006003fb0000180002c001e2000030000280000c0653e000030000280000c00006000050000180043400006000050000180002c00006000050000180019400006000050000180011c00006000070000180000c000160000300002800034000060001d0000180001c00006001c100001809284000060000700001851e44000060000b)))

private def divisorWitnessGroup9 (k : Nat) : Nat :=
  (if Nat.blt k 76 then (if Nat.blt k 74 then (if Nat.blt k 73 then 0x180000c0008e000030000280000c007be000030000380000c0001a000030000380000c00022000030001280000c00006000b3000018002240012e000030000580000c0000a0000b000018014440000600003000018576dc000060000b0000180004c00006004270000180c24400006000030000280000c0001a00003000d880002c047de00005003bc80001c00006000030000280012400006000030000180000c0001600003 else 0x180000c0000e000030000980000c0000e000030022480000c00e12000030000380000c0001a000030002380000c0000e000030007180000c00026000030000380000c0001a000030001e800034000260000500030800bbc0000a0000b000128000140001a000030000380000c0012a000030000180001c00006000110000180003400006000070000180000c00022000030000380000c00752000030000180004400006382c1) else (if Nat.blt k 75 then 0x9b80000c0000e000030003680000c0214a00003000038000140000601807000018000140000600007000018000140000a000030000b80000c0000a00003000018000140000a000030000580000c0a052000030000280000c0000e0000300002814a9400006000b3000018000340000a000030000180004c00006000030000280000c0002200003001b980000c027be000030000380000c0003a000030000980000c0000e00003 else 0x180000c06dee000030000180061400006000070000b80000c0003a000030000380000c000060000700001800014000060001100001800014000060000d0000180001400006000070000180001400006000970000180001c00006000290000180025400006000350000180002c00006000070000180000c00006000070000180002c0000600d3d000018004cc00006000070000180000c001ca000030000380000c0001a00003)) else (if Nat.blt k 78 then (if Nat.blt k 77 then 0x180002c000060000500017800014000060001700001800014000060000d0000180001400006000070000180025400006000290000180001c0000600aab0000180000c0000e000030000180009400006000070000180010c004d2000030000380000c0000a000030000380000c000060000d0000180000c00106000030000380000c0002e000030000980000c0000e000030000880000c00d8a00003000038000140000600025 else 0x980000c0000a0000b020588000740000a000290000180002c00006000050000180001c00006000050000180000c0000a000030000680000c0000a000030000380000c0000a000030000180001400006000030000b80000c0000a000030000180000c0000e000030000180014c000060000700001841e5400006000030000f80000c000060000b0000180014c00006000610000180007c000060017f0000180002c0000600151) else (if Nat.blt k 79 then 0x580005c00006000050000180001c00006000050000180001400006000050000180007c00006000050000180001c00006000050000180004c0000600007000068000140000e0092500009800014000160001d00003800014000060001700001800014000060000b00001800014000060000b000018000f40000e000030000f80000c0001a000030004180000c000da000030000880000c0000a000030000580000c0000a00003 else 0x580000c0002e000030000380000c0000607c8b0000180001400006000070000180001400006000030000280000c002fe000030000180001c0000a000030000f80000c0000a00003004f780000c0000a0001f00001800014000060000700001800014000060000b000018000140000600065000018000140000600007000018000140000a000050000180001c0000a000030001d80000c0000a000030000280000c0001600003)))

private def divisorWitnessGroup10 (k : Nat) : Nat :=
  (if Nat.blt k 84 then (if Nat.blt k 82 then (if Nat.blt k 81 then 0x18000140000600005000018006ec00006632150000280000c002ce000030000280000c026f6000030000280000c0000600139000018000bc00006000030000680000c00016000030000380001400006000070000180000c0000a000030005180000c0000a000030000380000c0000a000030000680000c0000a000030000180001400006000070000181e34c0000e000030000380000c000e2000030000880000c0000e00003 else 0x2380000c00006000050000180001c000060000700001800014000060000b0000180001400006000c50000180001400006000070000180001400006000030000280000c0000a000030041380000c00006000070000180052c00006000030000380000c00052000030000380000c0000a00003001ac80000c0000a0000300001800014000060000700001800014000060001f00001800014000060002b000018000140000600007) else (if Nat.blt k 83 then 0x180001400006000070000180001400886000030000180001c00006000650000180000c0000a000030000380000c00052000030000b80000c0000e000030000280000c0006a000030000280000c0001a000030002480000c0000e000030000980000c0000a000030000180001400006001190000380000c0000a000030000180000c0000a000030000280000c00052000030000280000c05902000050000180000c0003a00003 else 0x380000c00006000030000380000c0002e00003011a980000c0000e000030000180034c0002200017000028000340000a0001d0000880004c0000a0002f0000b80000c000060000500001800014000060317f0005980000c00006000030000580001c00006001010000180018400006000170000180000c00026000030000280002c00006000070000180000c0000a0000b00001800014000060000b0000180001400006000b3)) else (if Nat.blt k 86 then (if Nat.blt k 85 then 0xb80000c0014600003001e580000c00962000030000680000c0007a000030000280000c0000e000030000680000c00006000070000180002c0000600003000018000140000600007000018000140000a000030000380000c000060000b00001800014000060008300001800014000060000700001800c4c00006000130000180007400006000670000180000c0005e000030000180000c0054a00003000218000a40000a00003 else 0x280000c0015a00003000028000140000600397000018000140000a000030000f80000c0000a000030000380000c0000a000030000280000c0000e000030000280000c007be000030000280000c00cfe000030000280000c0000e000030001a80000c00092000030000380000c00016000030000280000c0003e000030000280000c0000e00003000028001b4000060001f0000180001c000060000500001800014001ca00003) else (if Nat.blt k 87 then 0x180001c00006000050000180031c0000e000430000180003400006000050000180004c00006000050000180025c0000a000030529a80000c0000a000030000280000c0000e000030000280000c00016000030001d80000c0000e000030000280000c00006000050000180007c00006000050000180001c00006000050000180001c00006000050000180054400006000050000180000c0000a00095000018000140000600003 else 0x180000c000560000500001838e7c00006000050000180001c00006000050000180011c0000600005000018000bc00006000050000180001c00006000050000180003400006000050004580000c00006000070000180000c000da000030000380000c0002e000030000380000c00022000030001e80000c0000e000030003280000c00022000030000380000c000c2000030000280000c0000600005000018000ac0000600005)))

private def divisorWitnessGroup11 (k : Nat) : Nat :=
  (if Nat.blt k 92 then (if Nat.blt k 90 then (if Nat.blt k 89 then 0x40a80000c0047200003000018000ec00006000030000b80000c0000a000030000580001400006000430000180000c00016000030000280001400016000030000280000c0004a0000700001800014000060001f0000180004400006004630000180002c00006002690001280000c00022000030002980000c0043a000030000680000c0000e000030049280000c0007a000030000380003400006000050000180000c0001600003 else 0x1780000c0000a0000b0000380001c0003e000030000280004c0000e000650000280001c000860001f000028023bc00022000070000280001c001c6000050000380002c00026000050001a80007c0000e000050000380007c0000a000030001480000c0000a000030004180001c0000600061000018000f400006000070000180003400006000050000280000c0000e000030000280000c00006000050000180025c0000600003) else (if Nat.blt k 91 then 0x180001400006000070000180007c000060002b006db80000c0007a000030000280000c00026000030000280000c0000e000030000280001c0000e00003000018000a4000060025f000018000d400006000110000180029c00006000070000180005c00006000050000280000c000c2000030000280000c07dc2000030000280002c00006008cb0000180001400006000650000180001c00006000130000180000c0000e00003 else 0x280000c0000e000030000280000c0000e000030000280000c00022000030000280000c00472000030000280000c0000e000030000280000c00006007eb0000180007c0000e000030000180000c0000e000030000180000c0001a000030000180003400006000070000880000c00006006170000180000c0000a000030003580000c0000a000030000180001400006000070000180001400006000170000180001400006025cf)) else (if Nat.blt k 94 then (if Nat.blt k 93 then 0x1800014000060000700001800014000060001f0000180004400006000050000180000c0000a000030000380000c0000a000030000180010c00006000050000180b15c0000600005000018000f4000060000500001800a940000e000050000380000c0197600003000e680000c0167e000030000e80000c0002e0000300001800014000060001f0000180001400006000030000280001c0000600005000018000140004a00125 else 0x1800034000060000b0000180002c00006000050000180011c00006000050000180001c00006000050000180000c0006a000030000180000c00006000670000280004400056000030000e80000c0000e000030000580000c0000a000030000182f2ac00006000050000180000c0000a000030000380000c0000a00003009c080000c0000a000030000380000c0000a000030000680001c000060000500001800014000060000b) else (if Nat.blt k 95 then 0x180001400006000030000280000c0003e000030000280000c000060b6b300001800014000060000700001800014000060000b0000180001400006000030000280000c000060000700001800014000060000d0000180001400006000d3000018000140002e000030000880003400006000050000180007c000060001f0000180001c00006009f70000180000c0000e000030000f80000c00cf2000030000380000c0725200003 else 0x180001c0000600061000018029ec00006000070000180031c00006000130000180001c00006000030000380000c023f6000030006f80000c000060015d0000180001c00006000170000180001c00006000050000180001400006000030000280000c000060000700001800bbc0000a000110000580000c001ca000030005680000c0000a000030000280016400006002a500005800014000060006d000018000140000600043)))

private def divisorWitnessGroup12 (k : Nat) : Nat :=
  (if Nat.blt k 100 then (if Nat.blt k 98 then (if Nat.blt k 97 then 0x1480001c00056000030000980000c0000a000030000580000c0000a000030000880000c0000a000030000380000c0000a000030000280000c00006000050000180001c0000600005000018000ac00006000050000380000c000060031d0000180001c00006004190000180002c00006000070000180011c000060001f0000180001c000060000b0000180002c0000600005000018000140000600007000018000740000600017 else 0x580000c003ce000030006f80000c00026000030014380000c00016000030000e80000c0007a000030023480000c002f6000030000580000c0000a000030000680000c0000e000030000280000c0001a000050000180004c00006000050000180000c0000a000030000680000c0306e000030001480000c00016000030005980000c05222000030000180000c00016000030001280005c0000600515000018000340002600005) else (if Nat.blt k 99 then 0x180000c0001600003000018000f4000060000d00001808bb4000060000b0000180000c0008e0000300001800034000060000b000018001240000600005000018024bc00006000050000180005c00006001990000180000c0000e000030000880000c0005e000030000180001c00006000030000380000c0000a000030004e80000c0000a000030000b80000c0000a000030000380000c0002600003002498000140000600003 else 0x1280000c0000a000030000580000c0000a000030000280000c0000e000030000680000c001f6000030000380000c00052000030049580000c0000e00003000018000ac00006000610000280004400006001af0000180001c00006000470000180002c00006000070000180000c006e6000030000180000c0000a000030000380000c0000a000030000180000c0000600007000018000340000a00003000148000340000600137)) else (if Nat.blt k 102 then (if Nat.blt k 101 then 0x280002c0001a00005000018058f40017e000030000280000c0000e000030000280000c00026000030000280001c000060000d00001800b3c00006000070000180002c0000600005000018003940001a0013300003800014000c20000b0000180000c0004a0001d00001800164000060001f000018000340000a000030000380000c0000a000030000f80004400006000030aed780000c0007a000030000280000c0000a00003 else 0x380000c000060000d0000180001c00006000030000180001c00006000050000180013c0000600005000018000d400006000070000180004400006000290000180000c0000a000070000380000c0000a000030084880811c0021a000110000180012400006005570000180000c0009e00007000018047ec00006006a30000380000c00056000030000980001c000060007f000018000740001a0000b0000280e3140003a00017) else (if Nat.blt k 103 then 0x2480000c00006000050209a80002c0000600007000018004f400006000070000180002c00006000610000180001c000060001d001b680000c0001600003000038000140000e0000b0000280000c0000a0001f00001818df4000060016f0004a80000c000a600003000038000ac0000603b1b0000180001c00006000030000680000c0000e000030000b80000c00006000050000180018400006000050000180000c000d600003 else 0x180020c0000600007000018005440000600007000018000ac000060001d0000180001c0000600025000018005fc000060000b0000180001c00006000130000180000c0000a000030000380000c0000a000050000180019c0000a000030000880000c000060000d0000180000c00026000030000380000c00016000110000180003400026000030000980001400006000070000180001400006000030000280000c00b1e00003)))

private def divisorWitnessGroup13 (k : Nat) : Nat :=
  (if Nat.blt k 108 then (if Nat.blt k 106 then (if Nat.blt k 105 then 0x280002c0000a0000300f1e80000c0000a000030000380002c00006000070000380000c0000a000030058880000c0000a00003000ad80000c0000a000030000380000c00026000030000280000c0000a0000300a3a80000c0000a000030000380000c0000a000030000180031400006000050000180004c0000600005000018001c40000600005000068000140000e00d3f0000280005c00412000070000280001c0001a0078b else 0x68029ec000060000d00001800014000060026b0000980000c0000e000030000180000c0002e000030000180007c0001a000030000580000c0a696000030018080000c00a06000030057880000c0054a000030000980000c00016000030003880000c00006002830000180007c00006000050000180002c000060002b000018000340000600f5b00001800014000060017b0000180002c00006000490000180003400006000e5) else (if Nat.blt k 107 then 0x1800014000060001f00001800014000060000700001800034003820004f0000280003400016000070000280001400026000070000e80001400006000050000180004400006000070041980000c004be0000300001803614000060000b0000180004c00006000030000180009400006000350000180002c0000e000030000380000c031b2000030000f80000c0000e000030000180095c00006000030000380000c0003a00003 else 0x180001c000060000b0000180011c00006000070010480000c0000a000030000380000c0000a000030006f80000c0000e000030000280000c0001a000030000280000c00006000050000880000c0003a000030000680190400006000050000180020c0000600005000018000bc00006000050000180000c0000e000030000580000c0000a000030000180001400006c48c5000018000140000600007000018000140000600013)) else (if Nat.blt k 110 then (if Nat.blt k 109 then 0x280000c0001a000030000280000c0009e000030000280000c0000e000030000280000c0001a000030004e80000c0000a00003000058000140001a000070000180001400006001df0000180001c0000600005000018000ac00006000050000180004400006000050a431800014002ba0002f001e380001400026000350000680001400376000030002780000c00086000290000180004400006000030000b80000c000060003d else 0x180001c00006000050000180001c00006000050000180000c0000a000030004180000c00006007ed0000180001400092000030000980000c00006001070000180001c01a7a000030000280000c0002e000030000280000c0000a0000300001800014000060001100001800014000060000700001800124000060001d0000180001400006000030000380000c00022000030000280000c0003a000030000280000c0000e00003) else (if Nat.blt k 111 then 0x18001b4000060000b0000180001c00006000030000680000c0000e000030000580000c000ce000030000380000c00022000030035c80000c0000a000030000680000c0000a000070000180001406eba000050000580000c0000e000030000280002c0000600005000018002540000e000030000280000c072b6000030000280000c00016000030000280000c00006000110000180001400022000030000380000c000060015d else 0x180003400006001e70000180001c00006000c7000f580000c0000e00005000018419d400006000050000180002c00006000050000180000c0000a0232f0000180002c0000600007000018002540000600005000018089cc00006000050000180005c0000600005000018000940000600005000018000ac000060000500001800034000060000700001820ee400006002650000180001c0000600011000018000340000600007)))

private def divisorWitnessGroup14 (k : Nat) : Nat :=
  (if Nat.blt k 116 then (if Nat.blt k 114 then (if Nat.blt k 113 then 0x180001400006000290000280000c0017e000030000280000c00006000030000380000c0049600003000018004dc00006000430000180001400006000050000180001c00006000030001480000c00006000070000880000c0000e000070000180002c00006000030000280000c0000e000030000280000c08716000030000280000c0001a000030000280000c0000e000030000280002c00656000030000380000c0000a00003 else 0x18051c400006000290000180003400006000030005380000c000060002f0000180004c00006000050000180004c0000e000030000b80000c01b92000070000180000c0002e000030000380000c0000e000030002180000c0003e000030000380000c000060006b0000180001c000060001f0000180002c00006000070000180000c0000a000030000580000c0000a000030000680000c0000a000030000380000c0000a00003) else (if Nat.blt k 115 then 0x180000c00006000130000180001c0000600005000538000ac0007600005005378000340002200005000218011540004a000050000180001c00006000290000180000c0002e000030000580000c0000a000030000380000c0000a000030001580000c0000a000030000180001400006000030000280000c0000a0000300001800014000060000b0000180001400006000030000280000c0001a000030000380000c0000e00017 else 0x280000c0001a0000300002800014000060000b0000180000c00006000250000180000c00076000030000280000c00022000170000180001400006000050000180040400006000050000580000c000a6000030000380000c000060001d0000180001c000060000d00001800014000060002900001800014001a60000b0000180000c0018e000030000580000c00766000030000f80000c0002600013000018000740000600005)) else (if Nat.blt k 118 then (if Nat.blt k 117 then 0x1800045d3ea2000170000680040400006000070000180020c00006000030000280000c0002e000030000280000c00016000030003f80000c00022000050000180019400006000050000180002c00006000030000380000c0000a000030036280000c0000a000030001480000c0000a000030000380000c0000a000030006080000c0000a000030000980000c0001a000030000280000c03446000030000280000c0000e00003 else 0x18000140008e000430001280001400056000290000280058400006000050000380007c0000a000070000980028c0000a0000b0060880001c0000a0001f000038000740000a000030001280000c000060001d0000180000c00392000030000280000c00556000030000280000c0007a00003000018016ac00006000050000180002c000060004f0000380000c0000e000030000180003400006000070000180007c00006001a3) else (if Nat.blt k 119 then 0x280000c0000a000030003880004c0000600029000018013540000602a9d000018000140000a000030003380000c0000a000030000180001400006000470000180005c00006000050000180001c00006000050000180000c0000a000030000980000c0000a000030000380000c0000a0001d000018009ac00006000070000180001400006000fb00001800014000060000500001800094000060004f00001800014000060000d else 0x1800014000060000b0000b80000c0000a000030001280000c0000a00005000018000d400006000050000180000c0000a000030000380000c0000a000030000980000c0000a000030001480000c00006000070000180002c00006000030000380000c0001a000030000380000c0000a000030002480000c0000a16bfb000018001c400006000030000280000c0000e000030000280000c000fe000030000280000c0007a00003)))

private def divisorWitnessGroup15 (k : Nat) : Nat :=
  (if Nat.blt k 124 then (if Nat.blt k 122 then (if Nat.blt k 121 then 0x280000c0000e000030009980000c01e16000030000380000c00016000030045f80000c00006000050000180000c0002e000030000280000c0000e000030000280000c00016000030015280000c0001a000030000180013c00006000030001780000c006e2000030000580000c0000e000030000680000c0003a000030000280000c00772000030000280000c00006000050000180072400006000050000180002c0000600005 else 0x18000140003a000030000280000c0000e000030000280000c007ca0000300002801754000060000d0000180000c053560000b0000280004c0001a000250000280001400016000030000380000c00016000030000580fc2c000060000b0001d80000c0000a000030014680000c0000a0000300001800014000060000b0000180001400006000030000280000c00016000030000280000c0001a000030000280000c0000e00003) else (if Nat.blt k 123 then 0x280000c0000e000030000280000c0006a000030000280011c000060000700001801a74000060001f0030380000c00052000290000180001c00006000070000180000c0000a00003047cc8001ac0000a00003006f9803e9c000060000700001800014000060035500001805c8c00006000070000280000c0008e000030008d80000c0000a0000d0000180000c000ca00003000bf800014000060001300001800014000060000d else 0x380000c000060000b0000180001c00006000030000880000c00016000030004180000c0002e000030000880000c0001a000030000580000c0003a000030000880000c0000a000030000380000c0000a0009d000018004e40000a0010d0000580000c0000a000030000180001400006000030000380000c0001a000030000580000c0000e000030000b80000c00052000030000380000c0001600003000018000140000600003)) else (if Nat.blt k 126 then (if Nat.blt k 125 then 0x180000c0000a000030000180001400006000110000380000c0001a00003057ba80000c0000a000030052480001c0000a00035000038000340000a000030000580000c0000a000030000380000c0000a000030001480000c0000a00377000018000440000600017000018000bc00006000030000280005c0000763ee30000180001c000060000b00001800c740000e000030000e80000c0068e000030000380000c0000600003 else 0x18004dc00006000050000180004c00006000070000180000c0008e000030000280000c0068e000030000280000c0000e000030000280000c0002e000030000280000c0000a000030002c80002c0012a000030000280002c000060003b0013480000c00006000070000180000c0000e000030000280004c00006000030000280001c0000a0004f000088000d40000a0000b0000180000c0000a000030000280001c0000600011) else (if Nat.blt k 127 then 0x3f80000c0000e000030000e80000c00006000050000180001c000060000300e5280000c00026000030297580000c000060000d0000180b89400006000e90000180000c002f6000030000180003400006000170000180000c0000a00003000bd80000c0000a000030001580001400006000030000280000c0001a000030000280000c0001600003006f980000c000060000d0000180000c000173f02b0000580000c0000a0003d else 0x380000c00ca6000030001280000c0000e000030004180000c00016000030000980000c00006000050000180009400006000050000280000c00016000030000280000c00026000030000380000c000d6000030009280001c00006000050000180000c0000a0003b000018001fc00006000030000380000c0000a000030000180001400006000130000180002c00006000170000180019400006000110000180001c000060001f)))

private def divisorWitnessGroup16 (k : Nat) : Nat :=
  (if Nat.blt k 132 then (if Nat.blt k 130 then (if Nat.blt k 129 then 0x180049400006000030000280000c00016000030002780000c0000a000030000380000c0000a000030002180000c0000a000030001480001c000060002b002fd80000c00116000030000380000c00006000050000180000c0000a0000300001800014000060000b0000180001400006000070000180001400006000030000180001c0000e000030000280000c0005e000030000380020c00006000070000180000c0002600003 else 0x4fb80087400006000050000180002c00006000050000180001400006000070000180005c00006000050000180000c00052000030000280000c009fa000030000280000c0002e000030000280000c000160000300001800094000060001100001800034000060000b0000180001400076000050000180001400006000070000280000c0000e000030000280028c000da02e6f000028272740003a00007000028154f40000600003) else (if Nat.blt k 131 then 0x53380000c0009e000030000380001400006000030000280000c0017e008ad0000180ba5c00006000030000580000c0000e000030000b80000c0000a00005000018000340000600005000018000d400006000050000180001c00006000030000280000c0015a000030000280000c00016000030000280000c0000e000030000280000c00006000050000180000c0003a000030000280005c0000600005000038000140000e00011 else 0x180001c00006000050000180004c00006000050000580000c0000a000030004180000c0000a000030000680000c0000a000030000280000c0013a000030000280000c00016000030000280000c0001a000030000280000c0004a0000300002800014000060007f00001800014000060000b00001800014000061ca690000180004c00006003f50000180011c00006000050000180001c00006000050000180013c0001a00003)) else (if Nat.blt k 134 then (if Nat.blt k 133 then 0x180c52c000060001d0000180002c00006000070000185aebc00006000070000180002c00006000130000180001c00006000610000180007c00006000070000180003400006000030000380000c0003e000030000180007c000060000d0000180000c00006000070000180046400006000170000180001c00006000030005180000c0000e000030000180034c00006000070000180000c00006000030000580000c0000e00003 else 0x380000c0001a000030000580001c000060000d004f580000c1babe000030000380000c0003e000030000380000c0009e000030000580002c00006000050000180001c0000600007000018000d4000060000b0000180001c000060003b0000180043400006000070000180000c00006000050000180016400006000050000180001c00006000130000180122c00006000070000180000c0000a000050000180253c0000600011) else (if Nat.blt k 135 then 0x18009dc000060000500001800cf400006000050000180000c0000a0000500001800f9400006000030000380000c000260000300001800184000060000d0000180001c00006000050000180d84400006000050000180005c00006000050000180001c00006000050000180002c0306e00003000028000140001a000050004a80011c000060000700001800034000060000d0000180000c0000e000030000880000c000fe00003 else 0x380001400006000070000180001400006000b50000180001c00006000050000880000c0000a0000300001800014000060000700001800044004ee000070000280007c00322000050002c80014c0000e000050000180001400006000050000180000c0000a000030000e80000c0000a000030000380000c0000a000030000f80000c0003e00003000018572e400006002230000880000c0000a00003000068000140000600005)))

private def divisorWitnessGroup17 (k : Nat) : Nat :=
  (if Nat.blt k 140 then (if Nat.blt k 138 then (if Nat.blt k 137 then 0x7b581fa9c00006000030000680000c0000a000050000180002c00006000050000180001c0000a000030000e80000c0000a000610000e80001402e460000b003b08000140001a0177b0001a8000140008600edb0000280005c00006010bb000018000a400006000030001280001400006000070000180020c00006000050000180000c0000a0000301faf80000c0012e000030014080000c0016a000030000b80000c00e3e00003 else 0x2801b140005e0000301de180000c0003a000050000180dab400006000050000180001c00006000030000280000c00056000030000280000c0000e000030000280000c000060001700001800014000060001f00001800014000060000700001800014000060050900001800014000060002900001800014000060000700001800014000060000b0000880000c0000e000030000f80000c00006000030001a80000c0000a00003) else (if Nat.blt k 139 then 0x380000c002b6000050000180001c0001a0000300005801a0c000160006d0000180004c000060001d0000180025c00006000030000280000c0000e000030055480000c0001a000030000380002c00006000050000183def400006000050000180000c0000600017000018000140000600377000018000140000a000030000380000c0000a000030000180000c00006012730000180000c0003a00003000ef80000c0010600017 else 0x580000c0002600003009bd80000c000060001f0000180002c00006000290000180010c00006000030000f80000c0000e0000300b0780000c0001a000030000380000c0003e0000b00002800434000d600005000788000ac0027a0000500009800014000060000b00001800014000060002b000018000140000600017000018000140000a000030005680000c0002e000030006280000c00056000030004180000c0002e00003)) else (if Nat.blt k 142 then (if Nat.blt k 141 then 0x180001400006000110000180001400006000130000180001400006000110000180001400006001df0000180000c00016000030000280000c00006000050000180020c00006000030003680000c0000e000030000280001400006000110000180002c0000a0000700001800cd4000060000d0000180001c0001600003000018000440000600029000018000140002e000030000180000c0001a000030026a80000c0003e00003 else 0x680000c0000a000030000180001400006000970000180002c00006000050000180001c00006000050000280000c00016000030000280000c0001a000030000280000c0000a000030000b80000c0000a000030009280000c0000a000030000380002c00006000030000380001c00006000050015580000c0000a000030000380000c0000a0000300e2280000c0000a000030000180001400006001f7000018000140000600007) else (if Nat.blt k 143 then 0x1801c7c0000e0000500003800184001d200005003a880002c0000e000050000280000c0000a000030000180000c00006003470000280000c00016000030000280000c0000e000030000280000cb8f8e000030000380000c2781a000030000680000c0000e000030000180000c0000e000030001e80000c00006000050000180005c00006000350000180000c0000e0000d000018000140000600007000018000140000a00003 else 0x180001c000060003d00001800034000060000700195800014000060000d0000180001400006000030000880000c0000e000030001584502c00006000050000180001c00006000050000180003400006000050000180031c00022000070000180002c0000a000070000280002c0000e000050000380188c0002e002950000180001c000060000d000018000a4000060000700001800f4400006000110000180001c000060000d)))

private def divisorWitnessGroup18 (k : Nat) : Nat :=
  (if Nat.blt k 148 then (if Nat.blt k 146 then (if Nat.blt k 145 then 0x180002c000060008b0000180000c00006000050000180014c00006000050000180000c0000a00007002bb80022c0000a00011000038000140001600013000018cb55400006001910000180003400006006f70000180000c0000a000030001780000c0000a000030000880000c0000a00003041f680000c0000a000030000880000c0000a000030000980000c0000a000030000180001400006002090000280000c0000e00005 else 0x280000c006b2000030000280000c00006000070000580000c00006000070000180001400006000170000180001c00006000050000280000c00022000030000280005c00006000070000180004c00006003a90000180001c00006000830000180541400006000070000180009400006000030000380000c0002600007000018000140000602ed30000380000c0000a00003000c28004040000600013000018048ac000060001d) else (if Nat.blt k 147 then 0x18000ec00006000070000180001c00006000030000e80000c0000e000030000180000c0000a000030000380000c00542000030540280000c0000e000030000180003400006000070000180005c00006007370000180000c00026000030000280000c0000e000030000280000c000fe000030000280001c00006000050000280000c0000e000030000280000c0000600005000018000a400006000050000180000c0001600003 else 0x180172c000060000500001800634000060000700001800014000060013d000018002540000600005000018000d400006000050000180001c00006000050000181b4c400006000070000180000c0001a000030001d80142c00006048550000180000c0002e021c10000280000c0014e000030000680000c00006000030000980000c0000600003000068003140000a000030000680000c0000a000050000180034c0000600005)) else (if Nat.blt k 150 then (if Nat.blt k 149 then 0x380000c0014e000030000180001c00006000050000280002c0000a0000d0000280002c00026000050000b8000440000a00005000018008b4000060000500001800074000060000500001808f540000600005000018000ac00006000050000180004c00006000050000180000c0000a000030000180007400006000650000180022c000060000500001800644000060000500001800a9400006000050000180005c0000600005 else 0x180009400006000050000180003400006000050000180001c0000600005000018000340000600005000018011240000a000030000180001400006000030000280000c00006000050000180000c011f2000030000280000c0000e000030000280000c00076000030000280000c0003a0000d0000180000c0030a00003000058000140000a000030001780000c0000a000030000380000c0000a000030000580000c000ce00003) else (if Nat.blt k 151 then 0x180000c0000e000030000180009400006000070000180025c000060000b0000380000c0000a000030006f80000c0000a000030000380000c0000a000030028580000c0000a000030000380000c0000a000030000980000c0000a000030000b80000c0000e000030009280000c001d2000030000380000c010b2000290000180000c00006000030000580000c0000a00003000018000140000600007000018000140000e0000d else 0x180010c0000e000030000380000c0000e0001d0000180000c0000a000030000380000c0000a000030087380000c00dbe0000301e7880001400006000350000180001400006000250000180004c00006000030000580000c0002e00003004f180000c0001a000030002c80000c000060001f00001800014000060000d0000180001400006000070000180001400006000070000280007c0000e000050000380007c0000e00003)))

private def divisorWitnessGroup19 (k : Nat) : Nat :=
  (if Nat.blt k 156 then (if Nat.blt k 154 then (if Nat.blt k 153 then 0x180018400006000070000180001c00006000a30000180022400006000070000180000c00006000070000180451400006000050000180002c00006000050000180001c0000600005000018000440000601d7b0000180000c229ea000030000580000c00006004270000180000c00026000030000180000c0000a000030000380000c0001a000030000880001c0004a000030000180000c03092000030000280000c0000600005 else 0x68000140068e00049000018003ec0001a000030003380000c00006005cf000018000340000600089000018000bc00006000030000f80000c0000a000030000380000c00086000030000280000c0000e000030000280000c0a342000030000280000c00076000030000280000c0000e000030000280000c0000600005000018000140002e00003000638021040001a000030000280000c00056000030153980000c0000e00003) else (if Nat.blt k 155 then 0x180037c000060000500001800034000060006700001800014000060008b0000180001400006000030004180000c0000e000030000b80000c0000e00043000088000440000600013001bb80000c0000a000030003380000c0000a000030000180001400006000e3000018000140003a000030000280000c0001a00003000028086cc00006000050000180001c00006000050000180003400006000050000680000c000e2000b3 else 0x18000bc00006001b70000180001c0003e02d65000018000d400006000050000180000c0000a00003000bf80001403076000170015980000c0000a0000300003800014000060000d0001a800014001d20002f0000180001400006000df00001800014000060001300001800014000060000700001800014000060002900001800014000060000b0000180001400006000070000180001400006000050000180010c0000600005)) else (if Nat.blt k 158 then (if Nat.blt k 157 then 0x380005c00006000050000180000c0000a000830000180030400006000030000280000c0000e00003000018000f4000060007100001800044000060007f0000180004c00006000f10000180004400006000030001d80000c0003a000030000580000c0000e000030001780000c0114a000030000380000c00016000030000180001c000060009d0000380000c00026000030000180001c000060001f0000180002c0000600007 else 0x28000140000a000030002c80000c0000a000030001780001400006002cf000018000140000600017000018000140000600025000018000140000600007000018000140000602a5500001800014000060001f000018000140000a0000300001800014000060000700001800014000060001f0000180000c0000a000030000380001c0002e000030008a800014000060000d00001800014000060003b000038000440000600003) else (if Nat.blt k 159 then 0x180004c0000600005000018000440000600005000018050ec0000600005000018000440000600005000018002d400006000070000180058400026000050000b8001ac0000e0000500001800704000060000d0000180000c0000e00003000248000940000a0011b00001800014000060000700001800014000060000d000018000141f62e000030001280000c00006000350000180003400006000030001d80000c000c200003 else 0x3280000c0000e000030000580000c000060000b0000180001400006000050026a81db7c0000a0000b00033800014034d2004b1001898000140001a0003d0000b80001400026000e30000280002c000060007f00001800194000060001700001802f2c000060000b0000180000c00006000530000180001c00006000070000180001400006000070000180007c00006000070000180003400006008210000180001c000060001f)))

private def divisorWitnessGroup20 (k : Nat) : Nat :=
  (if Nat.blt k 164 then (if Nat.blt k 162 then (if Nat.blt k 161 then 0x18000440000600005000018000ec00006000050000180002c000060000700001800094000060000d0000180001c000060000b0000380000c0001a000030000b80000c0000a0000300001800074000060002b0000180009400006000110000380000c00052000030004e80000c0000a00007000068000a40000a000610000580001c0000a000070004e80009400006000070000180003400006001010003080000c0000a00003 else 0x1800fd40000600005000018009dc00006000050000180001c000060000500001800014000060000d0000180001400006000290000180001c00006006d30000280000c0000e000030000280000c00946000030000280000c0000e000030017180000c0001a000030000380000c00506000030001280000c0000e000030000280000c0003a00003000028000140000e000030000180002c0000608ba30000180001c0000600005) else (if Nat.blt k 163 then 0x280001400006000030000280000c00006000050000580000c00006000030000180004c000060000b0000180003400006000030000180001c00006000710000180000c0000e000030000180188c00006000050000180001c0000600005000018003940000600003000028000340000600005000808001840000a000350000980014c0000a000110000182444c000060e34d0000180004c000060000b0000180004c000060000d else 0x180000c0002200003000018000340000600005000018cdaa4000060000700001824f1c00006000e9000018007040000600007000018000140001a00003000028000a4000220000b000018006bc00006000030000380000c00022000030000680000c00022000030000380000c0002e0008b000018000140000607d8d0000180001400006000130000180001400022000030000280000c00022000030000280000c0037600003)) else (if Nat.blt k 166 then (if Nat.blt k 165 then 0x580000c00296000030000e80000c0000a000050000180007400006000050000180001c000060000500001800ddc00006000050000180011c0000a000030202280000c0000a000030067880000c0000a0011500001800014000060000700001800014000060000b0000180001400022000030000280005c00006000050000180002c00006000050000280000c0000e000030000280000c0000600005000018001640000600005 else 0x18028e400006000050000180004400006000050000180002c000060000500001800044000060000d0001480001400006000110000180005c00006000050000180002c00056000030000e80000c0000e000030000980000c0001a000030000380000c000060002b0000180001c0000600443000018000340006a000030003880000c0048200003000018000140000600011000018000140000600053000028000f40000600003) else (if Nat.blt k 167 then 0xe980000c0000a000030000380000c0000a000030001a80000c00006000070000180004400006000030000380000c00016000350000180001400006000df000018000140000600c830000180001400006000430000180001400006000030000180001c00006000110000180005c00006000050000180000c0000a000030002980000c0000a00003000c880000c0000a000030000280000c0000e00005000018000440000600005 else 0x3080000c07c5e0000304adb80000c0000e000030000980000c000060000700001801b1400006000430000180004400006000a7000018002cc00006000a30000180001c0000600005000018004cc00006000050000180007c00006000050000180003400006000050000180004400006000050000180002c00006000590000180001c00006000030014680000c0002e000030000380000c006b6000030000680000c0000e00003)))

private def divisorWitnessGroup21 (k : Nat) : Nat :=
  (if Nat.blt k 172 then (if Nat.blt k 170 then (if Nat.blt k 169 then 0x1780000c0000a000030031780000c0000a000031a12a80000c000060003d00001800394000060051b000018000740000a000030000b80000c0000a000030000580000c0000a000030000f80000c00006000ef0000180000c0000e000030c4d080000c00006000070000180052c011b6000030028880000c0c1ea000030001480000c0001a0000301b4580000c00376000030000580000c0012e00003000018000a40001600005 else 0x7280000c0002e000030000280000c000d6000030000280000c0021a000030000280000c0000e000030000680000c0003e000030000580004c000060003b0000180002c0030a000050000180000c0000a000030000680000c0000a000030000380000c0000a0000300001800014000060000d0000180001400006000070000180001400026000030000f80001c0000a0001d0000f8000140000e000bf0000f80000c0000a00003) else (if Nat.blt k 171 then 0x980000c00016000030065d8000140006a000030000280000c0000a0000500001800b1400006000050000180022400006000050000380000c00022000030007480000c00006000070000280004400016000df0000180004400006000050000180001c0000600005000018000440085a000030000880000c0001a00003001408000740000a00dc90000180001c00006015170006080000c00526000030000580000c00a2a00003 else 0x180004c0000600003000cc80000c0000e000030002c80000c0000a0000300002802924000a6000130000180001c000060002f0000180000c0000e000030004480007c00006000110000180000c000ce000030000280000c0001600003000018000440000600005000018026a40000e0000300002800014000060002b00001800014000060000b00001800014000060001d00001800014000060001d000018000140000600005)) else (if Nat.blt k 174 then (if Nat.blt k 173 then 0x180001400006000050000180001c0002e0000500001800014000060001d0000180001400006000050000180007c00006000050000180001c00006000050000180043c0000a000030000380000c0000a000050000b80000c0000a000030000180001c00006000054387480000c0000a000030000980000c0000a000030000180001400006000030000280000c0003a000030000280000c0012e000030000880000c0000600005 else 0x680000c0007600137000018032ec00006000170000180000c00086000030004a80000c0003a000030000280000c00022000030000280000c00076000030000280000c00836000030000280000c0000e000030000280052c0002e00005000088001c400016000050000180001400006000070000580002c00006000050004580000c0000e00003002ab80000c0000a000030000680000c0000a000030000980000c0000a00003) else (if Nat.blt k 175 then 0x180004400006000070000180022400006000050000180002c00006000050000380000c00022000030000180074c0000600007000018000a4000060003b0000180001400006b18c90000180001400caa000130000280000c0000e000030000280000c0d006000030000280000c0003e000070000180000c0001a000030000280000c00006000250000180000c0000a000030003280002c00006000130000180020c0000600007 else 0x180000c0000a000030000380000c0000a000030000e80000c0000a000030027580000c0000a000030064e80004400006000030001480000c00006000130000180000c00026008410101480000c0000e000030001780000c0000a00003009c380000c0000a00003000db80000c0000a000030002480000c0000a000030003080000c0000a0000300014800014000060001d0000180001c00006000030001480000c0000600007)))

private def divisorWitnessGroup22 (k : Nat) : Nat :=
  (if Nat.blt k 180 then (if Nat.blt k 178 then (if Nat.blt k 177 then 0x180002c00006000050000180001c00006000050000180000c0000a0000300006800db400006000050000180001400006000030000280000c00006000050000180001c00006000050000180007400006000050000180001c0000600011000018001c40000e00003008a380000c00006000030000280000c00016000030000280000c00bce000030000280000c0003a000030000280000c00026000030000280000c0000600005 else 0x180007c0000600005000018000d400006000050000580000c0000a000030000380001c00006000030000b80000c0000e0000300001800014000060000b0004a80000c000060000500005800044009020000500001800124000061cd9300001800014000060004700001800014000060000d00001800014000060001f0000180001400006000030000280000c0001a000030000280001400006000050000180031c0000600005) else (if Nat.blt k 179 then 0x180005c00006000050000180000c0000a000030002c80000c0000a000030000680000c0000a000030000180146c00006000050000180001c0000600005000018000a40000e00003006fe80000c00006000070000180000c0000a000030000380000c0000a000030000580000c0000a00df30000581d26c0000a000170000180001c00006000030000580000c00006000030000180001c00006000030000280000c0000a00005 else 0x180001c00006000050000180002c0000600005000018002b400006000050000180001c00006000050000f80000c0000a000030000180001400006000070000180001400006000030000280000c000e2000a70000180001c00006000110000180001c000060001d0003380000c007ea000030000580000c000060002500001800014000060000700001800014000060001d0000180000c0000a00003000018000140000600013)) else (if Nat.blt k 182 then (if Nat.blt k 181 then 0x31180000c006b2000030000580002c0000a000030000180001400006000030000280002c0000a0001d01da280001c0000a0016f0000380005c0000a00007000068000140000e000050000280000c00272000030000280000c001de00003000028000740000600005000018034fc00006000050000180004c0000600005000018000440000600011000018000140000600029000018000140000a00003002fd80000c0000a00003 else 0x1800014000060000700001800014000060000d00001800014000060000b0000180001400006000070000180002c00006013c30000180001c000060013d0000180004400006047fb000018000ec00006000130000180000c012aa000030004580000c0000a00003000cc80000c0000a000030000180001400006001fd0000180001400006000130296480000c0000e0000300de880000c04976000030000380000c0007a00003) else (if Nat.blt k 183 then 0x180003400006000050000180001c00006000050000180007c00006000050000180007400006000030000380000c19f9a000030000280000c03d42000030000280000c00076000030000280000c00026000030000280000c000e200003000028000140016a00007000098000140000a0000b0000e80000c0002e000030000380000c0003a000050000680002c000060003b0000180004400006000050000180001c000060baf1 else 0xdec8000140014e0000d0000880001400006000050000180001400006000030000280002c000060003500001800014000060035b0000180001400006000030000280000c0002e000030000280000c000220000b0000180001400006003d70000180001400016000030000180009400006000110000180000c00016000030000980001400006000070000b8000140000a000030001280000c000c2000030000280000c0000600005)))

private def divisorWitnessGroup23 (k : Nat) : Nat :=
  (if Nat.blt k 188 then (if Nat.blt k 186 then (if Nat.blt k 185 then 0x680000c00006000030000180073c00006000030003f80000c0004a000030007280000c00006000030001a80000c00016000030002180000c0000a000030000380001400006000030000280000c00006000050000280000c0021e000030000280000c3ba26000030000280000c0000e000030013580000c026920001d000018000140001a000030000280000c0264e000030000580000c0000a000050012c8000440000a00061 else 0x8a80000c0000e00071000028000a4000da000110000280000c0000a000030000580000c0000a000030000180001400016000030000280001c00006000030000280000c03526000030000280000c0000a00003003418002cc000060000700001800ee400006000110000280000c0001a000030000280000c00026000030000280000c00076000030000280000c0001a000030000280001400016000030000680000c0002200003) else (if Nat.blt k 187 then 0x180001400006000030000180451c0005e000050053d800a340000e00005000ba80000c0000a000030000380000c0000a000030000b8003ec0002200005000058013fc0000a000030000280000c00006000050000180007400006000050000180001c00006000050000180034c00006000050000180142400006000050000180001c00006000050000180001c00006000170000180001400006001e7000018000ac017f600003 else 0x180001c00006000030003680000c000c200003006e980000c000fe000650000580000c0000a00003000f980001c000060000b0000180001400006000070000180001400006000050000180000c0000a000030003080000c0000a000030000580000c0000a00003000018000140000600005000018000d400026000030000280011c0000a0000d0000980001c0000a0010d0000180001400006000950000180000c000060000d)) else (if Nat.blt k 190 then (if Nat.blt k 189 then 0x2fb280000c00086000030005f80000c0000a000030000980000c0000a000030000880000c0000a00013000018011a400006000070000180011c00006000070000180005c000060000b0000180009400006000170000180f2d400006000350013480000c00272000030000180000c000260000500001800014000060002f0000180001400006000110000180000c0000e000030000280000c00056000030000280000c0da1a00003 else 0x280000c00006000050005180000c00006001a3000018000340000600005000018058f400006000050000180000c0000a000030005980000c0000a0000300006800014000060002b0000180000c00016000030000980000c000060000d0000180005c00006000030000180001c00006000030001480000c000e2000030000f80000c000a6000030000180000c00006000030002980000c0000e000030000e80000c0000a00003) else (if Nat.blt k 191 then 0x280000c04942000030000280000c005ba000030000280000c0001600005000018000a400006000050000180000c0000a000030009c80000c02482000030003680000c0022a000030000880000c0003e000030000180003400006000110000180005c000060001f0001580000c0000a000030000380000c00022000030000380000c0008e000030000e80000c0003e000030000280000c03d8e000030000280000c0000e00003 else 0x5681a0ec000060001700001800014000060001f55f9780000c0000a000030000680000c0000a000030005180000c0000a000030000580000c0000a04be30000180005c000060008b0000180003400006000030000380000c002ea000030008080000c0000e00003000ae80001c00006000130000180001c000060000d0000180002c0000e000030000280000c0001a000030000380000c0060200005000018001ac0000600003)))

private def divisorWitnessGroup24 (k : Nat) : Nat :=
  (if Nat.blt k 196 then (if Nat.blt k 194 then (if Nat.blt k 193 then 0x28023a4000060000b0000180001c0496a000030000380000c00016000030016280000c00016000030000180001c00006000030067280000c0000e000030000180001c00006000110000180000c0000e000030000680000c00022000030000380000c0002600003000088000140043a00005000058000a400076000050000180028c00006000030007880000c0000a000050000280001c00016000030000380000c0001a00003 else 0x280000c00056000030000280000c0000e000030000280000c0000a000030000180000c0000a000030000380000c0000a000030001480002c0000e000050003880001c0005e000050000380005c0000a00011000038000140001a000030014680000c0000e000030046180003400006000050000181189400006000050000180002c00006000050000180003400006000050000180013c00006000030001580010c0000600003) else (if Nat.blt k 195 then 0x180001400006000070000180001400006000130000380005c00006000050000180001400006000130000180001c00006000050000180002c00006000050000380000c0000a00003000d280000c00006000030001580000c0000a000030002780000c0000a000030000580000c0000a000030001280000c0000a000030000980000c00076000030000380001c000060ff9d000018000440000e000030000280000c0001600003 else 0xe80004c0000a0003b000028000340000e000170000180074c00006000050000180000c0000a0001d000028000d400006000050000180002c00006000050000180007c00006000050000180000c0000a000030001e80000c000fe000030000380000c0000a000030004480000c0000a000030001d80000c0000600005000018000140000a00003002ed8000140031a000030000580000c0106600003000018000140000600029)) else (if Nat.blt k 198 then (if Nat.blt k 197 then 0x180004400006000050000180000c0000a000030000380000c0285e000030000880000c001c6000030000380000c000560000300be480000c00d5a000030000380000c0001a0000300c3380000c00006003ad0000180004c00006000070000180002c0000e000030004a80000c0000a000030000180001400006000070000180001400006000050000180002c0000600005003a58001ac0000a01517008eb8000a40007a00007 else 0x6080000c0000a000030000280000c0001a000030000280000c0000e000030000280005c00006000050000181a3fc0000600005000018004e400006000050000180000c0000a000030000380000c0000a000030000580000c0000a000030000680000c0000e000030000280000c00006000050000180002c00006000110000180000c000060000b0000280000c00006000050000180004400006000050000180001c0000600005) else (if Nat.blt k 199 then 0x2ea80000c0018e000030000b80011c00006002c50000180010c000060000d0000f80000c0000e00003000068000340001a000030000380000c00006000030000380000c00076000030000680000c0000e000030000e8003c40000600005000018000ec00006000050000180001c00006000050000180000c0000a000030011d80000c0000a000030000380000c0000a000030001780000c0000a0000300a1980000c0000a00003 else 0x380000c00026000030000580000c0000e000030000180004c00006000050000180010c00006002810000180cfac00016000030000280000c000220000d000018000d400006000050000180001c00006000050000f8000340000a000250000180001c00006000030000680001400006000030000280000c0000600047000018000440000600007000018000140000600007000018000140000a000030000380000c0000a00003)))

private def divisorWitnessGroup25 (k : Nat) : Nat :=
  (if Nat.blt k 204 then (if Nat.blt k 202 then (if Nat.blt k 201 then 0x180001400006000250040a80000c00272000030000580000c0004a000030000680001400006000070000180002c00006000050000180176c00006000050000180001c00006000050000980000c00052000030000280000c00392000030000280000c00016000030004a80000c0003e000030001e80000c03662000030000580000c000060001f0000180000c000060000b000018000940000a000030000380000c001ca00003 else 0x18000340000600003000028001b40000600007000018053540000600f470000380000c0001a00003003cf80000c00076000030000680000c0000a0000300e9c80000c0000a000030007280000c0000a000030000680004400006000050000180001c0000a0000300001800014000060000500001800014000060032b0000180001400006000070000880000c0000a00003000e080000c0000a00005000018000140000600007) else (if Nat.blt k 203 then 0x9d4080000c0000a000030000e80000c0000a000030007280000c0000600007000018000bc00006000070000180001400006000b50000180001400006000030000280000c0000e000030000280000c0002e000030000280000c00016000030000280000c0000e000030000280000c0004a000030000280000c0000a000030001480000c0135a000030000380000c00006000050000180005c00006000050000180002c0001a00005 else 0x18000340000600007000018004cc00006000130000180001c00006000030000e80018400006000070000189ee54000061165d0000180001c00006000130000180001400006000d30000180004400006000070000180016400006000030000e80001400006000670000180001c00006000050004e800014000060001700001800014000060000d0000180000c0000e00003000018000440000600c25000018000140001a00003)) else (if Nat.blt k 206 then (if Nat.blt k 205 then 0x18000140000600017000018000140000600005000018000d4000060006d00001802d1c00006000050000180001c0000a0000300027806cec00006000030002480000c00472000030017380000c000060000d00001801b4c0000600017000018006ec00006000050000180001c00006000050000180004c0003e000030000280000c0000e000030000280000c000060000d0000180001c000060000b0000180004c0000600007 else 0x680000c0000a000030060880000c0000e000030000280000c001ca000110000180001400006000290000180001c000061182700001800014000060000d0001280000c0002e000030000380000c0001a00003001bb8078040012e00005121a780000c0000e000030000680000c00016000030000380000c0093a000030025e80000c0000e000030000580000c0002e000030012f80000c0009200003000058088940000604f6d) else (if Nat.blt k 207 then 0x380000c00016000030000180001c00006000050000180000c0000a000030002380000c0000a000030000380000c00006000070000180001400006000030000380000c0012e00003001e880000c0000a00003000018000140000a006df000018000ac00006000030001280000c0000600017000018000f40000600003037e980000c00106000030000680000c0008e0000300a2680000c00052000030017c80000c0011200003 else 0x180014c004a20000d00001800014000060019100001800014000060a87d0000180001c0000a000030000180001400006000050000180028c00006000050000380000c0003e000030006f80000c0000e0000300e2780000c0aaa2000030000380000c0002e000050000180000c00006000030000280000c0008e000030000280000c0001a000030000280000c0000600005000018008e400006000110000180013c0000600003)))

private def divisorWitnessGroup26 (k : Nat) : Nat :=
  (if Nat.blt k 212 then (if Nat.blt k 210 then (if Nat.blt k 209 then 0x2180000c0000a000050000380000c00d46000030007d80000c0000a000030000680000c0000a000030001e80001c000060000b0000180001400006000070000180001400006000030000280000c00542000030000280000c0000e000030000280000c0050e000030000280000c00006000050000180002c00006000050000280002c001160000500012803a6c0000a0002f0014180001400016001e70000280004c0000a00003 else 0x8f780001c00006000030001480000c0000a000030000680001c00006000050000180004400006000050000180000c0000a000030000380000c0000a000030000585e08400006000050000180113c00006000070000280000c00026000030000280000c0000e000030000280001c0000600013000018000a4000060000d0000180001c00006000b30000180002c0000a00003004f580000c0000a000030000180002c0007a00003) else (if Nat.blt k 211 then 0x5a8000140000600049000018000140000e000030000380000c0007600003000058000440000e000030000b80000c00026000030000380000c000060000d0000180001c0001a000050000180003400006000350000380000c00e96000030000180001400006004a3000018000140000600013000018000140000600a31000018000140000600053000018000140000600003000028000ec00006000030000f80000c005ba00003 else 0x180000c00022000130000180000c0001600003000018013f400006000070000180002c00006000030000380000c0001a000030000980002c0000e000030000280000c00016000030000280000c00022000030000280000c0000e000050000180002c00006000070000181247c00006000130000180001c000060000b0000180713c00006000070000180159400006000030000380000c001d2000030000980000c0000e00003)) else (if Nat.blt k 214 then (if Nat.blt k 213 then 0x180001400006000030000280000c0000e000050000980001c00022000030000980000c0000e000050000180028c0000a00003000b080000c0000a000030000280000c00006000050000180014c00006000170000180009400006000050000180041c00006000050000180001c0000600005000018008cc00006000030000b80000c0097a0001d0000180000c00006000030000580002c0000600005000298000340000600007 else 0x180001c00006000050000180014c00006000050000180043400006000050000180000c0000a0000300001800014000060000700001800014000060001d000018000140000601f0d0000180001400056000030000280000c00502000050000180003400006000050000180000c0001a000030000e80000c0000e00007000018000140000600003000018000140000600003000028000140001a0003b00001800014000060040f) else (if Nat.blt k 215 then 0xb80002c0000a00089000018000140000600025000018000140000600007000018000140000600059000018000140000a000030000980000c0000a000030004180000c00022000030004a80000c0002e00003000018000140000600007000018000140000600003003da8000bc0000600005000018000a40000600005000018000f40002e0001f0000380000c0000600529000018000340000600013000018000140000600005 else 0x180001c0000600013000018037cc0000a000030000380000c00006000170000180001400006000070000180001400006000490000180001400006000350055e80031c00006000950000180002c000060002f0000180005c0000600003000238000740000a000030000380000c00006000170000280000c00086000030000280000c0000e00003000028021c40002e00011000028001940039a000050005680004c0002200005)))

private def divisorWitnessGroup27 (k : Nat) : Nat :=
  (if Nat.blt k 220 then (if Nat.blt k 218 then (if Nat.blt k 217 then 0x18000140003a000030000380000c0001a000030000380000c0005e0000300001800014000060000d0000180001400006000070000180001400006000030000280000c0001a000830000180001c000060001d0000380000c00006000070000580007c0000a000110019e80000c00006000130000180002c000060004f00001800a1c00006000030000b80002c0000e00005000038001c400022000030000380000c0003a00003 else 0x580000c0000e00003000b380019c00006000030000180001400006000030000280000c00296000050000180069400006000050000280000c00076000030000280000c000920000300001800014000060002f0000180001400022000030003380000c0000e002e3000018000140000e000030000880000c00016000030000380000c00236000030001480000c0000a000030000680000c0000a000030001e8000140000600011) else (if Nat.blt k 219 then 0x180022c0000600003009ab80000c0355a0006d0000180001c00006000e90000180002c00006000070000180000c00006000070000180002c0003a000030000380000c00022000030000280000c00766000030000280000c0000e000030000280000c0d1c200003000028002540000a0001f000018000f400006000170000180001c000060001f0000180004c000060001d0000180001c00006000050000180002c0002600003 else 0x180000c000fe000030000b80000c0002600003002ab80000c000ca000030001780000c000060007f0000180000c0005200003000018000140000600003000278000440000600f5b000018003c400006000170000180004400006000e50000180000c00006000110000980000c0005200003000158000140003e006d3000028000140291a0001f00002800124010d2000030000280000c00382000030000280000c0008e00003)) else (if Nat.blt k 222 then (if Nat.blt k 221 then 0x18000140000600335000088000740002e000050002980052c0001a001990000580001400056000050000180001c000060000500001801a7400006000070000180004c0162a000030000280000c00006000030000680000c00006000030000180001c000060001d00001800ff400006000030000280000c00026000030000380000c0000a000030000580000c0000a000030000280000c00006000050000180052c000060008b else 0x180001c0001600003287d580000c0014e00003000018000140000600005000018001940000a0000b0000180001c00006000350023f80001423aca0109100005800014017ba00005000068000a401526000050000280000c0006a0000d0000580001400332000030017a80f8240012e000030000280000c0000e000030000280000c0000e000030000b8000140000600007000018000bc000060000300001801594000060001d) else (if Nat.blt k 223 then 0x180000c0000a0000300001800014000060000d0000180001400006000030000580000c0000600011000018002d400006000030000580000c00022000030004480000c0000600007000018000d400006000490000180001c0000600011000018000bc00006000070000180000c00022000030000380001400006000030000280007400006000050000280000c0000e00005000018000bc00006000250002480000c0000a00005 else 0x1804c1c00006000070000180000c0000600007000018000a4000060000b000018001b400006000050000180000c00de2000030000880000c0046600003000018000340000600007022a080000c0000a000030000380000c0000a000030000180004400006000050000180000c0000a000030000880000c0000a000030000e80000c0000a000030000580000c000260000500001800b9c0000600005000018000940000600005)))

private def divisorWitnessGroup28 (k : Nat) : Nat :=
  (if Nat.blt k 228 then (if Nat.blt k 226 then (if Nat.blt k 225 then 0x180000c0000e00003000028001b400006000070008d80000c0000a000030000280000c0001a000030000280000c000060000500001800d7c00006000050000180000c0000a000030002c80000c0000e001c90000180000c08326000030000180000c00006000130000180005c0000600003000148000bc00006000250000180000c0000a000030000680000c000060016f0000180004c0000600007000018000340000600005 else 0xe80000c0002e000030000380000c000060000b0000e80000c0000e00003000b380000c00022000030000380000c0008e000030001480000c0000e000030000980001c000060001f00001800014000060968f00001800014000060000d0000280000c0000e00003000028003c400006000070000180002c00006000070000180001c000060000b000018000f40000600007000018001b40000600003000018511dc0000600059) else (if Nat.blt k 227 then 0x280000c0000a00003000018000140000600007000018000d40000600005000018090f400006000030000280000c00006000050000180000c0000a00003000018002d400006000030000280000c000d600005000018001ac00006000050000180000c0000a00003000b780000c0000a00e570000180012400006000030000280000c00022000030000380000c00006000030000380000c050ba000030001d80000c0000e00003 else 0x4a8000140000e000130001580001400016000430000180001400006000030000280000c0000e000030000680000c0000e00003000088000ac0000e000050000680001c0005e000050000380001400506003a9000038000140001a0000700009800014000060000b0000180005c000060022d00420800014000da000030000e80000c0000e000030000280000c0000e000030000680000c00006000170000180000c0000e00003)) else (if Nat.blt k 230 then (if Nat.blt k 229 then 0x280000c0014e000030000280000c000b200003027b680000c0000e000030000980000c0000600007000018000ac000060001f0000180001c00006000e50000180000c0000e0000500001801d4400006000050000180011c00006000050000180002c0000600005000018000d40000600005000018005d4000060009d0000380000c0000a0000300001800014000060003d0000180001c0000600005000018001ac0005e00007 else 0x3280000c0000e00003000018003a400006002ab0000180130400006000070000180001400006000170000180001400006000030000280000c0000e000030000280000c0016a000030000180001400006000030000180003400006000130000180001c0000607a9b0000180013c0000a000670000580004c0000a0000d000018000140000600003000028002cc000060000500001801d2c00006000050000280000c0000e00003) else (if Nat.blt k 231 then 0x180000c0000a000030028480005c00016000050000f8000440000a0001f00f0080001400016000110000680001400006000030028d80000c0001a000030000180000c00006000030000380000c00016000030000f80000c0000e00003003f580000c007f6000030000380000c0000a0000d000038000ec0000a00007000388027dc0000a000070092380000c0000a00003000058000140000606d7f000018000140035e00003 else 0x1800014026da000030000280000c0003e000110000180000c0000e000050000180004400006000050000180001c0000600005000018000440003e0000500f4a80025400006000030000880000c000060004f0000180000c00022002bd0000180001c00006000490000180000c0000e00003000088112f400026000050000580001c00006000050000180002c00006000030000380000c0000a000030000280000c000060006b)))

private def divisorWitnessGroup29 (k : Nat) : Nat :=
  (if Nat.blt k 236 then (if Nat.blt k 234 then (if Nat.blt k 233 then 0x1d8000140009e0000b0000280014c0000600007000018000d400006000030000580000c0016a000030006980000c0000e000350000180000c0000e000030000580000c01636000030000380000c00cf2000030011980000c0000e000030000280000c0000e000030000280000c0001a000030001280000c0000a000030000180004c000060009d0000180007400006000030000b80000c0000a000030000380000c0000600003 else 0x280000c0000e000030000280000c01cea000030000280000c0004a000170000180001400006000a70000180001400006000030000380000c0004a0003d0000180001c00006000030000b80000c0000e0000300009800014000060000300001800014000060000d00001800014000060000b0000180001400006000070000180001c000060000b000018000f4000060000700001800074000060000b0000680e62c0000a0013d) else (if Nat.blt k 235 then 0x180000c0000a000030000880000c0000a00003000218000340000600003005cd80000c0001a000030005a8002b40000600003000028006dc00006000030000180020c0000600003000f980000c00016000030000180001400006000fb00001800014000060000d0000380000c0000a000030000280000c0004a000030000280000c0000e000030000280000c0000e000030000280000c000d6000030000280000c002fe00003 else 0x18000140000a000030000e80175400006000050000180001c00006000030000b80000c00116000030003680000c0000a000030000380000c0000a0000b0000180001400006000050000180003400006000050000180000c0000a000030000280000c00006000050000380000c001a60000b0000180004c000060001100001800734000060007f0000180002c0000e000030018e80000c0000600003000018000440000600005)) else (if Nat.blt k 238 then (if Nat.blt k 237 then 0x280004c0000601ca30000e80000c00006000130000180056c00006019330000180000c0000e000050000980001c0000e000030000280000c6759e000030000280000c00016000030000680000c0000e00003000d280002c000060000b0000180001c0000a000030000380000c0000a000030000180000c0000600025000018000340000a0000300d5680000c0000a000030000b80001c000060000300001800014000060044f else 0x180001c00006000050000180029c000c2000030000880000c0000e0000302e6b80000c00006000070000180016400006000050000180000c000060000b0000180000c00026000030000380000c0012a0000300001800014000060003500001800014000060001d0000180000c0000e000030003380000c00076000030000380000c000060004f0000180003400006000050000180001c00006000050000180002c0000600005) else (if Nat.blt k 239 then 0x180000c00006000030000180000c00676000030001480000c00026000030000180000c000060005900001800434000060001300001800014000060000700001800014000060000d0000280000c0030a00003000028276940000600005000018000f400006000ef00001800d7c000060003d0000180012400006000470000180057400006003fd0000380000c0000e00003000068004340000600005000018000440000600005 else 0x180000c0000a000030000380000c0000a000030000180001400006002870000180001400006000050000180000c0000a000050000180002c00026000030000280000c0004a00003008cd80000c0001a000030000180000c00056004630000680000c002c2000030000f800014000060009d0000180000c00006000050000280001c000060000500001801d2c00006000050000180046400006000050000180001c0000600005)))

private def divisorWitnessGroup30 (k : Nat) : Nat :=
  (if Nat.blt k 244 then (if Nat.blt k 242 then (if Nat.blt k 241 then 0x180002c00006006850000180000c000c2000030000180002c000060000b0000180007400006000030000380000c00006000b50000180007400006000050000180000c0000a0008b0000180000c0006a000030000580000c0001a000030000180004c0000e000030000180001c000060000b0000180000c0000e000650000180046c00006000290000180001400006000030000380000c0000a000030000f80000c000b200005 else 0x280001c0001a0003500001800014000060001d00001800014000060003500001800014000060000d0000180001400006000070000180004c000060000d0000180001c000060004300001800124000060003d00001800014000060000b0000180001400006000050000180009400006000050000380001400006000050000180000c0000a000030000180001400006000130000180001c00006030fb000018001ac000060003b) else (if Nat.blt k 243 then 0x180002c0000600071000018000340000600049000018000440000600005000018000d400006000050000b80000c01e0e000050000180012400006000050000180004c000060472f000018000740012e0094f000018000140248e000070000180000c033560000300f4480000c0001a0016f0000180000c000060000b0032d80000c0000a000030000380000c0000a000030009b80000c0000a000030000280000c000b200003 else 0x880000c0000a000030000380001c0000600035000018527bc000060000700001800014000060003d0001a80000c0000a000030000180002c000060000d0000180000c016de000050000180003400006000050000180001c000060000500001814e7c00006000050000180003400006000050000180001c00006000050000180372400006000030000380000c0003a000030000180001c000060000500001800014000060001d)) else (if Nat.blt k 246 then (if Nat.blt k 245 then 0x380000c0093a00007000018000140035e000030000280000c0013a000030000280002c000060019900001800014000060001d0000180020c0000600017000018a95dc00022000030000380000c00016000030000180001c00006000070000180110c000060000d0000180001c00006001070000180002c00006000070000180000c0001a000030000380000c000060000b000018001ac00022000030000180004c0000a00003 else 0x280011c00006000050000180001400006000170000280002c0000e000650000180002c00006000050000180000c0000a000070000180001c00006000050000180014c00006000050000180002c00006000050000180001c000060000500001800dc400006000050000180038c00006000050000180007400006000050000280000c0001a000030000280000c00052000170000180001400006000030000280000c0002600003) else (if Nat.blt k 247 then 0x280000c0000a000030000280000c0000e0058f0000180001c00006000030000280000c00026000030000280000c0000e000030000280000c0000a000050000180004c0000600005000018007dc0000a000030000980000c0000a000030000380000c0000a000030003880000c0000a000030000180001400006000070000180001400006012af0000180000c0000e000030008680000c00006000070000180000c0002200003 else 0x180011c000060008b0000180002c000060051b0000180018400006000050000180811c00006000050000180092c00006000110000180002c00006000c50000180000c00006102290000180000c000060022d0000380000c00006000110000380000c00006000030000380000c0000600003001b980000c00016000030009c80000c00202000030002380000c0005200003000068000140000a000030717980000c0000a00003)))

private def divisorWitnessGroup31 (k : Nat) : Nat :=
  (if Nat.blt k 252 then (if Nat.blt k 250 then (if Nat.blt k 249 then 0x280000c0017e000030000280000c00026000030000280000c0000e000030000280000c03d12000030000280000c00b4e000130000180001c00006000050000180000c0000a000030000580000c0000a000030006280000c0000a000030040280000c0000a000030000180004c00006000050000180002c00006000050000180027400006000050000180001c00006000050000180000c0000a000030007480000c0000a00005 else 0x280000c0001a000030000280000c0005200003000e980000c0001a000030001d80000c000060002f0000380000c0000a000030005f80000c2343a000030000280000c0002e000030000280000c00006000110000180001c000060000b0000180000c0000e0000300001800044000060000b0000180001c00006000830000180000c00022000030000180009400006000030000180001c000060018d000018000340000600007) else (if Nat.blt k 251 then 0x380000c00006000170000180000c000060000d0005a80001400052000110000280002c002a2000ef000028000440000a000030000280000c000060000500001800fd4000060000500001800034000060001700001800014000060095f000018000140000a000070000180002c000060003b0000180001400006000030002180000c00006000070067880000c0000a000030000180001c00006022db000018000ac0000600003 else 0xdb980000c00022000030000280000c0bcd2000030000280001c00006000050000180002c00006000030000180001c0001600005001d080001c0000a0000d00003800014000060000700001825bec00006000430233c80000c000fe000030002380000c00016000030000e80000c00006000170000180007c0000600251000018000d40002e000030000280000c0000600005000018000140000600007000018008b40002200003)) else (if Nat.blt k 254 then (if Nat.blt k 253 then 0x180027400006000050000180000c0000a000030000b80000c0000a0000b000018000740000600003000ba80000c00086000030000580000c0002e000030000280000c0004a000030000280000c000160003d00001800094000060000700001800b3c000060004f000018031040000600005000018001ac0000600005000018000d400006000050000180003400006000050000180000cb4f16000030000680000c002fe00003 else 0x180001400006000110000180001400006000030000180002c0000600005000038000140567e0000300e0c80000c026da000030292280000c0007a00003000018000ac00006000170000280000c00006000030008a80000c00006000170000180133400006000250003680002c0000e000030000580000c0000600007000018000140000a000030000280000c00022000030000280000c0000a00003000018000140001600005) else (if Nat.blt k 255 then 0x280000c0013a000030000280000c000260001100001805c3c00006000030001280000c00022000030000180007400006000470000180004c000060000b0000180001c0000600025000018000ac000060000700001800694000060001d0000180001c000060061f0000180034c00006000070000180007c00006000170000180001c0000600005000018000740000600011000018473e4000060028d000018000ec000060000b else 0x580000c0000a000030000280000c00052000030000380000c000060001f0000180001c00006000030000280000c00006006110000180004400006000070000180001c00006001eb000a580000c0000e000030001280000c00026000030000380000c00006000070000e80000c0007a000030004e80000c00006000130000180001c02e660000300001800014000060000700001800014000d6000030000280000c0001600003)))

private def divisorWitnessGroup32 (k : Nat) : Nat :=
  (if Nat.blt k 260 then (if Nat.blt k 258 then (if Nat.blt k 257 then 0x280000c0066a000030000280002c00006000070000180007c00006000030000180004c0000600011000fb80000c0000e000030000b80000c00016000030000380000c10682000030000980000c0000e000030000580000c00bf6000030000380000c00006000030000380000c00006000350000180003400006000030000380000c027be000030000980000c0002200003001aa80000c0000a000030000180000c0000600003 else 0xb8002b40000a0002b0000580029c0000a0003d0005f80001400026000038323d80000c00332000030000e80000c0000a000030000380000c0000e00003076a080000c0000a000030021380000c0000a000030000380000c0000a000030000b80000c0002e000030000280000c0000600005000018006640000600005000018013fc00006000110000280000c00022000030000280000c0001a000030000280000c0000a00003) else (if Nat.blt k 259 then 0x180001400006000130000180002c00006000bf0000680000c000da000030000680000c0004a0000b0000180001c00006000030244b80000c0000e000030000580000c005f2000030000380000c000060001f0000380000c0000a000030000580000c0000a000030000e80000c0000a000030000380000c00116000030001d80000c0003a000030001480001c00006000030008680000c0001a000130000282d4040004a00061 else 0x18017ec00006000070000180000c0058a000030000380000c0001a000030000280000c0000e000030000280000c00006000050000180000c000060001100001800014000060bcd50000180001400006000070000680000c0000a0035b000018178b400006000050000580004400006000130000180001400006000070000180001400006000f1000018000140000600d21000018000140000600007000018000140000600017)) else (if Nat.blt k 262 then (if Nat.blt k 261 then 0x180001c00006024dd0000180003400006000070000180040400006000d30000180001c0000600095000018000340000a0001f00003800014000060001d0000180000c0009e000030000680000c00006000070000180028c00006000350000180002c000060001d000018000440000600003008cd80000c00016000030000280000c0138e000030000280000c007ae000030000280001c000060001700001800544000060000d else 0x180004400006000050000180010c00006000050000180004400006000050000180009400006000050000380000c0000a000030000680000c0000a000030000980001400006000050000180002c00006000050000180001c00006000030000580000c0004a00003000038000140000a000030000380000c0000a000030002780000c0000a000030007780000c0000a000030000380000c0000a000030008c80000c0000600013) else (if Nat.blt k 263 then 0x380000c0000a000030001780000c00006000050000180004400006000050000180011c00006000050000180004400006000030000580000c0000a0000d00001800014000060000500001800a4c00006000050000181b2440000e000030000b80000c00052000030000380000c0009e000030000980000c0000e000030003380000c0000a00003000018000140000600013000018000140000600005000018000f40000600005 else 0x280000c00376000030000280000c0023200003000038000ec000060000d0000180004c000060003b000018002b40000600005000018000ac00006000ad00001800124000060003d0000180004c00006000030001580000c0012e0000d0000180001c00006000030030f80000c0000e000030000b80000c0001a000050000680000c0000e000030000280000c00006000050000180001400006005a70000180000c0000a00003)))

private def divisorWitnessGroup33 (k : Nat) : Nat :=
  (if Nat.blt k 268 then (if Nat.blt k 266 then (if Nat.blt k 265 then 0x180001c00006000030000680002c00006000070004480000c00056000030002380000c000d6000030000680000c00052000030000b80000c000060002b0000180001400006000030000280000c0006a000030000280000c00016000170000180000c00f86000030056780000c022c6000030000180000c0050e000030000880000c0006a000030000680000c01786000030000180001c00006000030003080011c0001a00003 else 0x180000c0000a000030000680000c0000a000030000380000c0000a0000300001800014000060000d00001800014000060000700001800074000060000b0000380000c0000a000030008a80000c0000a000030000980007400006000a70000180191c000060009d00001800be400006000030000380000c00006000030000380000c0000a000030000180001400006000070000180000c0005e000050000180019c0000600005) else (if Nat.blt k 267 then 0x2980000c0000a000030000880000c0000a000030001a80000c0000a000030001780000c0000a00003000018000140000600059000018000140000a000030002380000c0000a000030007180000c0000600003000018000a400006000070000191dcd400006000a70000180001c00006000030002780000c0000e000030000880007400006000050000380000c0000a000030016780000c01b920000302d1480000c0000a0001d else 0x15800034000260000b00002800014000060005900001800014000060003b000018000140000600067000018001c40009e000030000280000c0003a000030000280000c00056000030000180001c00006000050000380058400026000030000380000c0000a00003000bd80000c0000a000030008080000c0000a0000300003800014000060009d0000280000c000e20002b000018000140000600007000018000140000a00003)) else (if Nat.blt k 270 then (if Nat.blt k 269 then 0x18000140000600043000018001fc0000a000030000380000c0000a00003000ba80000c0000a000050009e800014000160002900099800014000c20001d0000b800014000260000b000028efc5c0000600005000018000a400006000050000180030400006000050000180022c00006000050000180000c0000a0000300017800b7400006000130000980000c00006000070000180000c00006000070000180002c002ea00005 else 0x380001400006000110000180001400c0e000030000180355400006000290000180001400006000050000180372400006000050000180003400a4e000030000280000c00006000050000180003400006000050010580000c00006000050000180000c0000a000030000b80001400006000030000280000c0001a0001d0000b80000c00022000030004b80000c0000e000030000580000c0000a00003000538000140000600007) else (if Nat.blt k 271 then 0x1800014000060000700001800014000060000d00001800014000060000d0000180001400052000030000180000c00006000050000180020c0000e000030000180000c0000600c2f0000180000c00022000030000280000c00006000350000180001c00006000030002180000c0000e000050000180660400006000030000280000c0000e000030075c80000c000060000b00001800be400006000030000680002c0000600005 else 0x280001400006001910000180007400006000050000180004c00006000050000180000c0000a000e90000180001400006000070000180001400006000130000280000c0000a000030000580000c0000e00003049e380000c0001a000030000380001c0000600005000028000340000a000030000380000c0000a000030000280000c00026000030000280000c0001a000070000180001c000060011900001800014000060006b)))

private def divisorWitnessGroup34 (k : Nat) : Nat :=
  (if Nat.blt k 276 then (if Nat.blt k 274 then (if Nat.blt k 273 then 0x180000c004d600003000b380000c00052000030010580000c0008e000030000980000c000060000d000018004dc00006000030000180004c00006000050000180000c0000a000030000b80000c0000a00003000018000140001a0015b0000180001400006000030000280000c0043a000030000280073400006000050000180002c00006000050000180000c0000a00007001438000140000e003df0002480001401e0e00007 else 0x1780000c00026000030000380000c00016000030000180056c0000e000030000b80001c0005e017d500002800404000060021d000018000d400006000070000180000c00006001990000180000c0001a000050000380000c00026000030000880000c0000a000030483980000c0000a000030000180019c00006000050000180000c0003a000030000380000c0003a000030000180034c000060015d0000180806c0000600013) else (if Nat.blt k 275 then 0x380000c0003a00003000e080000c0000e000030000f80000c030aa000030000280000c0000a000030000180001400006000070000180001400006000170000180001400006000030002480001c0000a0000700798800014000060000b0000180000c000060000d000018006640004a000070000180009400006000030000280000c0000a000030000580000c0000a000030001d80000c00006000050000180000c0000a00003 else 0x980000c00016000030000180004c00006000030000380000c000060001d0000980000c0000a000030001480000c0000a0000308fc680000c0000a00003000018000140001a000030000180000c0000e000030000580000c000ca000030000180001c00006000170000180002c00006000070000180001400006000070000180000c0000a000030000e80000c0000a000030003580000c0000a0000300006806e440000600007)) else (if Nat.blt k 278 then (if Nat.blt k 277 then 0x180005c00006000050000180000c0000a000030000580000c0000a000030003880000c0000a000030fa9180000c00016000030000180029c00006000030000680000c0000a000030003380000c0000a000030000f80000c0000600005000018000340000600005000018000a4000060000700001800034000060002b0000180001c00006000050000880007c0000600005000018000440000600005000018000140000600003 else 0x2800044000060006b0000180002c00006000030001580000c000ca000030122680000c000061831100023800a4c2e7aa000030000380000c0d7c2000030014380025c00006000050000880000c0005e000030000180f16c00006000030000380000c0002e000030005980000c0000e00003000038008b400006000430000180001400006017f5000018000140000600007000018000140000e0000300c3380004c0000600005) else (if Nat.blt k 279 then 0x580000c0002e000030000280000c001e2000030000280000c00106000030000380000c00006000290000180018400006000030050980000c0000e000030000180002c00006000050000180000c0000a000030002980000c0000a00003000018000140000600011000018000140000600007000018000140000600011000018000140000602419000018003a400006000050000180000c000060000b0000180000c0001600003 else 0x18000140000e000030000180000c0012a000030000380000c0001a000030000180001c00006000430000180001400086010c10000280002c0003a0000d0000280000c0001a000030009280000c0000a000030000180000c0000e0001d0000180001400006000030011c80000c00016000030000180001c00006000030001e80000c0000e000030002c80000c00006000070000180000c00016000030000880002c0000a00003)))

private def divisorWitnessGroup35 (k : Nat) : Nat :=
  (if Nat.blt k 284 then (if Nat.blt k 282 then (if Nat.blt k 281 then 0x180000c000060083f0000180001400006000030000280000c000e20000300002800014000060001f0000180001400006003a9000018000140000600029000018000140000600003001b680000c0000a000030001280001c000060000b0000380000c00112000030000680000c0000a000030001280000c00006000070000180002c00006000050000180001c00006000050000180000c0000a00003000e08000140000600007 else 0x1800dc400006000050000180003400006000050000880000c0000600007000018000740002e00003000018001b400006000030000280000c00022000030000280000c0003e0000d00001800014000060033b000018000140003e000170000180002c00006000070000880000c00006000030000580000c000d6000030000280000c0002e001df000098002d400016000030000380000c000560001d000018001940000600007) else (if Nat.blt k 283 then 0x980003400016000050000b80019c02b2e00005000328000440000a000050001580000c00c8e000030005380000c0000600a67000018000140000600007000018000140000602afb00001800014000060001100001800014000060003b0000180001400006000070000380138409626000050000b80000c0001a000030000e8012c400006000070000180019c000060000b0000180001c00006000030000180001c000060000b else 0x180002c00006001070000180001c00006000030000f80000c00016000030000280000c01af2000030000280000c002ea000030000280000c0000e000030000280000c0002e000030000180000c00006000070000180000c0000a000030000380000c0000a000030000580000c0000a000030000380000c0000a000050000380000c001d2000030000180000c00006000030003580000c0068e0000300fc28000ac0004a00005)) else (if Nat.blt k 286 then (if Nat.blt k 285 then 0x4a4f80000c0000e000030000680000c00016000050000280000c37382000030000280000c0000a000030000880000c0000a000030000380000c0000a000030000880000c0000a0001300001800014000060001f0000280000c000d6000030000280000c0002e000030000580000c0007a000030000380000c000060009d0000180001c0000600abd000018002fc0000e000030019e80000c00016000030000380000c0000600007 else 0x580000c00006000030001e80000c0000e000030000580000c01bb6000030000380000c0002e019790000180001400006000030000290aac400006000110000180002c000060013d0000180004400006000250000180002c00006002230000180004400006000e30000180000c00006000030000180001400006000250000180001400006000050000180002c04382000050000180000c0000a00003000018000140002e00003) else (if Nat.blt k 287 then 0x280000c01d1e000030000280000c00022000030000280000c0001a000030000180000c0007a000030004b80000c0006a000030000380000c0003e000030000180001c000060001100001800014000060000700001800014000060001300001800014000060109d00001800014000060000700001800014000060002b0000180001400006000070000180001400006000050000b80000c0000a000030003080000c0000a00003 else 0x18000140000600017000018000140000a000030042980000c0000a000030000980000c0000a000030000b80000c0000a000030007d80000c05746000030000980000c00006000170000380000c00006012730000180007400006000170000180001c0000a000030000980000c0000a000030000380000c0000a00005000018001840000600005000018000440000600005000018005d4000ce000030000280000c0001600003)))

private def divisorWitnessGroup36 (k : Nat) : Nat :=
  (if Nat.blt k 292 then (if Nat.blt k 290 then (if Nat.blt k 289 then 0x3ee580000c0000a000030000f80000c0000a000030000580000c000060000d0000680000c001ca000e90b7628002d40000a0002f00005803d640000a0052700b5e800014000e2000130000880005c00016000030000280000c0000e000030000280000c00006000050000180007c00006000050000180001c00006000050000180001400006000290000180001400006000130000180001400006000e5000018000140002200003 else 0x280000c0012e0b34500001800014000064a741000018000140003e00005000018000a400006000050000180016400006000050000180001c0000600005000018000bc0000600005000038000340000600005000018000f4000060000b0000180001c0000600007000018000bc000060001f0000180001c000060000b0000180001400006000050000180001c00006000050000280000c00006000070000180007c0000600017) else (if Nat.blt k 291 then 0x180000c0000a000030bea680000c0000a000030000f80000c000260000d000018000a4000060001f00001800044000060000d00001800d1c000060000b0000180001400006000030000280000c000060000500001800044000060000d0000180010c00006002e30000180004400006000030001280000c0001a0007f0000180001c00006000e9000018000d4000060001300001800254000060000b0000280000c0a08a00003 else 0xb80000c000b2000030001780000c0008600003000018000140000e000030003380000c00016000030000f80000c000060000500006809ebc0002e000050000880004c0000a0001f0000280000c0000e000030000280000c000160000d0000180046c000060d77b0000180001c00006000030000980000c0000e000030001e80000c00006000070000180000c0000e000030000280000c0000600003000018000440000600007)) else (if Nat.blt k 294 then (if Nat.blt k 293 then 0x35180000c0001600003000018000140000e000030000280000c0022a000030000280000c00b32085b70000180001400006001150000180001c00006000050000180009400006000050000180000c0002e000030000280000c0004a000030000280000c0000e000030001d80000c0000a000030000380000c0000a00003000d280000c0000a000030011180000c0000a000030000280000c0003e000030000280000c0001a00003 else 0x17c80000c0000a000030000b80000c0000a000030000380317c00182000030000280000c0001a0000500001802d1c000060003b000018002b4000060000d0000180007400006000030001e80000c014ae0000b0000180003400006000050000180000c0000a00003006ff801b4c0000ab093f0000180001400006000070000180010c000060000d0000180005c00006000070000180009400006000030001280000c0000a00003) else (if Nat.blt k 295 then 0x280000c0000e000030000280000c0c412000030000280000c0008e000030000280000c0000e000030000280000c0003a000030000280000c0020e000030000280000c00006000050000280000c00016000030000280000c015ce000030000680000c0008600003000058000ac00006000050000180001400006000070000180001400006000050000180000c0000a000030000380000c0000a000030080180000c0000a00003 else 0x280003400006000070000180005c00006000030000380000c00026000030000280000c00b9e000030000280000c001c6000030000280000c00006000050000180004c0000600005000018000140000600025000018000140000a000050000180005c00006000050000180001c00006000050000180002c00006000050000180007400006000050000680000c0000a000030000380000c0000a000030003380000c0003e00003)))

private def divisorWitnessGroup37 (k : Nat) : Nat :=
  (if Nat.blt k 300 then (if Nat.blt k 298 then (if Nat.blt k 297 then 0xc84280000c00006000050000180001c00006000050000180145c00006000030000980000c0000e0000700001800014000060000d0000180001c0000600595000018000d4000060001d0000180005c000060000d000018000ec000060001d0000180002c00296000030000380000c00016000030001280000c0000e000030202e80000c00556000030011680000c00026000030006380000c0000600011000018000140000600003 else 0x1800014000060001d00001800014000060010f00001800574000060000b0000180000c0000e000030000880000c00092000030000580000c0001a00003000018000140000a000030000380001400026029050030f8000140000a000030017780000c0000a00003000fe80000c0000a000070000180001400006000070000180001400006000130000180001400006000050000180001c00016000030001280000c0000a00003) else (if Nat.blt k 299 then 0x280000c001ca000030000280000c02786000030000280000c0018a0226700001834e94000060000b0000180001c00006003130000180001400006000530000180001400006000050000180001c000060000500001807eec00006000050000180000c06a5a000030000180001c00006000f10000180059c0000600007000018002d40000a000031af0080000c0000a0000300001800014000060024100001800014000060016f else 0x180095c00006000030000680000c0008e000030000180004c000060004f00001800014000060000700001800014000060000d0000180001400006000110000380000c00016000030000180001c00006004090000180007400006000070000180001c000060000b0000180001c0000a000030000b80000c0000a000030000280000c0000e000030000280000c6dfde000030000280000c00016000030000280000c6cfd600003)) else (if Nat.blt k 302 then (if Nat.blt k 301 then 0x280000c0000e000030000280000c0009200003000018000140000600003000db80000c0000e00003001a380000c00016000030000380000c00006000df0000180001c000060000b0000180003400006000070000180000c0000600007000018000d400006000070000180022c00006000070000180001400006000030000580000c000060000700001800014000064d94b00001800434000060000300001803c94000060003b else 0x380030400006000030000180004c00006000050000180019c00006000050000180001c00006000050000180000c0000a000030000980000c0000a000030000380000c0000a000070000280001c0000a000070000580004c0000a000530000180001c0000600011000018001ac00006000070000180000c00022000030000380000c0003a000030000180001c00006000050000180037c00106000030000280000c117aa00003) else (if Nat.blt k 303 then 0x280000c00026000430000280000c002f6000030000280000c0001a000030000280019c0000a1d365000128000bc0000a000490002380001400a06000130000180000c0001a0002900001800014000060000b000018000140000600eed00001800014000060006b0000180001400006011ef0000180001400006000110000180000c0003a00003000028000ec00006002870000180000c000060000b0002c80000c001ca00003 else 0x180003400006000070000280000c0017e000030000280000c03556000030000280000c0005e000030000380000c0000a000050000180001c00006000050000180003400006000050000180004c00006000050000180001c0000600043000018009dc00006000070000180041c0000a000030000b80000c0000a00011000018000140000600003000018003bc0000600025000018000440000600013000038000140003a00003)))

private def divisorWitnessGroup38 (k : Nat) : Nat :=
  (if Nat.blt k 307 then (if Nat.blt k 305 then 0x45280000c0000a0000b0000180001400006000110000180001400006000070000180316c000060002b0000180001c00006000970000180022400006000070000180013c000060000b0000180278c00006000070000180001400006000070000180019c00006000050007280128c0000a0000b0000980000c033fa000030000280000c00106000030000680000c00006000170000180002c00006000590000180001c0000600035 else (if Nat.blt k 306 then 0x280005c00006002510000180000c00026000030000980001c00006000030003580000c000060013d0028a80004c00962000030000180001c000060000b0000180007c00266000030000280000c0000600005000018000ac00006000050000380000c0003a000030000580000c00022000030000380000c0709600003000028000d4000060000b000018000bc000060001d0000180004c000060003b0000180000c0000a00003 else 0x4180000c0006a000030000180046400006000030000580000c0000600065000018000d400006000030000580037c000060000500001802f3c00006000050000180000c0000a000050000180013c00006000050003880000c00026000030000380000c00006000110000180002c000060003d0000180000c00022000030000b80000c00016000030000e80000c0002200003000018003bc000060000b000018000440005600013)) else (if Nat.blt k 308 then 0x380000c0000a000030000880000c0000a000030000f80004c000060000300001800044000060008900001809214004ae000030001580000c0008e000030003280000c0000a000030000580000c0000a000030000980000c0000a000030000180090400eaa0163d00001800cd400006000130000180011c0000600003000018000f400006000030000280000c0000a000030028d80000c0000a000030012580004c0004a00003 else (if Nat.blt k 309 then 0x380000c00006000070000180002c00006005d1000018000440000600b030033f8001b40000a0001f000058000440000a0000d0000e8000a40000a00025000088000140000a000030005180000c0000a000130000280000c000c200003000b080000c00106000030000380000c000060000b0000180001c00006000030001480000c0002e000030022180000c0003e000030000280000c0000e000030000280000c0000a00003 else 0x6005ab0000180016400006000350000180001c000060002f0000180001c00006001eb0000180000c0000e000030000380000c0000a000030000980000c0000a000030000380000c0005e00003)))

def divisorWitness (i : Nat) : Nat :=
  let k := i / 64
  (((if Nat.blt k 152 then (if Nat.blt k 72 then (if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then divisorWitnessGroup0 k else divisorWitnessGroup1 k) else (if Nat.blt k 24 then divisorWitnessGroup2 k else divisorWitnessGroup3 k)) else (if Nat.blt k 48 then (if Nat.blt k 40 then divisorWitnessGroup4 k else divisorWitnessGroup5 k) else (if Nat.blt k 56 then divisorWitnessGroup6 k else (if Nat.blt k 64 then divisorWitnessGroup7 k else divisorWitnessGroup8 k)))) else (if Nat.blt k 112 then (if Nat.blt k 88 then (if Nat.blt k 80 then divisorWitnessGroup9 k else divisorWitnessGroup10 k) else (if Nat.blt k 96 then divisorWitnessGroup11 k else (if Nat.blt k 104 then divisorWitnessGroup12 k else divisorWitnessGroup13 k))) else (if Nat.blt k 128 then (if Nat.blt k 120 then divisorWitnessGroup14 k else divisorWitnessGroup15 k) else (if Nat.blt k 136 then divisorWitnessGroup16 k else (if Nat.blt k 144 then divisorWitnessGroup17 k else divisorWitnessGroup18 k))))) else (if Nat.blt k 232 then (if Nat.blt k 192 then (if Nat.blt k 168 then (if Nat.blt k 160 then divisorWitnessGroup19 k else divisorWitnessGroup20 k) else (if Nat.blt k 176 then divisorWitnessGroup21 k else (if Nat.blt k 184 then divisorWitnessGroup22 k else divisorWitnessGroup23 k))) else (if Nat.blt k 208 then (if Nat.blt k 200 then divisorWitnessGroup24 k else divisorWitnessGroup25 k) else (if Nat.blt k 216 then divisorWitnessGroup26 k else (if Nat.blt k 224 then divisorWitnessGroup27 k else divisorWitnessGroup28 k)))) else (if Nat.blt k 272 then (if Nat.blt k 248 then (if Nat.blt k 240 then divisorWitnessGroup29 k else divisorWitnessGroup30 k) else (if Nat.blt k 256 then divisorWitnessGroup31 k else (if Nat.blt k 264 then divisorWitnessGroup32 k else divisorWitnessGroup33 k))) else (if Nat.blt k 288 then (if Nat.blt k 280 then divisorWitnessGroup34 k else divisorWitnessGroup35 k) else (if Nat.blt k 296 then divisorWitnessGroup36 k else (if Nat.blt k 304 then divisorWitnessGroup37 k else divisorWitnessGroup38 k))))))) >>> (21 * (i % 64))) % 2097152

end ThreeFifth

namespace ThreeFifth

def properDivisor (p d : ℕ) : Bool := Nat.blt 1 d && Nat.blt d p && p % d == 0

def scanRow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, v, mask, off =>
    if mask == 0 then true else
      if mask % 2 == 0 then scanRow fuel (2*v) (mask/2) off
      else properDivisor (v-1) (divisorWitness off) && scanRow fuel (2*v) (mask/2) (off+1)

def rowOK (k : ℕ) := scanRow 48 (rowKey k) (rowBits k) (rowOffset k)

def rowGroup : ℕ → ℕ → Bool
  | 0, start => (List.range' start 64).all rowOK
  | height+1, start => rowGroup height start && rowGroup height (start+64*2^height)

theorem joinGroups {h a : ℕ} (lhs : rowGroup h a = true)
    (rhs : rowGroup h (a+64*2^h) = true) : rowGroup (h+1) a = true := by
  simp [rowGroup,lhs,rhs]

theorem group_spec {k} : ∀ h a, rowGroup h a = true →
    a ≤ k → k < a+64*2^h → rowOK k = true
  | 0, a, hh, lo, hi => by
    apply List.all_eq_true.mp hh
    refine List.mem_range'.mpr ⟨k-a,by simpa using (show k-a < 64 by norm_num at hi; omega),?_⟩
    simp only [one_mul]
    omega
  | h+1, a, hh, lo, hi => by
    rw [rowGroup, Bool.and_eq_true] at hh
    by_cases hl : k < a+64*2^h
    · exact group_spec h a hh.1 lo hl
    · apply group_spec h (a+64*2^h) hh.2 (by omega)
      rw [pow_succ] at hi
      omega

theorem scan_spec : ∀ fuel v mask off i, scanRow fuel v mask off = true →
    i < fuel → mask.testBit i = true → ¬ Nat.Prime (2^i*v-1)
  | 0, _, _, _, _, _, h, _ => by omega
  | f+1, v, mask, off, i, h, bound, bit => by
    simp only [scanRow] at h
    split at h
    · rename_i hm
      have h0 : mask = 0 := beq_iff_eq.mp hm
      simp [h0] at bit
    split at h
    · rename_i hm
      cases i with
      | zero =>
        have := Nat.mod_two_eq_one_iff_testBit_zero.mpr bit
        have := beq_iff_eq.mp hm
        omega
      | succ i =>
        rw [Nat.testBit_succ] at bit
        have hh := scan_spec f (2*v) (mask/2) off i h (by omega) bit
        simpa only [pow_succ, mul_assoc] using hh
    · rw [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [pow_zero, one_mul]
        intro hp
        have hd' : (1 < divisorWitness off ∧ divisorWitness off < v-1) ∧ (v-1) % divisorWitness off = 0 := by
          simpa only [properDivisor, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using h.1
        obtain ⟨⟨h1,h2⟩,hd⟩ := hd'
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
      | succ i =>
        rw [Nat.testBit_succ] at bit
        have hh := scan_spec f (2*v) (mask/2) (off+1) i h.2 (by omega) bit
        simpa only [pow_succ, mul_assoc] using hh

theorem unmarked (all : rowGroup 7 0 = true) {i w : ℕ} (hp : Nat.Prime (2^i*w-1)) :
    (blockedBits w).testBit i = false := by
  by_cases hw : rowKey (rowIndex w) = w
  · simp only [blockedBits, hw, beq_self_eq_true, if_true]
    have hkBound : rowIndex w < 4481 := Nat.mod_lt _ (by decide)
    have hr := group_spec 7 0 all (Nat.zero_le (rowIndex w)) (by norm_num; omega)
    by_cases hi : i < 48
    · apply Bool.eq_false_iff.mpr
      intro hb
      have hn := scan_spec 48 _ _ _ i hr hi hb
      rw [hw] at hn
      exact hn hp
    · have hsmall : rowBits (rowIndex w) < 2^48 := Nat.mod_lt _ (by decide)
      exact Nat.testBit_lt_two_pow (hsmall.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp [blockedBits,hw]

end ThreeFifth

namespace ThreeFifth

set_option maxHeartbeats 0 in
theorem rowBlock0 : rowGroup 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock1 : rowGroup 0 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock2 : rowGroup 0 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock3 : rowGroup 0 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock4 : rowGroup 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock5 : rowGroup 0 320 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock6 : rowGroup 0 384 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock7 : rowGroup 0 448 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock8 : rowGroup 0 512 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock9 : rowGroup 0 576 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock10 : rowGroup 0 640 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock11 : rowGroup 0 704 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock12 : rowGroup 0 768 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock13 : rowGroup 0 832 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock14 : rowGroup 0 896 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock15 : rowGroup 0 960 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock16 : rowGroup 0 1024 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock17 : rowGroup 0 1088 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock18 : rowGroup 0 1152 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock19 : rowGroup 0 1216 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock20 : rowGroup 0 1280 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock21 : rowGroup 0 1344 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock22 : rowGroup 0 1408 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock23 : rowGroup 0 1472 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock24 : rowGroup 0 1536 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock25 : rowGroup 0 1600 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock26 : rowGroup 0 1664 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock27 : rowGroup 0 1728 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock28 : rowGroup 0 1792 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock29 : rowGroup 0 1856 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock30 : rowGroup 0 1920 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock31 : rowGroup 0 1984 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock32 : rowGroup 0 2048 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock33 : rowGroup 0 2112 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock34 : rowGroup 0 2176 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock35 : rowGroup 0 2240 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock36 : rowGroup 0 2304 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock37 : rowGroup 0 2368 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock38 : rowGroup 0 2432 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock39 : rowGroup 0 2496 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock40 : rowGroup 0 2560 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock41 : rowGroup 0 2624 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock42 : rowGroup 0 2688 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock43 : rowGroup 0 2752 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock44 : rowGroup 0 2816 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock45 : rowGroup 0 2880 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock46 : rowGroup 0 2944 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock47 : rowGroup 0 3008 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock48 : rowGroup 0 3072 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock49 : rowGroup 0 3136 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock50 : rowGroup 0 3200 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock51 : rowGroup 0 3264 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock52 : rowGroup 0 3328 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock53 : rowGroup 0 3392 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock54 : rowGroup 0 3456 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock55 : rowGroup 0 3520 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock56 : rowGroup 0 3584 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock57 : rowGroup 0 3648 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock58 : rowGroup 0 3712 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock59 : rowGroup 0 3776 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock60 : rowGroup 0 3840 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock61 : rowGroup 0 3904 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock62 : rowGroup 0 3968 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock63 : rowGroup 0 4032 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock64 : rowGroup 0 4096 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock65 : rowGroup 0 4160 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock66 : rowGroup 0 4224 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock67 : rowGroup 0 4288 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock68 : rowGroup 0 4352 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock69 : rowGroup 0 4416 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock70 : rowGroup 0 4480 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock71 : rowGroup 0 4544 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock72 : rowGroup 0 4608 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock73 : rowGroup 0 4672 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock74 : rowGroup 0 4736 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock75 : rowGroup 0 4800 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock76 : rowGroup 0 4864 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock77 : rowGroup 0 4928 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock78 : rowGroup 0 4992 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock79 : rowGroup 0 5056 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock80 : rowGroup 0 5120 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock81 : rowGroup 0 5184 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock82 : rowGroup 0 5248 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock83 : rowGroup 0 5312 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock84 : rowGroup 0 5376 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock85 : rowGroup 0 5440 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock86 : rowGroup 0 5504 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock87 : rowGroup 0 5568 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock88 : rowGroup 0 5632 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock89 : rowGroup 0 5696 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock90 : rowGroup 0 5760 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock91 : rowGroup 0 5824 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock92 : rowGroup 0 5888 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock93 : rowGroup 0 5952 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock94 : rowGroup 0 6016 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock95 : rowGroup 0 6080 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock96 : rowGroup 0 6144 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock97 : rowGroup 0 6208 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock98 : rowGroup 0 6272 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock99 : rowGroup 0 6336 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock100 : rowGroup 0 6400 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock101 : rowGroup 0 6464 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock102 : rowGroup 0 6528 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock103 : rowGroup 0 6592 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock104 : rowGroup 0 6656 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock105 : rowGroup 0 6720 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock106 : rowGroup 0 6784 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock107 : rowGroup 0 6848 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock108 : rowGroup 0 6912 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock109 : rowGroup 0 6976 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock110 : rowGroup 0 7040 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock111 : rowGroup 0 7104 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock112 : rowGroup 0 7168 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock113 : rowGroup 0 7232 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock114 : rowGroup 0 7296 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock115 : rowGroup 0 7360 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock116 : rowGroup 0 7424 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock117 : rowGroup 0 7488 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock118 : rowGroup 0 7552 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock119 : rowGroup 0 7616 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock120 : rowGroup 0 7680 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock121 : rowGroup 0 7744 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock122 : rowGroup 0 7808 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock123 : rowGroup 0 7872 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock124 : rowGroup 0 7936 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock125 : rowGroup 0 8000 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock126 : rowGroup 0 8064 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock127 : rowGroup 0 8128 = true := by decide +kernel

theorem allRows : rowGroup 7 0 = true :=
  (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock0 rowBlock1) (joinGroups rowBlock2 rowBlock3)) (joinGroups (joinGroups rowBlock4 rowBlock5) (joinGroups rowBlock6 rowBlock7))) (joinGroups (joinGroups (joinGroups rowBlock8 rowBlock9) (joinGroups rowBlock10 rowBlock11)) (joinGroups (joinGroups rowBlock12 rowBlock13) (joinGroups rowBlock14 rowBlock15)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock16 rowBlock17) (joinGroups rowBlock18 rowBlock19)) (joinGroups (joinGroups rowBlock20 rowBlock21) (joinGroups rowBlock22 rowBlock23))) (joinGroups (joinGroups (joinGroups rowBlock24 rowBlock25) (joinGroups rowBlock26 rowBlock27)) (joinGroups (joinGroups rowBlock28 rowBlock29) (joinGroups rowBlock30 rowBlock31))))) (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock32 rowBlock33) (joinGroups rowBlock34 rowBlock35)) (joinGroups (joinGroups rowBlock36 rowBlock37) (joinGroups rowBlock38 rowBlock39))) (joinGroups (joinGroups (joinGroups rowBlock40 rowBlock41) (joinGroups rowBlock42 rowBlock43)) (joinGroups (joinGroups rowBlock44 rowBlock45) (joinGroups rowBlock46 rowBlock47)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock48 rowBlock49) (joinGroups rowBlock50 rowBlock51)) (joinGroups (joinGroups rowBlock52 rowBlock53) (joinGroups rowBlock54 rowBlock55))) (joinGroups (joinGroups (joinGroups rowBlock56 rowBlock57) (joinGroups rowBlock58 rowBlock59)) (joinGroups (joinGroups rowBlock60 rowBlock61) (joinGroups rowBlock62 rowBlock63)))))) (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock64 rowBlock65) (joinGroups rowBlock66 rowBlock67)) (joinGroups (joinGroups rowBlock68 rowBlock69) (joinGroups rowBlock70 rowBlock71))) (joinGroups (joinGroups (joinGroups rowBlock72 rowBlock73) (joinGroups rowBlock74 rowBlock75)) (joinGroups (joinGroups rowBlock76 rowBlock77) (joinGroups rowBlock78 rowBlock79)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock80 rowBlock81) (joinGroups rowBlock82 rowBlock83)) (joinGroups (joinGroups rowBlock84 rowBlock85) (joinGroups rowBlock86 rowBlock87))) (joinGroups (joinGroups (joinGroups rowBlock88 rowBlock89) (joinGroups rowBlock90 rowBlock91)) (joinGroups (joinGroups rowBlock92 rowBlock93) (joinGroups rowBlock94 rowBlock95))))) (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock96 rowBlock97) (joinGroups rowBlock98 rowBlock99)) (joinGroups (joinGroups rowBlock100 rowBlock101) (joinGroups rowBlock102 rowBlock103))) (joinGroups (joinGroups (joinGroups rowBlock104 rowBlock105) (joinGroups rowBlock106 rowBlock107)) (joinGroups (joinGroups rowBlock108 rowBlock109) (joinGroups rowBlock110 rowBlock111)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock112 rowBlock113) (joinGroups rowBlock114 rowBlock115)) (joinGroups (joinGroups rowBlock116 rowBlock117) (joinGroups rowBlock118 rowBlock119))) (joinGroups (joinGroups (joinGroups rowBlock120 rowBlock121) (joinGroups rowBlock122 rowBlock123)) (joinGroups (joinGroups rowBlock124 rowBlock125) (joinGroups rowBlock126 rowBlock127)))))))

end ThreeFifth

namespace ThreeFifth

/-- Enumerate the powers of two for which `2^i*w-1` belongs to the interval. -/
def shifts (lo hi w : ℕ) : List ℕ :=
  let a := (lo / w).log2 + 1
  let b := (hi / w).log2 + 1
  (List.range' a (b-a)).map (fun i => 2^i*w-1)

def rootClass (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1

def lower (prior s pi : ℕ) : ℕ :=
  max prior (244*s / (486*pi - 244*s) + 1)

def forFactors (hi : Nat) (k : Nat → Bool) : List Nat → Nat → Bool
  | [], v => k v
  | c::cs, v =>
    forFactors hi k cs v && (if Nat.blt hi (v*c) then true else forFactors hi k cs (v*c))

def scanSuccessors (O : List Nat) (s lo hi : Nat) (seen : Bool) (k : Nat → Bool) : Bool :=
  (List.range 6).all fun j =>
    let t := 3^j
    if t*s % 729 == 0 then true else
      let reserved := t*s % 243 == 0 && !seen
      if reserved && Nat.blt hi 4194305 then true else
        forFactors (hi/(2*t)) (fun d =>
          let w := t*d
          if reserved then
            let q := 2*w-1
            !(rootClass q && Nat.ble lo q && Nat.blt q hi) || k q
          else
            let a := (lo/w).log2+1
            let b := (hi/w).log2+1
            let mask := blockedBits w
            (List.range' a (b-a)).all (fun e => mask.testBit e || k (2^e*w-1))) O 1


/-- For each prefix, split on the least still missing prime. Only a proper
factor or a repeated element may skip a candidate in the certified interval. -/
def verify : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, O, prior, s, pi, seen =>
    if upOkA pi s then true else
    if prefixMass s < targetMass pi then
      let lo := lower prior s pi
      let hi := upper O.length (ledgerLeftA s) s pi
      lo ≥ hi || scanSuccessors O s lo hi seen fun q =>
        q == 3 || q == 31 || q == 61 ||
          verify fuel (q :: O.filter (fun c => (q+1) % c != 0))
            (q+1) ((q+1)*s) (q*pi) (seen || rootClass q)
    else false

end ThreeFifth

namespace ThreeFifth

/-- The bounded product traversal visits every admissible subproduct. -/
theorem factors_all (N : ℕ) (k : ℕ → Bool) : ∀ (O : List ℕ) (v d : ℕ),
    0 < v → 0 < d → d ∈ subProdsLe N O → v*d ≤ N → forFactors N k O v = true → k (v*d) = true
  | [], v, d, _, _, hd, _, hc => by
    have he : d=1 := List.mem_singleton.mp hd
    simpa [he,forFactors] using hc
  | c::cs, v, d, hv, hdpos, hd, hle, hc => by
    rw [forFactors, Bool.and_eq_true] at hc
    rw [subProdsLe, List.mem_append] at hd
    rcases hd with h | h
    · exact factors_all N k cs v d hv hdpos h hle hc.1
    · obtain ⟨⟨u,hu,rfl⟩,_⟩ := (show (∃ u ∈ subProdsLe N cs, c*u=d) ∧ _ from by
        simpa only [List.mem_filter,List.mem_map] using h)
      have hc0 : 0 < c := Nat.pos_of_mul_pos_right hdpos
      have hu0 : 0 < u := Nat.pos_of_mul_pos_left hdpos
      have hvc : v*c ≤ N := (Nat.le_mul_of_pos_right (v*c) (by omega : 0<u)).trans (by simpa only [Nat.mul_assoc] using hle)
      have hcall : forFactors N k cs (v*c) = true := by
        simpa [Nat.blt_eq,not_lt_of_ge hvc] using hc.2
      simpa only [Nat.mul_assoc] using factors_all N k cs (v*c) u
        (Nat.mul_pos hv hc0) hu0 hu (by simpa only [Nat.mul_assoc] using hle) hcall


private theorem shifted {p w i lo hi : ℕ} (hw : 0 < w) (hi1 : 1 ≤ i)
    (he : p+1 = 2^i*w) (hl : lo ≤ p) (hu : p < hi) : p ∈ shifts lo hi w := by
  have hlow : (lo/w).log2 < i := by
    by_cases h : lo/w = 0
    · simp only [h, Nat.log2_zero]; omega
    · apply (Nat.log2_lt h).mpr
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      omega
  have hhigh : 2^i ≤ hi / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hhi : i ≤ (hi/w).log2 := (Nat.le_log2 (by
    have : 0 < 2^i := by positivity
    omega)).mpr hhigh
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range'.mpr ⟨i-((lo/w).log2+1), by omega, ?_⟩, by omega⟩
  simp only [one_mul]
  omega

private theorem largeRoot (p : ℕ) (h3 : p % 3 = 2) (hm : p % 2097152 = 1) : 4194305 ≤ p := by omega


theorem scan_accepted {m p lo hi : ℕ} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m)
    (hs : St P X Y p) (hp : p ∈ P) (hn : p ∉ X) (hl : lo ≤ p) (hu : p < hi)
    (accept : ℕ → Bool)
    (ok : scanSuccessors (opens X) (succProd X) lo hi (X.any rootClass) accept = true) :
    accept p = true := by
  obtain ⟨i,j,d,hi1,hj,hd,hw,hshape,hbudget⟩ := factorShape C hs hp hn hu
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left hw
  have hlim : 1*d ≤ hi / (2*3^j) := by
    rw [one_mul]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h2 := Nat.mul_le_mul_right (3^j*d) (show 2^1 ≤ 2^i from Nat.pow_le_pow_right (by decide) hi1)
    calc d*(2*3^j) = 2*(3^j*d) := by ring
         _ ≤ _ := h2
         _ ≤ hi := by omega
  have hjok := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [beq_iff_eq, hbudget, if_false] at hjok
  by_cases hfull : (3^j*succProd X) % 243 = 0 ∧ X.any rootClass = false
  · obtain ⟨rfl,h3,hmod⟩ := spent C hs hp hn hshape hi1 hfull.1 hfull.2
    have hhi : ¬hi < 4194305 := not_lt_of_ge ((largeRoot p h3 hmod).trans hu.le)
    have eq : 2*(3^j*d)-1 = p := by
      simpa only [pow_one, Nat.add_sub_cancel] using congrArg (fun a : ℕ => a-1) hshape.symm
    have root : rootClass p = true := by simp [rootClass,h3,hmod]
    simp only [hfull.1,hfull.2,beq_self_eq_true,Bool.not_false,Bool.true_and,
      Nat.blt_eq, hhi, if_false, if_true] at hjok
    have ans := factors_all _ _ _ 1 d (by decide) hdpos hd hlim hjok
    have pl : Nat.ble lo p = true := by rwa [Nat.ble_eq]
    have pu : Nat.blt p hi = true := by rwa [Nat.blt_eq]
    simpa [eq,root,pl,pu] using ans
  · have hr : ((3^j * succProd X) % 243 == 0 && !(X.any rootClass)) = false := by
      apply Bool.eq_false_iff.mpr
      simpa using hfull
    simp only [hr,Bool.false_and,Bool.false_eq_true,if_false] at hjok
    have ans := factors_all _ _ _ 1 d (by decide) hdpos hd hlim hjok
    simp only [one_mul] at ans
    have sh := shifted hw hi1 hshape hl hu
    obtain ⟨k,hk,he⟩ := List.mem_map.mp sh
    have passed := List.all_eq_true.mp ans k hk
    rw [Bool.or_eq_true] at passed
    rcases passed with bad | good
    · have prime : (2^k*(3^j*d)-1).Prime := he ▸ (C.hP p hp).1
      have nb := unmarked allRows prime
      simp [nb] at bad
    · exact he ▸ good

private theorem lower_le {m p prior : ℕ} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m) (hs : St P X Y p) (hp : p ∈ P) (hx : p ∉ X) (hprior : prior ≤ p) :
    lower prior (succProd X) X.prod ≤ p := by
  have hu : upOk (p::X) = false := by
    apply Bool.eq_false_iff.mpr
    exact up_kill C (incl hs hp hx)
  have hu0 : upOk X = false := Bool.eq_false_iff.mpr (up_kill C hs)
  have lt_of_ble (a b : ℕ) (h : Nat.ble a b = false) : b < a := by
    by_contra! hle
    have ht : Nat.ble a b = true := by rwa [Nat.ble_eq]
    simp_all
  have hu1 := lt_of_ble _ _ hu
  have hu2 := lt_of_ble _ _ hu0
  change 244*((p+1)*succProd X) < 2*243*(p*X.prod) at hu1
  let v := 244 * succProd X
  let t := 486 * X.prod
  have hv : v < t := by simpa [v,t] using hu2
  have hh : v*(p+1) < t*p := by
    calc
      _ = 244*((p+1)*succProd X) := by dsimp [v]; ring
      _ < 2*243*(p*X.prod) := hu1
      _ = t*p := by dsimp [t]; ring
  have hrs : t*p = (t-v)*p+v*p := by rw [← Nat.add_mul, Nat.sub_add_cancel hv.le]
  have hsplit : v*(p+1) = v*p+v := by ring
  have hd : v / (t-v) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm p]; omega)
  exact max_le hprior (Nat.succ_le_of_lt hd)

private theorem nextOpen {m p prior : ℕ} {P : Finset ℕ} {X : List ℕ}
    (C : Ctx P m) (hs : St P X [3] p) (hp : p ∈ P) (hn : p ∉ X) (hp31 : p ≠ 31)
    (hp61 : p ≠ 61) (prior_le : prior ≤ p) (past : ∀ x ∈ X, x=31 ∨ x=61 ∨ x<prior) :
    opens (p::X) = p :: (opens X).filter (fun c => (p+1) % c != 0) := by
  have pp := (C.hP p hp).1
  have p2 := (C.hP p hp).2
  have pod := pp.eq_two_or_odd.resolve_left p2
  have nd : ∀ x ∈ p::X, ¬ p ∣ x+1 := by
    intro x hx h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp h)
    rcases past x hx with rfl | rfl | hxlt
    · have h32 : p ∣ 2^5 := h
      exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h32))
    · have h62 : p ∣ 2*31 := h
      rcases pp.dvd_mul.mp h62 with h | h
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      · exact hp31 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp h)
    · have hxodd := (C.hP x (hs.1 x hx)).1.eq_two_or_odd.resolve_left (C.hP x (hs.1 x hx)).2
      have := Nat.le_of_dvd (Nat.succ_pos _) h
      omega
  have ha : (p::X).all (fun x => (x+1) % p != 0) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact bne_iff_ne.mpr (fun h => nd x hx (Nat.dvd_of_mod_eq_zero h))
  simp [opens_cons, opensCons, hp61, ha]

theorem verify_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (fuel : ℕ) (X : List ℕ) (prior : ℕ), 31 ∈ X → 61 ∈ X →
    (∀ x ∈ X, x=31 ∨ x=61 ∨ x<prior) →
    verify fuel (opens X) prior (succProd X) X.prod (X.any rootClass) = true →
    St P X [3] prior → False
  | 0, _, _, _, _, _, test, _ => by cases test
  | fuel+1, X, prior, h31,h61,past,test,hs => by
    classical
    rw [verify] at test
    split at test
    · rename_i excess
      exact up_kill C hs excess
    split at test
    · rename_i gap
      let lo := lower prior (succProd X) X.prod
      let hi := upper (opens X).length (ledgerLeftA (succProd X)) (succProd X) X.prod
      have closes : lowOk X hi = true := upper_closes (opens X) gap
      have hex : ∃ q, q ∈ P ∧ q ∉ X := by
        by_contra! no
        exact low_kill C (N:=hi) ⟨hs.1,hs.2.1,hs.2.2.1,fun p hp _ => no p hp⟩ closes
      let p := Nat.find hex
      obtain ⟨hp,hx⟩ : p ∈ P ∧ p ∉ X := Nat.find_spec hex
      have least (q) (hq : q ∈ P) (hqX : q ∉ X) : p ≤ q := Nat.find_min' hex ⟨hq,hqX⟩
      have hst : St P X [3] p :=
        ⟨hs.1,hs.2.1,hs.2.2.1,fun q hq hlt => by_contra fun n => (not_lt_of_ge (least q hq n)) hlt⟩
      have ps : prior ≤ p := le_of_not_gt fun h => hx (hs.2.2.2 _ hp h)
      have pl : lo ≤ p := lower_le C hst hp hx ps
      have pu : p < hi := by
        by_contra! h
        exact low_kill C (N:=hi) ⟨hs.1,hs.2.1,hs.2.2.1,fun q hq hq' =>
          hst.2.2.2 _ hq (lt_of_lt_of_le hq' h)⟩ closes
      change (decide (lo ≥ hi) || _) = true at test
      rw [Bool.or_eq_true] at test
      rcases test with h | allCandidates
      · have := of_decide_eq_true h
        omega
      have next := scan_accepted C hst hp hx pl pu _ allCandidates
      have n3 : p ≠ 3 := fun eq => hs.2.2.1 p (by simp [eq]) hp
      have n31 : p ≠ 31 := fun eq => hx (eq ▸ h31)
      have n61 : p ≠ 61 := fun eq => hx (eq ▸ h61)
      simp only [beq_eq_false_iff_ne.mpr n3, beq_eq_false_iff_ne.mpr n31, beq_eq_false_iff_ne.mpr n61,
        Bool.false_or] at next
      have fresh := incl hst hp hx
      have st' : St P (p::X) [3] (p+1) := by
        refine ⟨fresh.1,fresh.2.1,fresh.2.2.1,fun q hq hq' => ?_⟩
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (hst.2.2.2 _ hq (by omega))
      apply verify_sound C fuel (p::X) (p+1) (List.mem_cons_of_mem _ h31) (List.mem_cons_of_mem _ h61) _ _ st'
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact Or.inr (Or.inr (by omega))
        · rcases past x hx' with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by omega))
      · rw [nextOpen C hst hp hx n31 n61 ps past]
        simpa only [succProd, List.map_cons, List.prod_cons, List.any_cons, Bool.or_comm] using next
    · cases test

end ThreeFifth

namespace ThreeFifth

/-- Check one layer, given a test for its strictly longer prefixes. -/
def layer (go : List ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (O : List ℕ) (prior s pi : ℕ) (seen : Bool) : Bool :=
  if upOkA pi s then true else
  if prefixMass s < targetMass pi then
    let lo := lower prior s pi
    let hi := upper O.length (ledgerLeftA s) s pi
    lo ≥ hi || scanSuccessors O s lo hi seen fun q =>
      q == 3 || q == 31 || q == 61 ||
        go (q :: O.filter (fun c => (q+1) % c != 0))
          (q+1) ((q+1)*s) (q*pi) (seen || rootClass q)
  else false

structure Boundary where
  fuel : ℕ
  prior : ℕ
  pi : ℕ
  mass : ℕ
  opened : List ℕ
  rootSeen : Bool

def Boundary.valid (c : Boundary) : Prop :=
  verify c.fuel c.opened c.prior c.mass c.pi c.rootSeen = true

def hit (c : Boundary) (f : ℕ) (O : List ℕ) (n s pi : ℕ) (seen : Bool) : Bool :=
  c.fuel == f && c.prior == n && c.pi == pi && c.mass == s && c.rootSeen == seen && c.opened == O

def sectionCheck (cuts : List Boundary) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | f+1, O, n, s, pi, seen =>
    cuts.any (fun c => hit c (f+1) O n s pi seen) || layer (sectionCheck cuts f) O n s pi seen

private theorem forFactors_mono (N : ℕ) {a b : ℕ → Bool} (h : ∀ q, a q = true → b q = true) :
    ∀ O v, forFactors N a O v = true → forFactors N b O v = true
  | [], v, hs => h v hs
  | c::O, v, hs => by
    rw [forFactors, Bool.and_eq_true] at hs ⊢
    refine ⟨forFactors_mono N h O v hs.1,?_⟩
    split
    · rfl
    · rename_i hn
      exact forFactors_mono N h O _ (by simpa [hn] using hs.2)

private theorem scan_mono (O : List ℕ) (s lo hi : ℕ) (seen : Bool)
    {a b : ℕ → Bool} (h : ∀ q, a q = true → b q = true) :
    scanSuccessors O s lo hi seen a = true → scanSuccessors O s lo hi seen b = true := by
  intro ok
  apply List.all_eq_true.mpr
  intro j hj
  have p := List.all_eq_true.mp ok j hj
  dsimp only at p ⊢
  split
  · rfl
  · rename_i hn
    rw [if_neg hn] at p
    split
    · rfl
    · rename_i hskip
      rw [if_neg hskip] at p
      refine forFactors_mono _ (fun d => ?_) O 1 p
      try dsimp only
      split
      · intro hp
        rw [Bool.or_eq_true] at hp ⊢
        exact hp.imp_right (h _)
      · intro hp
        apply List.all_eq_true.mpr
        intro e he
        have he' := List.all_eq_true.mp hp e he
        rw [Bool.or_eq_true] at he' ⊢
        exact he'.imp_right (h _)

private theorem layer_mono {a b : List ℕ → ℕ → ℕ → ℕ → Bool → Bool}
    (h : ∀ O n s pi r, a O n s pi r = true → b O n s pi r = true)
    (O : List ℕ) (n s pi : ℕ) (r : Bool) :
    layer a O n s pi r = true → layer b O n s pi r = true := by
  unfold layer
  split
  · exact id
  split
  · simp only [Bool.or_eq_true]
    intro hh
    rcases hh with hl | ha
    · exact Or.inl hl
    · refine Or.inr (scan_mono _ _ _ _ _ (fun q hq => ?_) ha)
      rw [Bool.or_eq_true] at hq ⊢
      exact hq.imp_right (h _ _ _ _ _)
  · exact id

private theorem finishSection (cuts : List Boundary) (hcut : ∀ c ∈ cuts, c.valid) :
    ∀ f O n s pi r, sectionCheck cuts f O n s pi r = true → verify f O n s pi r = true
  | 0, _, _, _, _, _, h => h
  | f+1, O, n, s, pi, r, h => by
    rw [sectionCheck, Bool.or_eq_true] at h
    rcases h with hitCut | recursive
    · obtain ⟨c,hc,he⟩ := List.any_eq_true.mp hitCut
      obtain ⟨f',n',pi',s',O',r'⟩ := c
      simp only [hit, Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
      exact hcut _ hc
    · change layer (verify f) O n s pi r = true
      exact layer_mono (finishSection cuts hcut f) O n s pi r recursive

theorem checkBoundary {c : Boundary} {cuts : List Boundary}
    (h : sectionCheck cuts c.fuel c.opened c.prior c.mass c.pi c.rootSeen = true)
    (hc : ∀ x ∈ cuts, x.valid) : c.valid :=
  finishSection cuts hc _ _ _ _ _ _ h

end ThreeFifth

namespace ThreeFifth


/-- Each saved boundary in this list already has a certificate. -/
def ValidCuts (cuts : List Boundary) : Prop := ∀ c ∈ cuts, c.valid

theorem emptyCuts : ValidCuts [] := fun _ h => (List.not_mem_nil h).elim

theorem addCut {c : Boundary} {cuts : List Boundary} (h : c.valid) (hs : ValidCuts cuts) :
    ValidCuts (c :: cuts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem closeCuts {c : Boundary} {cuts : List Boundary} (hs : ValidCuts cuts)
    (h : sectionCheck cuts c.fuel c.opened c.prior c.mass c.pi c.rootSeen = true) :
    c.valid := checkBoundary h hs

def prefix0 : Boundary :=
  ⟨56, 18, 14626885, 23998464, [17, 13, 5], false⟩

def prefix1 : Boundary :=
  ⟨52, 48, 13446747479165, 25680276357120, [47, 43, 37, 13], false⟩

def prefix2 : Boundary :=
  ⟨54, 38, 6653511865, 12159221760, [37, 13, 11], false⟩

def prefix3 : Boundary :=
  ⟨43, 4194272, 271032931851861471647375016999268512419608435, 539844236566141369254991383064631279332884480, [4194271, 16381, 523, 367, 127, 103, 73], false⟩

def prefix4 : Boundary :=
  ⟨45, 16382, 493013671356143458980890305910035, 981978437780036736174577648926720, [16381, 523, 367, 127, 103, 73], false⟩

def prefix5 : Boundary :=
  ⟨41, 1048448, 2968049314036319199057341531792453860248335114903177665, 5911763439732011358049548686463144792952108547907256320, [1048447, 524287, 131071, 52321, 523, 367, 73], false⟩

def prefix6 : Boundary :=
  ⟨44, 52322, 41195419429264838516544155370030585535, 82052214726089093039013734477400637440, [52321, 8191, 523, 367, 73], false⟩

def prefix7 : Boundary :=
  ⟨44, 66944, 52708185295641828038703682898567639905, 104982673877590845999842044280706170880, [66943, 26161, 8191, 367, 73], false⟩

def prefix8 : Boundary :=
  ⟨41, 1209632, 12158095876277399857291981209419315534016807504116524195, 24216513789818480378197386775587188891553066030653767680, [1209631, 524287, 262111, 131071, 18541, 523], false⟩

def prefix9 : Boundary :=
  ⟨43, 262112, 19170946989784892379906122717250531134866435, 38184616865704058368083139003991703662100480, [262111, 131071, 18541, 523, 367, 103], false⟩

def prefix10 : Boundary :=
  ⟨43, 210944, 15428490490159491792769236103578174091061155, 30730435157944225706556470798963900688629760, [210943, 131071, 18541, 8191, 523, 367], false⟩

def prefix11 : Boundary :=
  ⟨44, 131072, 73140566362285033363369422562389717085, 145680536815193727750286667546665943040, [131071, 18541, 8191, 523, 367, 103], false⟩

def prefix12 : Boundary :=
  ⟨46, 8192, 30096677330818842499291270735, 59942524586743788070722600960, [8191, 523, 367, 127, 103, 73], false⟩

def prefix13 : Boundary :=
  ⟨47, 524, 3674359337177248504369585, 7317202708342747567226880, [523, 367, 127, 103, 73], false⟩

def prefix14 : Boundary :=
  ⟨50, 128, 146131074437483135, 287469682682757120, [127, 103, 73, 23, 11], false⟩

def prefix15 : Boundary :=
  ⟨52, 74, 11171246421335, 21594777845760, [73, 23, 13, 11], false⟩

def prefix16 : Boundary :=
  ⟨51, 128, 835701050779595, 1643537686855680, [127, 43, 37, 23, 13], false⟩

def prefix17 : Boundary :=
  ⟨34, 16777184, 3246032051496883126766981856514636548929303076847803036761623861891283442088385877181786657165, 6465456406457027020913207481929981862219917202094506968360588150035682777007265269728327761920, [16777183, 6267367, 4194271, 16381, 11743, 9343, 43, 13], false⟩

def prefix18 : Boundary :=
  ⟨32, 33548288, 1759627016612339455355861133915651325602214076399093854346930714161790076701477235258323229257243136367762285, 3504830707226774065145211361539860421690013641247591425739973378754291952676418898951891374096734552881889280, [33548287, 16777183, 16158367, 6267367, 4194271, 9343, 13], false⟩

def prefix19 : Boundary :=
  ⟨35, 6267368, 193478967923094307713457131421564427647317376036716237568704106159614724479573589748755, 385371967456339932906094817934283957440051751360330015356605026805194648697139238010880, [6267367, 4194271, 524287, 16381, 11743, 9343, 43, 13], false⟩

def prefix20 : Boundary :=
  ⟨37, 783422, 7360242914658568777907214896573245635374273182448135873948676467421516715, 14660147273845660520459735725002743888002219684129754210795579006810849280, [783421, 524287, 131071, 16381, 11743, 9343, 43, 13], false⟩

def prefix21 : Boundary :=
  ⟨41, 16382, 349024142950552043615225280957948102142088987569945, 695177728032540999389353356941377376969701007032320, [16381, 12241, 11743, 9343, 43, 13], false⟩

def prefix22 : Boundary :=
  ⟨44, 9344, 148224194934167979506164708782477433315, 295162044892797753763800430698163077120, [9343, 8191, 6121, 367, 43, 13], false⟩

def prefix23 : Boundary :=
  ⟨45, 8192, 15864732412947445093242503348226205, 31588403777054554127119052942868480, [8191, 6121, 367, 73, 43, 13], false⟩

def prefix24 : Boundary :=
  ⟨40, 152672, 306205135293875803674380797237806468532719143048520138505, 609891825876497254086295906300812965842368577412561633280, [152671, 131071, 12553, 12241, 8191], false⟩

def prefix25 : Boundary :=
  ⟨40, 131072, 196407636577499170283951034126367640508044013082461185185, 391201312122940834587630904895632546367450940898510110720, [131071, 97927, 12553, 8191, 367, 13], false⟩

def prefix26 : Boundary :=
  ⟨42, 12554, 15302039079277865479101173926299276377329523305, 30477791350059116198331244125318885316409425920, [12553, 12241, 8191, 367, 13], false⟩

def prefix27 : Boundary :=
  ⟨42, 12242, 14314653461958095620256917503109408308689603455, 28511325602604290316488938267304842214108037120, [12241, 11743, 8191, 6277, 13], false⟩

def prefix28 : Boundary :=
  ⟨44, 8192, 99582925356071112850283193516815888785, 198311998912348490810053414375328317440, [8191, 6277, 6121, 367, 13], false⟩

def prefix29 : Boundary :=
  ⟨41, 60728, 1051258519725002948749978624429372051330950267731155, 2093829316793897065155034712582283716624984875991040, [60727, 12241, 11743, 8191, 43], false⟩

def prefix30 : Boundary :=
  ⟨43, 11744, 1414199904737310866118025527367110489466165, 2816436232367076166414183709721872081879040, [11743, 8191, 7591, 6121, 43], false⟩

def prefix31 : Boundary :=
  ⟨46, 6122, 1936849275173659515717556262755, 3856006320441229751845587517440, [6121, 367, 73, 43, 13], false⟩

def prefix32 : Boundary :=
  ⟨41, 38168, 998542009895054512959790635716707636138969208454805, 1988862587230346753286064312675516254710204611952640, [38167, 24481, 8191, 5503, 73], false⟩

def prefix33 : Boundary :=
  ⟨38, 1048448, 57240364276275361776321948724720037567360081552878864325760505795795, 114011406912158515893797116332805107427122313301261864989544593489920, [1048447, 524287, 131071, 30367, 24481, 5503, 367], false⟩

def prefix34 : Boundary :=
  ⟨42, 24482, 26162444255379110565666430049956969008278596915, 52108116412448825017974856232328554147720724480, [24481, 8191, 5503, 367, 73, 13], false⟩

def prefix35 : Boundary :=
  ⟨40, 149504, 343041049844718799976930532557485309442271831663909765895, 683263374343898366691110521659966303011125705404831498240, [149503, 131071, 16381, 12241, 5503, 367, 13], false⟩

def prefix36 : Boundary :=
  ⟨40, 131072, 224697704314587519483494486811347356894198468655155359055, 447550672374981801512515191333457165836857328759660871680, [131071, 97927, 16381, 5503, 367, 73, 13], false⟩

def prefix37 : Boundary :=
  ⟨42, 16382, 17506106750025130108091245890623140775483505415, 34867868763529803588124503504534203661790740480, [16381, 12241, 5503, 367, 73, 13], false⟩

def prefix38 : Boundary :=
  ⟨43, 12242, 1068683642636293883651257303621460275653715, 2128425635669014991339549719480784010608640, [12241, 8191, 5503, 367, 73, 13], false⟩

def prefix39 : Boundary :=
  ⟨42, 16382, 16793906671476603452276407196600567120864537545, 33449456850097534172433766472573900327076495360, [16381, 11743, 6121, 5503, 73, 13], false⟩

def prefix40 : Boundary :=
  ⟨44, 8192, 87303622468449790348113495925288806115, 173862574388908265915663267397548113920, [8191, 6121, 5503, 367, 73, 13], false⟩

def prefix41 : Boundary :=
  ⟨39, 524288, 385317838669114722490484338231302143303624665139573773355856595, 767474809960168512319446342339774057716260477420014822846627840, [524287, 391711, 131071, 11743, 9343, 5503, 13], false⟩

def prefix42 : Boundary :=
  ⟨44, 9344, 99582193227045097206986252280548567395, 198311998912348490810053414375328317440, [9343, 6121, 5503, 367, 13], false⟩

def prefix43 : Boundary :=
  ⟨41, 121454, 4887888936352105793598847571652319564382708411817415, 9735608615180683543549857347510627878488403272007680, [121453, 8191, 6121, 5503, 367], false⟩

def prefix44 : Boundary :=
  ⟨44, 7592, 80908533531681401359117268656924347115, 161128499116283148783168399179954257920, [7591, 6121, 5503, 367], false⟩

def prefix45 : Boundary :=
  ⟨47, 3062, 316426935986547870563234155, 629860555446133575930347520, [3061, 367, 73, 43, 13], false⟩

def prefix46 : Boundary :=
  ⟨46, 8192, 1408118782529646530461900997215, 2804028936393633078606016020480, [8191, 1663, 1531, 367, 73, 43], false⟩

def prefix47 : Boundary :=
  ⟨46, 5504, 946023398884219858030990256095, 1883956941639472224688417013760, [5503, 1663, 1531, 367, 73], false⟩

def prefix48 : Boundary :=
  ⟨48, 1532, 103373713161237461797855, 205702336853734022184960, [1531, 367, 73, 43, 13], false⟩

def prefix49 : Boundary :=
  ⟨42, 25100288, 27551858595605392964801787520099460506448780064110905, 54877879608872031627641186555967173419739419005419520, [25100287, 131071, 50221, 16381, 733, 13], false⟩

def prefix50 : Boundary :=
  ⟨43, 131072, 1097671058327157492852642980540400215601071815, 2186344619188115754992181227401341905707991040, [131071, 50221, 16381, 733, 383, 13], false⟩

def prefix51 : Boundary :=
  ⟨46, 16382, 6640736323344838652125019146315, 13226148218778386750442968186880, [16381, 733, 383, 73, 43, 13], false⟩

def prefix52 : Boundary :=
  ⟨45, 131072, 496442310164380573516008433345493095, 988801734986912360944423356459909120, [131071, 9343, 8191, 733, 383, 43, 13], false⟩

def prefix53 : Boundary :=
  ⟨39, 16777184, 3947939308232347560395232632429580114364728341691958024272522786006917365, 7863518412769151994164255837637296412598760507945595991513405194114170880, [16777183, 4194271, 2096893, 98047, 9343, 733, 43, 13], false⟩

def prefix54 : Boundary :=
  ⟨41, 2096894, 56104143704003470866386197701937830683430247400509462650805, 111748383428183880539447964744197074763057705440957232578560, [2096893, 524287, 131071, 98047, 9343, 733, 43, 13], false⟩

def prefix55 : Boundary :=
  ⟨43, 524288, 25519501525702004751298884735488226954529988455, 50829738645649769452472275437712136941212794880, [524287, 131071, 98047, 9343, 8191, 733, 43, 13], false⟩

def prefix56 : Boundary :=
  ⟨45, 98048, 371361164442836493896621517072621415, 739670047851537957503347940476846080, [98047, 9343, 8191, 733, 43, 13], false⟩

def prefix57 : Boundary :=
  ⟨45, 76232, 288731250590450179671314317296429295, 575091048137834954067346811749662720, [76231, 9343, 8191, 383, 43], false⟩

def prefix58 : Boundary :=
  ⟨47, 8192, 405392608714049121062512615, 807358577632669194875043840, [8191, 733, 383, 73, 43, 13], false⟩

def prefix59 : Boundary :=
  ⟨44, 524288, 267987328818018884753373861196715897016805, 533776930184105004509740505130901060976640, [524287, 131071, 12553, 733, 383, 13], false⟩

def prefix60 : Boundary :=
  ⟨48, 734, 49492443989018327562265, 98554513871175438827520, [733, 383, 73, 43, 13], false⟩

def prefix61 : Boundary :=
  ⟨50, 368, 176293439775087635, 349662642878545920, [367, 73, 43, 13], false⟩

def prefix62 : Boundary :=
  ⟨49, 1472, 134963436328742226205, 268540909730723266560, [1471, 191, 73, 43, 13], false⟩

def prefix63 : Boundary :=
  ⟨43, 524222, 3324776136139311117477230852676895645028302270405, 6622273131516644426496746362890410890175730155520, [524221, 149503, 131071, 1471, 1117, 191], false⟩

def prefix64 : Boundary :=
  ⟨46, 131072, 161850050517314168722145240392585, 322368151768366714666266572881920, [131071, 8191, 1471, 1117, 191, 73], false⟩

def prefix65 : Boundary :=
  ⟨50, 192, 91749446858424355, 182432683240980480, [191, 73, 43, 23, 13], false⟩

def prefix66 : Boundary :=
  ⟨47, 11744, 4357980290808093136186034035, 8679104709551193844906721280, [11743, 8191, 257, 73, 13], false⟩

def prefix67 : Boundary :=
  ⟨47, 9344, 3467309022994125365867846035, 6905445708961712813931233280, [9343, 8191, 367, 257, 13], false⟩

def prefix68 : Boundary :=
  ⟨48, 4112, 186258779045254013743645, 370955699179277852344320, [4111, 367, 73, 13], false⟩

def prefix69 : Boundary :=
  ⟨48, 7592, 343928579842501390982245, 684896806461351521157120, [7591, 367, 257], false⟩

def prefix70 : Boundary :=
  ⟨51, 74, 480363596117405, 950170225213440, [73, 43, 23, 13], false⟩

def prefix71 : Boundary :=
  ⟨41, 262112, 291778866179532540670265530671516081774264727140609595, 581161273722264593284397810894703606214103912908062720, [262111, 194911, 131071, 5503, 1471, 823, 37], false⟩

def prefix72 : Boundary :=
  ⟨44, 8192, 43573818737988573945651672015782743045, 86788315394168832522956574590804951040, [8191, 6091, 5503, 1471, 823, 37], false⟩

def prefix73 : Boundary :=
  ⟨40, 524288, 993603546770198548505284750309537084199400747947628694521985, 1979059089329069569813878694515284504734888264515413417656320, [524287, 524221, 131071, 25447, 1523, 1471, 823], false⟩

def prefix74 : Boundary :=
  ⟨47, 1524, 158708645150329881680888815, 315960647420116297674915840, [1523, 1471, 823, 43, 37], false⟩

def prefix75 : Boundary :=
  ⟨48, 1472, 104207908831470703664405, 207323259462018568028160, [1471, 823, 127, 43, 37], false⟩

def prefix76 : Boundary :=
  ⟨39, 1048574, 24624208736467782345096190408809989848687266992069012313503313130105, 49046503451074409957579123593101782772124429054708177448995871784960, [1048573, 524221, 131071, 75181, 1471, 1031, 823], false⟩

def prefix77 : Boundary :=
  ⟨42, 262112, 85443712373359850079795957670415836624460694754255, 170185990330520462072628180032849993194942381424640, [262111, 131071, 75181, 1471, 1031, 823], false⟩

def prefix78 : Boundary :=
  ⟨41, 524222, 39311397522074800889526073498994439382136499343014051265, 78300369914041575225018793457386536560986105578478632960, [524221, 131071, 65983, 37591, 1471, 823], false⟩

def prefix79 : Boundary :=
  ⟨43, 75182, 164104430600809474809512674745602382673808465, 326862889001258058184722154522290669056163840, [75181, 65983, 8191, 1471, 823], false⟩

def prefix80 : Boundary :=
  ⟨45, 37592, 33081115919883249723731340914754955, 65889028020031328039834891247943680, [37591, 8191, 1471, 1031, 823], false⟩

def prefix81 : Boundary :=
  ⟨48, 1032, 73037630187115088700205, 145351632992393452584960, [1031, 823, 127, 37, 23], false⟩

def prefix82 : Boundary :=
  ⟨46, 56768, 5247110909884218424771626149245, 10451162192308204622002457149440, [56767, 1471, 823, 127, 43], false⟩

def prefix83 : Boundary :=
  ⟨49, 824, 70841542373535488555, 140844605612784353280, [823, 127, 43, 37, 23], false⟩

def prefix84 : Boundary :=
  ⟨47, 16382, 4238689201532229707066548745, 8441462397531434703378186240, [16381, 367, 127, 103, 43, 37], false⟩

def prefix85 : Boundary :=
  ⟨39, 2405792, 7431399707834326012197781362612290765158857389546300533808119754493235, 14801880987325066527519154813703399930063468327771238241092948449034240, [2405791, 566911, 563663, 524287, 131071, 16381], false⟩

def prefix86 : Boundary :=
  ⟨42, 524288, 9666701620453511107421330516888621666977561634094845, 19254084941411073624020546724402887105472990585815040, [524287, 131071, 75181, 16381, 11743, 103, 43], false⟩

def prefix87 : Boundary :=
  ⟨41, 1265658, 4922552627359129143655507107447951961749678588781989969685, 9804749702320214968537310562460054127649568886104428380160, [1265657, 131071, 75181, 16381, 11743, 43], false⟩

def prefix88 : Boundary :=
  ⟨41, 524288, 3800396075169954717304944143401143388020559513512949647835, 7569627970206115128841933821418648648194073410869668085760, [524287, 393143, 131071, 75181, 11743, 103, 43], false⟩

def prefix89 : Boundary :=
  ⟨43, 131072, 18437805286901088730831263252547977857504690435, 36724252589056155441323369454198621951051694080, [131071, 75181, 16381, 11743, 103, 43], false⟩

def prefix90 : Boundary :=
  ⟨43, 131072, 17279265334315718182894325893307788881581888695, 34416713959720659201467930688248869482418667520, [131071, 70457, 37591, 16381, 103, 43], false⟩

def prefix91 : Boundary :=
  ⟨45, 37592, 1871089291893453464962050577574103185, 3726740601037331886930148774662635520, [37591, 16381, 11743, 103, 43], false⟩

def prefix92 : Boundary :=
  ⟨46, 16382, 49774927293592973450082481912535, 99136534396609169156473419202560, [16381, 11743, 127, 103, 43, 37], false⟩

def prefix93 : Boundary :=
  ⟨45, 131072, 5250384255938004401807445033174352355, 10457405094586997616129002092458147840, [131071, 13183, 11743, 8191, 127, 43, 37], false⟩

def prefix94 : Boundary :=
  ⟨39, 4194272, 1000511228290836976813254527375829360622937024421510163619865593345652755, 1992821179594275850447104387909878701628064041181838339391056388334551040, [4194271, 2096893, 1048573, 37591, 13183, 11743, 43], false⟩

def prefix95 : Boundary :=
  ⟨41, 1048574, 113759902022100293163787488711129328452510735458455802717585, 226587142216359982937241254140997860407175898531382983393280, [1048573, 1048447, 131071, 37591, 13183, 11743, 43], false⟩

def prefix96 : Boundary :=
  ⟨42, 1048448, 108490207188341005503467558969312893286886783713156645, 216090750120029662128987800709342269031251870188830720, [1048447, 524287, 131071, 37591, 13183, 11743, 43], false⟩

def prefix97 : Boundary :=
  ⟨42, 786432, 81377563319208510586703472724702066943297715766578085, 162087848704366041279514228733756427899891526118932480, [786431, 524287, 131071, 37591, 13183, 11743, 8191, 43], false⟩

def prefix98 : Boundary :=
  ⟨43, 524288, 103477054336882079402647495743049379975226963035, 206105357747861278889356268226313817214827888640, [524287, 131071, 37591, 13183, 11743, 8191, 43], false⟩

def prefix99 : Boundary :=
  ⟨44, 131072, 197367194564965523468343666242057079376805, 393114772315714414385521446659686693601280, [131071, 37591, 13183, 11743, 8191, 43], false⟩

def prefix100 : Boundary :=
  ⟨45, 37592, 1505803683232488677650614294863524955, 2999227694059100451549693654325002240, [37591, 13183, 11743, 8191, 43], false⟩

def prefix101 : Boundary :=
  ⟨44, 131072, 173383439283840719360887257330516637819165, 345345345843641009275044165101337874268160, [131071, 33023, 13183, 11743, 8191, 127, 37], false⟩

def prefix102 : Boundary :=
  ⟨45, 33024, 1322820755802890947355915933581926115, 2634775892972114633751252480326369280, [33023, 13183, 11743, 8191, 127, 37], false⟩

def prefix103 : Boundary :=
  ⟨46, 13184, 40057558544132602954180902207005, 79783669239707928589851395358720, [13183, 11743, 8191, 127, 43, 37], false⟩

def prefix104 : Boundary :=
  ⟨46, 14208, 43169061233140551480698481199645, 85980459083568738577412668784640, [14207, 11743, 8191, 127, 103, 43], false⟩

def prefix105 : Boundary :=
  ⟨47, 11744, 3038576844734324732927323235, 6051552581895322253477806080, [11743, 8191, 127, 103, 43, 37], false⟩

def prefix106 : Boundary :=
  ⟨45, 37592, 2100533946609162652524458210351647985, 4183697895442454325382074373735710720, [37591, 16381, 13183, 367, 43], false⟩

def prefix107 : Boundary :=
  ⟨47, 13184, 3411186114632768709374172035, 6793568566051424437146746880, [13183, 8191, 367, 127, 43, 37], false⟩

def prefix108 : Boundary :=
  ⟨43, 210944, 189946566182115217678638735621624926227226677055, 378328131846682777323019844299010346772101857280, [210943, 150343, 131071, 8191, 367, 43], false⟩

def prefix109 : Boundary :=
  ⟨44, 150344, 900463946099729394569332642569911901448385, 1793500321633622086065590129603166464901120, [150343, 131071, 8191, 367, 103, 43], false⟩

def prefix110 : Boundary :=
  ⟨45, 39552, 1807315496254849044063954121875402295, 3599762769210665055757723680563527680, [39551, 18793, 8191, 367, 43], false⟩

def prefix111 : Boundary :=
  ⟨44, 131072, 473779288216457662136700212349146559136585, 943656211371960580376552716517645400145920, [131071, 79103, 18793, 8191, 367, 43], false⟩

def prefix112 : Boundary :=
  ⟨42, 2113472, 219161883142826072264546909048252820469427799952894345, 436527340848432391480158279594637441222482491835678720, [2113471, 524287, 131071, 18793, 8191, 367, 103], false⟩

def prefix113 : Boundary :=
  ⟨43, 524288, 118944764176903612324358167359291700053320783935, 236914218486514943080920193760059877347578347520, [524287, 150343, 33023, 8191, 367, 103], false⟩

def prefix114 : Boundary :=
  ⟨45, 33024, 1509013163581802735256351469411428535, 3005627166525409658205478024548188160, [33023, 18793, 8191, 367, 103], false⟩

def prefix115 : Boundary :=
  ⟨43, 150344, 59472942248048827323120713043814971354961484095, 118457109243257471540460096880029938673789173760, [150343, 131071, 66047, 8191, 367, 103], false⟩

def prefix116 : Boundary :=
  ⟨43, 150344, 47856957343362318133176321954663107826277317595, 95320955094183746630213984208149091276564725760, [150343, 131071, 53147, 8191, 367], false⟩

def prefix117 : Boundary :=
  ⟨45, 53148, 2428595906031616448253317734452024115, 4837181221126831168674441195757240320, [53147, 18793, 8191, 367], false⟩

def prefix118 : Boundary :=
  ⟨46, 18794, 45695823019768123285478347497545, 91013419528991329281900376227840, [18793, 8191, 367, 103, 43], false⟩

def prefix119 : Boundary :=
  ⟨46, 16382, 39830962426798362557304358556765, 79332863612000423342348194283520, [16381, 9397, 367, 103, 43], false⟩

def prefix120 : Boundary :=
  ⟨45, 131072, 3742536664875174646422252975554834945, 7454391161933298209676908500069908480, [131071, 11743, 9397, 8191, 103, 43], false⟩

def prefix121 : Boundary :=
  ⟨45, 524288, 14970232320020528491037557856388657665, 29817564647733192838707634000279633920, [524287, 11743, 9397, 8191, 103, 43], false⟩

def prefix122 : Boundary :=
  ⟨45, 262112, 7484188171045440270909531091360051745, 14906962404149327547720595098650542080, [262111, 11743, 9397, 103, 43], false⟩

def prefix123 : Boundary :=
  ⟨44, 524288, 3157865716282090341484935566900192613828095, 6289836357051430630168343146554987097620480, [524287, 210943, 11743, 9397, 8191, 43], false⟩

def prefix124 : Boundary :=
  ⟨46, 11744, 28553506609968449515318056439295, 56872491164652238538184421539840, [11743, 9397, 8191, 103, 43], false⟩

def prefix125 : Boundary :=
  ⟨43, 524288, 577371830962899084139422798002392258830090792065, 1150006120785239601759344136949411768941863239680, [524287, 262111, 131071, 13183, 9397, 367, 43], false⟩

def prefix126 : Boundary :=
  ⟨42, 524288, 302670438599201920786652358591612072316169025107106365, 602858508650279874513486902159894536338241431231528960, [524287, 524221, 131071, 13183, 9397, 367, 43], false⟩

def prefix127 : Boundary :=
  ⟨43, 504992, 556122082542167498714733072126575843343181080545, 1107681066413077768271741322338785835307101061120, [504991, 262111, 131071, 13183, 9397], false⟩

def prefix128 : Boundary :=
  ⟨44, 262112, 1101251472882026607830106025902592013210495, 2193462602205733493345917009257148301967360, [262111, 131071, 13183, 9397, 367, 43], false⟩

def prefix129 : Boundary :=
  ⟨45, 131072, 4201469884446004203677472620006760545, 8368417326203048671353913629506273280, [131071, 13183, 9397, 8191, 367, 43], false⟩

def prefix130 : Boundary :=
  ⟨46, 13184, 32054915919204127561989094612895, 63845957383751286860305127178240, [13183, 9397, 8191, 367, 43], false⟩

def prefix131 : Boundary :=
  ⟨40, 524288, 2142210580460802084560470801640592159222653727047627514721718185, 4266849847996290150690084033070181088623795666794315230404935680, [524287, 524221, 131071, 75181, 35227, 103, 43], false⟩

def prefix132 : Boundary :=
  ⟨40, 1048448, 3448054309066920356419251794405203938778198928561041149284976835, 6867826030465943280115440300269399449535944337599414232615485440, [1048447, 524287, 210943, 131071, 75181, 35227, 43], false⟩

def prefix133 : Boundary :=
  ⟨42, 210944, 6272757913594552399655639293562222560703343167432515, 12494027924707106015435535929192772093134636643778560, [210943, 131071, 75181, 35227, 8191, 43], false⟩

def prefix134 : Boundary :=
  ⟨43, 131072, 29736743639725197800617414626521015443524284605, 59229122064183413680576531824525808238843658240, [131071, 75181, 35227, 8191, 103, 43], false⟩

def prefix135 : Boundary :=
  ⟨45, 37592, 3017718309434550803062323343714567855, 6010512356245107177669482406016450560, [37591, 35227, 8191, 103, 43], false⟩

def prefix136 : Boundary :=
  ⟨44, 524288, 2064472554622402597388092340942528646461365, 4112019001673120854623781686788023061053440, [524287, 131071, 13183, 8807, 8191, 127, 43, 37], false⟩

def prefix137 : Boundary :=
  ⟨45, 131072, 3937676415059695543448707179355064395, 7843053820940248212096751569343610880, [131071, 13183, 8807, 8191, 127, 43, 37], false⟩

def prefix138 : Boundary :=
  ⟨46, 13184, 30042316111570794023458333112245, 59837751929780946442388546519040, [13183, 8807, 8191, 127, 43, 37], false⟩

def prefix139 : Boundary :=
  ⟨47, 8808, 2278867944441386180949581515, 4538664436421491690108354560, [8807, 8191, 127, 103, 43, 37], false⟩

def prefix140 : Boundary :=
  ⟨43, 524288, 108256925449769351623127213966170308388908874705, 215626147647232425329877025678014706676599357440, [524287, 131071, 37591, 16381, 9887, 367, 43], false⟩

def prefix141 : Boundary :=
  ⟨42, 4194272, 2269615011580188889009951145408898530557570202784011965, 4520626310222772054411879127491093936613409322864476160, [4194271, 524287, 262111, 11743, 9887, 127, 43, 37], false⟩

def prefix142 : Boundary :=
  ⟨44, 262112, 1032111503089633613662473576763135532086045, 2055758523114290339369103747343792534978560, [262111, 131071, 11743, 9887, 127, 43, 37], false⟩

def prefix143 : Boundary :=
  ⟨45, 131072, 3937688624627099258186316395584830595, 7843053820940248212096751569343610880, [131071, 11743, 9887, 8191, 127, 43, 37], false⟩

def prefix144 : Boundary :=
  ⟨47, 9888, 2558324896865219163284718115, 5095176424538568327860060160, [9887, 8191, 367, 127, 43, 37], false⟩

def prefix145 : Boundary :=
  ⟨41, 1048574, 5939347059621427024399659618116400854464567160461778304715, 11830002742468614652205052412899628984971305855941418680320, [1048573, 131071, 52321, 16381, 14207, 367, 43], false⟩

def prefix146 : Boundary :=
  ⟨41, 909248, 5150174089853165833617990648999624373047316969775485863385, 10258128022995137143671442832193208925004043498029727088640, [909247, 524287, 131071, 52321, 16381, 367, 43], false⟩

def prefix147 : Boundary :=
  ⟨43, 131072, 10803660881243188792542711553150268828259565465, 21518690676114072719783450579691096272913039360, [131071, 52321, 16381, 14207, 367, 43], false⟩

def prefix148 : Boundary :=
  ⟨48, 8192, 258756437429474983643645, 515288877886182071992320, [8191, 367, 127, 103, 43, 37], false⟩

def prefix149 : Boundary :=
  ⟨45, 524288, 97851250033468921302744698481224004995, 194898742837429561771759358804314030080, [524287, 131071, 8191, 5503, 367, 127, 103, 37], false⟩

def prefix150 : Boundary :=
  ⟨44, 524288, 25647888997522572431583715663612105173244445, 51085299282604337295119389054916359052328960, [524287, 262111, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix151 : Boundary :=
  ⟨37, 67108352, 43274565344646378941620409027368485854563137686222918118616588039198923819698089065033395, 86194419702248191827559138467889723346227447926231337154565488770150492039919273288663040, [67108351, 9677047, 2795521, 1048573, 524221, 37], false⟩

def prefix152 : Boundary :=
  ⟨40, 1397762, 23836941886645945866173193500908695161099147371081918183412714863835, 47478475615709879485115761410090230812083527297873767409905481809920, [1397761, 1209631, 1048573, 524221, 131071, 37], false⟩

def prefix153 : Boundary :=
  ⟨42, 1048574, 14098233872878865474598437467857429144546689654621503685, 28080851314705172214846905706701279039428356303885434880, [1048573, 524221, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix154 : Boundary :=
  ⟨39, 44728352, 693172207037504232966565979420610896557656883176802148401866336980601474085, 1380662639636325517370785712963506976990045781483906869064636690060898467840, [44728351, 1048573, 786431, 524221, 131071, 367, 103, 37], false⟩

def prefix155 : Boundary :=
  ⟨42, 786432, 10573692211111671818799381422451832976411749770186380695, 21060678656085519949251537563140512999116629922902179840, [786431, 524287, 524221, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix156 : Boundary :=
  ⟨43, 524288, 13445162018170280442657247008894401386023376202345, 26780037760525410905522076369146363575129992069120, [524287, 524221, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix157 : Boundary :=
  ⟨42, 745742, 7131785189032084005504010029456614576266985088061906895, 14205100719070781727036070914157233712550562482922455040, [745741, 524287, 262111, 131071, 5503, 103, 37], false⟩

def prefix158 : Boundary :=
  ⟨41, 4194272, 21027184970125717372932558293252531327473951506465031965886145, 41882013113037231673233217766812639279729824626079812372398080, [4194271, 524287, 524221, 372871, 5503, 103, 37], false⟩

def prefix159 : Boundary :=
  ⟨39, 67108352, 25594513873591164148146639047649951450713362252771173615220214906163430113785, 50979236064679605157835636439301624977576755252917146158561045760475335229440, [67108351, 16777183, 4534471, 524221, 372871, 37], false⟩

def prefix160 : Boundary :=
  ⟨42, 524288, 5013311006877170638934050349453464339207922307944582495, 9985526239842631015163827659916342878985870402796912640, [524287, 524221, 372871, 131071, 5503, 103, 37], false⟩

def prefix161 : Boundary :=
  ⟨44, 372872, 18240685003433690145162957775429696460245685, 36331706455427636062442315741891427292938240, [372871, 262111, 131071, 5503, 103, 37], false⟩

def prefix162 : Boundary :=
  ⟨43, 524288, 10444359005460139468161952276251785080753776137345, 20803057744460703441993107849721149566007503749120, [524287, 407221, 262111, 131071, 367, 127, 103], false⟩

def prefix163 : Boundary :=
  ⟨42, 524288, 5475152322201319772139326784208987026817825280495133245, 10905420536916678879768510983196520467791585630371184640, [524287, 524221, 407221, 131071, 367, 127, 103], false⟩

def prefix164 : Boundary :=
  ⟨45, 262112, 48919559320606027674887448408242251235, 97437475743492769804228571042854993920, [262111, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix165 : Boundary :=
  ⟨44, 524288, 36485893451229590155075718467392475966490645, 72672284039278035556959455636082181023989760, [524287, 372871, 131071, 8191, 5503, 103, 37], false⟩

def prefix166 : Boundary :=
  ⟨41, 1048448, 11616884026112483692815353744957276630340674818762246798222715, 23138518100085767505788331479219748107569060621682591945195520, [1048447, 745741, 524287, 407221, 131071, 103], false⟩

def prefix167 : Boundary :=
  ⟨40, 1048574, 9136975650755844493663064621555188875300322035452936468421810718735, 18199057923397414905960133130932360630788153136214787218899017400320, [1048573, 786431, 745741, 407221, 131071, 8191, 103], false⟩

def prefix168 : Boundary :=
  ⟨43, 524288, 14857822017103164932540089150010031455550286947545, 29593752851042880195576143443036657920951158046720, [524287, 407221, 372871, 131071, 8191, 103], false⟩

def prefix169 : Boundary :=
  ⟨40, 2096894, 66509829880647929872952003551478618939098805540096592857305039612955, 132474381866746296735880448054034050630072970768532873080374160261120, [2096893, 1397761, 1048573, 210943, 131071, 367, 37], false⟩

def prefix170 : Boundary :=
  ⟨38, 5591042, 627452752187879407945493985896206820358702804140536447325606775394622275314802495, 1249762422799286818344615107619131374494535864913524844596319023914279785107292160, [5591041, 1265657, 1048573, 1048447, 131071, 367, 37], false⟩

def prefix171 : Boundary :=
  ⟨43, 1048448, 21641032518326323415846254027542108380744668827395, 43104549487478757305526657619201105775737920552960, [1048447, 524287, 210943, 131071, 5503, 367, 127, 37], false⟩

def prefix172 : Boundary :=
  ⟨41, 1397762, 23788744440755188259210635665674416016383621488389221287048445, 47382450379725694122501775300071084008124176642562962636144640, [1397761, 1048447, 786431, 524287, 210943, 131071, 367, 37], false⟩

def prefix173 : Boundary :=
  ⟨44, 524288, 20641036235810034666364874931724835285660285, 41112720409098741478382006183617218761195520, [524287, 210943, 131071, 8191, 5503, 367, 127, 37], false⟩

def prefix174 : Boundary :=
  ⟨41, 19396214, 1760567700466314619376153535593357355525450201530588857455885665, 3506704363039667365831690081017481606570359713762751031793418240, [19396213, 16777183, 210943, 131071, 5503, 367, 127], false⟩

def prefix175 : Boundary :=
  ⟨42, 16777184, 90768630993396217054130800460551621882346322012992374205, 180793239497134201851541237945584721150754457223597916160, [16777183, 262111, 210943, 131071, 5503, 367, 127, 37], false⟩

def prefix176 : Boundary :=
  ⟨43, 524288, 5410242648804403996435563733229328301559702961635, 10776137371869689326381664404800276443934480138240, [524287, 262111, 210943, 131071, 5503, 367, 127, 37], false⟩

def prefix177 : Boundary :=
  ⟨44, 262112, 10319238601766597295823783029579845202264605, 20553850883235338833583191690064003837460480, [262111, 210943, 131071, 5503, 367, 127, 37], false⟩

def prefix178 : Boundary :=
  ⟨39, 33554168, 19052789799740903423386973417849421899460288570144950059601619222881854347395, 37949408923604719814626680317371407365991778849697780217683813346590777671680, [33554167, 16777183, 1048447, 372871, 210943, 5503, 37], false⟩

def prefix179 : Boundary :=
  ⟨42, 1048448, 8069313436140854538390008585503653494036645410339601045, 16072479576495179194026335879786754712810949912423301120, [1048447, 524287, 372871, 210943, 131071, 5503, 37], false⟩

def prefix180 : Boundary :=
  ⟨43, 524288, 7696443822282723436082137280667171057799436128235, 15329782284381465932527255409697719593924495933440, [524287, 372871, 210943, 131071, 8191, 5503, 37], false⟩

def prefix181 : Boundary :=
  ⟨44, 372872, 14679829601502084614118101880586722649616405, 29239239281428272118620405978579940021370880, [372871, 210943, 131071, 8191, 5503, 37], false⟩

def prefix182 : Boundary :=
  ⟨39, 67108352, 20805589364172887574707494708969333874804590705494873298238402540588823076355, 41440640708529514370239105146876193677826024843685712012499617918082917335040, [67108351, 16777183, 2096893, 407221, 210943, 367, 127], false⟩

def prefix183 : Boundary :=
  ⟨42, 1048448, 8812682903145363747724327411349724916915224784560619295, 17553120851390074507471176569006312696207547483417477120, [1048447, 524287, 407221, 210943, 131071, 367, 127], false⟩

def prefix184 : Boundary :=
  ⟨44, 407222, 16032179735493724099342098382320979062730655, 31932838879459395794505457538804952732794880, [407221, 210943, 131071, 8191, 367, 127], false⟩

def prefix185 : Boundary :=
  ⟨45, 210944, 39369727336001149497059577925305863555, 78416291063497050244106304518923223040, [210943, 131071, 8191, 5503, 367, 127, 37], false⟩

def prefix186 : Boundary :=
  ⟨45, 407222, 76002425942049388220240057182845503585, 151380645476806146628989009115238891520, [407221, 131071, 8191, 367, 127, 103], false⟩

def prefix187 : Boundary :=
  ⟨36, 33554168, 235950565546515031372578020336567032165202988060088680261685334244897277139493463575747300378745, 469967107366854274191451236129811267889544015338223441690636456330909479506765684398297962250240, [33554167, 5591041, 3145327, 1209631, 1048573, 37], false⟩

def prefix188 : Boundary :=
  ⟨43, 1048574, 20170237281304726920575469317676371830243688164705, 40175037457468170281169388694152399707702590177280, [1048573, 196583, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix189 : Boundary :=
  ⟨42, 1209632, 9475353271033332274128118909612243206806017990890695335, 18873033259160617219458755275855420193871591581291642880, [1209631, 524287, 407221, 196583, 131071, 127], false⟩

def prefix190 : Boundary :=
  ⟨45, 196584, 36689622831253532810192625530548074955, 73078106807619577353171428282141245440, [196583, 131071, 5503, 367, 127, 103, 37], false⟩

def prefix191 : Boundary :=
  ⟨42, 6749384, 91461135375169031972825409102249179573363959792458942055, 182172582449840609031194720290750620207385579486351196160, [6749383, 1048573, 132071, 131071, 367, 127, 37], false⟩

def prefix192 : Boundary :=
  ⟨44, 524288, 12923312443170273905374795073113735563694645, 25740666764024997082319802036003362580725760, [524287, 132071, 131071, 8191, 367, 127, 103, 37], false⟩

def prefix193 : Boundary :=
  ⟨42, 1048574, 20984771301173076201399202008149626400804448264656053495, 41797466170150564869804133287177050217498451578999275520, [1048573, 1048447, 195071, 131071, 5503, 367, 103, 37], false⟩

def prefix194 : Boundary :=
  ⟨43, 524288, 7773010501482634708935604352662467303881637416545, 15482290319891643045097055970199014498154284318720, [524287, 407221, 195071, 131071, 8191, 367, 103], false⟩

def prefix195 : Boundary :=
  ⟨45, 195072, 36407427983678435565725854498453800835, 72516036153379553745156558305120747520, [195071, 131071, 8191, 5503, 367, 103, 37], false⟩

def prefix196 : Boundary :=
  ⟨44, 524288, 15944567639203660319518340383420007941920265, 31758360347873472231584643998445362573475840, [524287, 162947, 131071, 8191, 5503, 127, 103], false⟩

def prefix197 : Boundary :=
  ⟨45, 182928, 34140910636487971983183217320045821395, 68001627406626348258560935950003732480, [182927, 131071, 8191, 5503, 367, 127], false⟩

def prefix198 : Boundary :=
  ⟨46, 131072, 186636803951783891843102534453885, 371739850687846301597136228188160, [131071, 8191, 5503, 367, 127, 103, 37], false⟩

def prefix199 : Boundary :=
  ⟨46, 262112, 373229465866637377260320348576285, 743388944576208265718296593039360, [262111, 5503, 367, 127, 103, 37], false⟩

def prefix200 : Boundary :=
  ⟨45, 262112, 78730143218306088271423755289727286755, 156813437524683676403680356522094755840, [262111, 210943, 5503, 367, 127, 37], false⟩

def prefix201 : Boundary :=
  ⟨45, 372872, 111999066166444786521183952823940632555, 223077692271639038990939376667632599040, [372871, 210943, 8191, 5503, 37], false⟩

def prefix202 : Boundary :=
  ⟨43, 4194272, 89156710242789956990293517876695859305749342901595, 177582588555405264019748223359396985820089648414720, [4194271, 1048447, 108631, 5503, 127, 103], false⟩

def prefix203 : Boundary :=
  ⟨45, 131072, 20274542650086235954808071420259981435, 40382843459922119435100102740536197120, [131071, 108631, 8191, 5503, 127, 103], false⟩

def prefix204 : Boundary :=
  ⟨45, 262112, 40544290106558684929165859786190415835, 80755827827202656321509995495051755520, [262111, 108631, 5503, 127, 103], false⟩

def prefix205 : Boundary :=
  ⟨44, 524288, 17107189289257577006674876431157163536682885, 34074074123239246248471024289998670261125120, [524287, 210943, 108631, 8191, 5503, 127], false⟩

def prefix206 : Boundary :=
  ⟨46, 108632, 154683664960870337105904978372485, 308096645049454646569062063144960, [108631, 8191, 5503, 127, 103], false⟩

def prefix207 : Boundary :=
  ⟨43, 4194272, 50050478241797455316033837896559176863290739891395, 99690679469708151169790646751118510884600173035520, [4194271, 524287, 121951, 8191, 5503, 367, 127], false⟩

def prefix208 : Boundary :=
  ⟨42, 2096894, 69942044742169018662310191555090092071805807624300502185, 139310756084574813830023905506796247600310489303828398080, [2096893, 1397761, 131071, 121951, 367], false⟩

def prefix209 : Boundary :=
  ⟨45, 131072, 22760544878723997394158197179185729635, 45334418271084232172373957300002488320, [131071, 121951, 8191, 5503, 367, 127], false⟩

def prefix210 : Boundary :=
  ⟨45, 262112, 45515706591902294794273326829226532035, 90657768568957750420877706114336030720, [262111, 121951, 5503, 367, 127], false⟩

def prefix211 : Boundary :=
  ⟨46, 121952, 173650501474193356227984811126685, 345874162834810120944015177154560, [121951, 8191, 5503, 367, 127], false⟩

def prefix212 : Boundary :=
  ⟨46, 132072, 188060740626958292678093512888885, 374576000671731847721381957468160, [132071, 8191, 367, 127, 103, 37], false⟩

def prefix213 : Boundary :=
  ⟨46, 79104, 112637662816320629250291367143805, 224350808325282240612334168965120, [79103, 8191, 5503, 367, 127, 37], false⟩

def prefix214 : Boundary :=
  ⟨46, 91464, 130237520121476223570779860600405, 259405622126107590708011382865920, [91463, 8191, 5503, 367, 127], false⟩

def prefix215 : Boundary :=
  ⟨47, 8192, 1423936675174400834990978435, 2836149983885546124245729280, [8191, 5503, 367, 127, 103, 37], false⟩

def prefix216 : Boundary :=
  ⟨42, 524288, 83630676197283488357391428139986115563891119083094655, 166575689816646846696690516796250298112835795980124160, [524287, 210943, 131071, 75181, 11743, 5503], false⟩

def prefix217 : Boundary :=
  ⟨44, 131072, 756190820047508009309334487403721484323455, 1506171847654261044874810087415437621985280, [131071, 75181, 11743, 5503, 103], false⟩

def prefix218 : Boundary :=
  ⟨46, 37592, 76739097956751950884897687159205, 152844820005002891071370632888320, [37591, 11743, 5503, 103], false⟩

def prefix219 : Boundary :=
  ⟨47, 11744, 2041422094563910268013558755, 4065886890960919639055400960, [11743, 5503, 127, 103, 37], false⟩

def prefix220 : Boundary :=
  ⟨46, 131072, 173649015128378102763555660489935, 345874162834810120944015177154560, [131071, 7621, 5503, 367, 127], false⟩

def prefix221 : Boundary :=
  ⟨47, 7622, 1324846954157503206380935985, 2638810446432572333862420480, [7621, 5503, 367, 127], false⟩

def prefix222 : Boundary :=
  ⟨48, 5504, 173841615819118646684285, 346209714829778579619840, [5503, 367, 127, 103, 37], false⟩

def prefix223 : Boundary :=
  ⟨48, 9398, 296854381946621465181215, 591148055953898817454080, [9397, 367, 103, 43], false⟩

def prefix224 : Boundary :=
  ⟨45, 131072, 4233993119617649335984022352046475795, 8433280797112348876360716847845212160, [131071, 16381, 7621, 367, 127, 43], false⟩

def prefix225 : Boundary :=
  ⟨44, 524288, 4130216177628718908229333024461206876105165, 8226564218213530980703362956470830319534080, [524287, 243871, 16381, 367, 127, 43], false⟩

def prefix226 : Boundary :=
  ⟨45, 372872, 12044870707516937580072620170975436795, 23990892619177824022112832736890716160, [372871, 16381, 7621, 43], false⟩

def prefix227 : Boundary :=
  ⟨46, 16382, 32303050404877122597554167985645, 64340826393984595309148535521280, [16381, 7621, 367, 127, 43], false⟩

def prefix228 : Boundary :=
  ⟨45, 524288, 15757440543113609444820613310505107015, 31385683288874721419482369965781155840, [524287, 15241, 8191, 367, 127, 43], false⟩

def prefix229 : Boundary :=
  ⟨46, 15242, 30054990001876089708157198844345, 59863440110921328391041507655680, [15241, 8191, 367, 127, 43], false⟩

def prefix230 : Boundary :=
  ⟨47, 8192, 1971982809650028850348218545, 3927531827248479752725463040, [8191, 7621, 367, 127, 43], false⟩

def prefix231 : Boundary :=
  ⟨48, 7622, 240749946239778885404495, 479435037505917938565120, [7621, 367, 127, 43], false⟩

def prefix232 : Boundary :=
  ⟨48, 3182, 100488856972672435962695, 200152491385965741342720, [3181, 367, 127, 103], false⟩

def prefix233 : Boundary :=
  ⟨46, 131072, 208342701558387869815042498482685, 414965414721316801782849743093760, [131071, 8191, 6143, 367, 127, 103, 43, 37], false⟩

def prefix234 : Boundary :=
  ⟨46, 108632, 172673406115687167152748370369285, 343921836334274954309650675138560, [108631, 8191, 6143, 127, 103, 43], false⟩

def prefix235 : Boundary :=
  ⟨42, 25161728, 108335396306058339532762646722855514921291676907138449295, 215782787876192918258500424662934279449888347286268805120, [25161727, 1048573, 131071, 37591, 8191, 367, 103, 43], false⟩

def prefix236 : Boundary :=
  ⟨43, 1048574, 4305562821902421067232890918928399267716865257585, 8575833419556594771968778323290605456425264087040, [1048573, 131071, 37591, 8191, 6143, 367, 103, 43], false⟩

def prefix237 : Boundary :=
  ⟨41, 67108352, 4847003686361779756395338225922018224378439343459523789925218395, 9654277737750564838178702145540409225651145858296023256336957440, [67108351, 16777183, 1048447, 37591, 6143, 367, 103, 43], false⟩

def prefix238 : Boundary :=
  ⟨43, 1048448, 4305045451232415540622467663460458572784102040315, 8574802920029747710205595118224740180071368622080, [1048447, 524287, 131071, 37591, 6143, 367, 103, 43], false⟩

def prefix239 : Boundary :=
  ⟨42, 4194272, 27083697327197795185580619909954320780086310627736342565, 53945388288705388440033625020256956479516592185498664960, [4194271, 1572607, 524287, 37591, 8191, 367, 103, 43], false⟩

def prefix240 : Boundary :=
  ⟨42, 4811648, 31070283964321640068396494420096359467125504354157299205, 61885881427950477431294611260659619626660610412526960640, [4811647, 1572607, 524287, 131071, 8191, 367, 103, 43], false⟩

def prefix241 : Boundary :=
  ⟨43, 1209632, 4966885721662342534070578848734688509629391027995, 9893057171897341386689100874863063226311738654720, [1209631, 524287, 131071, 37591, 8191, 6143, 43], false⟩

def prefix242 : Boundary :=
  ⟨43, 2019968, 8294219683960742624419302204839378740070775390715, 16520444986080997267092479130839290047821544161280, [2019967, 524287, 131071, 37591, 8191, 6143, 103], false⟩

def prefix243 : Boundary :=
  ⟨44, 524288, 4106116428615290558914725936037261371136645, 8178567673389379072882579887819653602344960, [524287, 131071, 37591, 8191, 6143, 367, 103, 43], false⟩

def prefix244 : Boundary :=
  ⟨43, 1209632, 9932568296028164045300944296195286100657476029595, 19783699046633575024016217105957849337577991045120, [1209631, 1048447, 131071, 37591, 6143, 43], false⟩

def prefix245 : Boundary :=
  ⟨45, 131072, 7831810494281358414217262560462611835, 15599379870203741212620887542380625920, [131071, 37591, 8191, 6143, 367, 103, 43], false⟩

def prefix246 : Boundary :=
  ⟨45, 262112, 15661768663293795998419947257481942235, 31194951298056358464984787563388600320, [262111, 37591, 6143, 367, 103, 43], false⟩

def prefix247 : Boundary :=
  ⟨44, 262112, 3303740467141183209294698934335013340877605, 6580387806617200480037751027771444905902080, [262111, 210943, 37591, 6143, 367, 43], false⟩

def prefix248 : Boundary :=
  ⟨46, 37592, 59752428029704194018640756234885, 119013823472623758030860042895360, [37591, 8191, 6143, 367, 103, 43], false⟩

def prefix249 : Boundary :=
  ⟨47, 8192, 1589540795129264824522911235, 3165934865732702650320814080, [8191, 6143, 367, 127, 103, 43, 37], false⟩

def prefix250 : Boundary :=
  ⟨47, 11744, 2278839892223532759659693155, 4538664436421491690108354560, [11743, 6143, 127, 103, 43, 37], false⟩

def prefix251 : Boundary :=
  ⟨45, 37592, 2362956439128405746122786754821210855, 4706468594500609862194252755071139840, [37591, 24571, 13183, 367, 43], false⟩

def prefix252 : Boundary :=
  ⟨43, 786272, 2420999898982773690590138227765888257821715896965, 4822149088509414887290462179735458755149016596480, [786271, 524287, 131071, 9397, 367, 103, 43], false⟩

def prefix253 : Boundary :=
  ⟨45, 131072, 5872911063649959838563199918979251045, 11697630681477243929337171896099143680, [131071, 24571, 9397, 367, 103, 43], false⟩

def prefix254 : Boundary :=
  ⟨48, 6144, 194059430488251107865085, 386466658414636553994240, [6143, 367, 127, 103, 43, 37], false⟩

def prefix255 : Boundary :=
  ⟨45, 35228, 1730785441759918493072304406841170555, 3447313513893754403598640513265172480, [35227, 18793, 103, 43], false⟩

def prefix256 : Boundary :=
  ⟨48, 4128, 130373314280483855145565, 259657286122333934714880, [4127, 367, 127, 103, 37], false⟩

def prefix257 : Boundary :=
  ⟨44, 262112, 1793954228564330722275581953234386874549585, 3573159130831127208142202090838664717271040, [262111, 131071, 28411, 367, 127, 103, 43], false⟩

def prefix258 : Boundary :=
  ⟨43, 262112, 378422086836045615548978083961121270478113108655, 753736479694041297794348677849871290120022261760, [262111, 210943, 131071, 28411, 367, 127, 43], false⟩

def prefix259 : Boundary :=
  ⟨44, 210944, 1443747446066916747290186539142276632717105, 2875627516840286968144719348407822954004480, [210943, 131071, 28411, 8191, 367, 127, 43], false⟩

def prefix260 : Boundary :=
  ⟨45, 131072, 6844253879327196196556351901424918735, 13632184451040498749169065479026769920, [131071, 28411, 8191, 367, 127, 103, 43], false⟩

def prefix261 : Boundary :=
  ⟨44, 524288, 1555598299930851929342281501477081882663195, 3098431939508092879701138554597036481576960, [524287, 56821, 8191, 367, 127, 103, 43], false⟩

def prefix262 : Boundary :=
  ⟨45, 56822, 2967073949823001389205304540217632485, 5909789923683343657877232655710289920, [56821, 8191, 367, 127, 103, 43], false⟩

def prefix263 : Boundary :=
  ⟨45, 210944, 11015002907332031855179151293133314255, 21939296850893302674443964755308707840, [210943, 28411, 8191, 367, 127, 43], false⟩

def prefix264 : Boundary :=
  ⟨46, 28412, 52217911508474004139408045268785, 104005313499759664529182933647360, [28411, 8191, 367, 127, 103, 43], false⟩

def prefix265 : Boundary :=
  ⟨44, 131072, 716229009624504314397634339999412921137795, 1426580838432486113103044364249193418588160, [131071, 113647, 26161, 8191, 367, 43], false⟩

def prefix266 : Boundary :=
  ⟨46, 26162, 48082530814585492319561221790035, 95768936075626930290457690767360, [26161, 8191, 7103, 367, 43], false⟩

def prefix267 : Boundary :=
  ⟨47, 11744, 2634966588712966497128894755, 5247830754612349766687784960, [11743, 7103, 127, 103, 43], false⟩

def prefix268 : Boundary :=
  ⟨49, 368, 31590335420519470595, 62901474351340584960, [367, 127, 103, 43, 37], false⟩

def prefix269 : Boundary :=
  ⟨41, 524288, 106395384907246512610073837649235979765893985234869760365, 211918513113742041008982199277626127610666285712162160640, [524287, 150343, 131071, 16381, 13183, 383, 43, 23], false⟩

def prefix270 : Boundary :=
  ⟨44, 18794, 10298260559545518595562361525738561228715, 20511761281811866067277575420866681896960, [18793, 16381, 13183, 383, 43, 23], false⟩

def prefix271 : Boundary :=
  ⟨44, 18794, 9947462110596956274805155144482098426345, 19813094281735500466890511137821656350720, [18793, 15823, 13183, 8191, 383], false⟩

def prefix272 : Boundary :=
  ⟨41, 150344, 30832139407526215884176344655375450935693823249262726085, 61411099851214847220659514500127432310133134782596382720, [150343, 131071, 126583, 16381, 383, 103], false⟩

def prefix273 : Boundary :=
  ⟨43, 98048, 1211916676812006369043300050209696252939768005, 2413852744280752252279882240293228065461370880, [98047, 18793, 16381, 15823, 103], false⟩

def prefix274 : Boundary :=
  ⟨45, 16382, 657721953617289585708552832329521155, 1309944243961350990228853384009482240, [16381, 15823, 9397, 383, 103], false⟩

def prefix275 : Boundary :=
  ⟨47, 9398, 2537541184978172668549439185, 5053236390651484291391815680, [9397, 8191, 383, 103, 43, 23], false⟩

def prefix276 : Boundary :=
  ⟨39, 4194272, 4100673572399157562653253368073114719248788720554827360629217927577865, 8167733359842652204060327962593763063004573195308054077837069223198720, [4194271, 1048573, 407221, 52321, 16381, 383, 23], false⟩

def prefix277 : Boundary :=
  ⟨37, 19254122, 872328185793781388875876591860570902392435758257575470362533406970527146436532625465, 1737505994965585889357005367799027359001120744569058233367613650959617053885443604480, [19254121, 1048573, 407221, 131071, 16381, 383], false⟩

def prefix278 : Boundary :=
  ⟨39, 4194272, 6135005744141713750106913230144163504850653731098011158071222814808835, 12219718138589777939238730482753046034732463595756737607055203935191040, [4194271, 1568767, 524287, 407221, 52321, 16381, 23], false⟩

def prefix279 : Boundary :=
  ⟨41, 524288, 932395225443853317065400613571855504004187998123815573155, 1857145265158109678916570403092051097526006629383001866240, [524287, 407221, 131071, 52321, 16381, 383, 23], false⟩

def prefix280 : Boundary :=
  ⟨41, 524288, 645423720571118581771604565476558508665389413186274775785, 1285556685308969606677522819952782756774955569059421224960, [524287, 281887, 131071, 52321, 16381, 5503, 37], false⟩

def prefix281 : Boundary :=
  ⟨43, 131072, 4367176915070136706876058039908869988604160265, 8698507159322257362638668624457975461671075840, [131071, 52321, 16381, 5503, 383, 37, 23], false⟩

def prefix282 : Boundary :=
  ⟨42, 524288, 1645683959249159545376462132514109832909035180082935, 3277875849861724886477854775091747809172434850938880, [524287, 94207, 52321, 16381, 5503, 383, 37], false⟩

def prefix283 : Boundary :=
  ⟨44, 52322, 33319169877929799168969932631237039380215, 66364342951372202778920506473220637982720, [52321, 16381, 5503, 383, 37, 23], false⟩

def prefix284 : Boundary :=
  ⟨38, 16777184, 1762486895585965373464747304860659910236298654858911563912317179836885676685, 3510527172961605344994396080203626420928803849470678268806666580931526000640, [16777183, 2405791, 131071, 98047, 94207, 16381, 5503, 103], false⟩

def prefix285 : Boundary :=
  ⟨40, 524288, 43666557887306868806171111662363701746330292717314999773957645, 86975151725596820705201048554091440723528180490960932574330880, [524287, 131071, 98047, 94207, 75181, 16381, 5503, 103], false⟩

def prefix286 : Boundary :=
  ⟨44, 75182, 68794825447107444320749570166039684919565, 137021534816698838465927867988314286981120, [75181, 16381, 5503, 383, 103, 23], false⟩

def prefix287 : Boundary :=
  ⟨46, 16382, 24342422498420170054139249035015, 48481887689752712981628038676480, [16381, 5503, 383, 127, 103, 37, 23], false⟩

def prefix288 : Boundary :=
  ⟨42, 524288, 3804567703812191190019592911577072213074741192487215, 7577901301930149168526141268778594298700266041507840, [524287, 131071, 75181, 13183, 8191, 5503, 383, 23], false⟩

def prefix289 : Boundary :=
  ⟨41, 524288, 997219045413917245007225517646377974841233488704016410865, 1986258866051515258860723940242094908820924132671702958080, [524287, 262111, 131071, 75181, 13183, 5503, 383, 23], false⟩

def prefix290 : Boundary :=
  ⟨37, 9623162, 58232901242936118827772978080832636434715573392693743160019182190797553846536629615, 115988479864231446329159372066079238621168190323309882869678249294931651170958049280, [9623161, 524287, 524221, 131071, 13183, 5503, 383, 23], false⟩

def prefix291 : Boundary :=
  ⟨38, 4811582, 6051327754252071520758405484521420397592389173650294654741740493669133650215, 12053052818214163528490881902027549637132596367317715618803699791703771709440, [4811581, 524287, 524221, 131071, 13183, 5503, 383, 23], false⟩

def prefix292 : Boundary :=
  ⟨38, 4194272, 5274962327591407121576645624373598293872685034660207323089498990481949875565, 10506686148122749667566822765772441303428978084701125268967884478067496714240, [4194271, 2405791, 524287, 524221, 13183, 5503, 383, 23], false⟩

def prefix293 : Boundary :=
  ⟨40, 524288, 522763165205929112094932768086101908349246260681908186920061165, 1041240595279257432030486425401591477291922490677425468090613760, [524287, 524221, 131071, 75181, 13183, 5503, 383, 23], false⟩

def prefix294 : Boundary :=
  ⟨43, 131072, 7256650849271851466886634441779163345791028945, 14453699687824533783962519204671085927391559680, [131071, 75181, 13183, 8191, 5503, 383, 23], false⟩

def prefix295 : Boundary :=
  ⟨44, 75182, 55364274700519958395729295128435453653295, 110272977354618330260944512975090682429440, [75181, 13183, 8191, 5503, 383, 23], false⟩

def prefix296 : Boundary :=
  ⟨45, 37592, 736413119013047956208740175422453195, 1466747058532871302451976709519441920, [37591, 13183, 8191, 5503, 383, 23], false⟩

def prefix297 : Boundary :=
  ⟨45, 131072, 1830287127791476206326457819424493905, 3645507252275874305123359588708515840, [131071, 9397, 8191, 5503, 383, 103, 23], false⟩

def prefix298 : Boundary :=
  ⟨43, 262112, 47036909860849628677946622586421842305009462385, 93687922794487938285081910507894264569884835840, [262111, 131071, 98047, 9397, 5503, 103, 23], false⟩

def prefix299 : Boundary :=
  ⟨44, 131072, 179454162018570867601690209821113353903535, 357434695071144923868735160953692561080320, [131071, 98047, 9397, 8191, 5503, 103, 23], false⟩

def prefix300 : Boundary :=
  ⟨43, 524288, 90400636572335771268868041407915235975895032145, 180059345897340569668582878810237493709226639360, [524287, 131071, 94207, 9397, 8191, 5503, 383, 103], false⟩

def prefix301 : Boundary :=
  ⟨41, 1048574, 24845938548454599797790446316539076147236829255992413348435, 49488199945458268805848093812017627457518166669535142215680, [1048573, 262111, 131071, 94207, 9397, 5503, 383, 103], false⟩

def prefix302 : Boundary :=
  ⟨42, 524288, 23695001252611501343054271201470070416877822770558095, 47195715271843731396971595530708969951112812895928320, [524287, 262111, 131071, 94207, 9397, 5503, 383, 103], false⟩

def prefix303 : Boundary :=
  ⟨44, 131072, 172425859447851598969396611794523297308335, 343435947222405566537061460133051860254720, [131071, 94207, 9397, 8191, 5503, 383, 103], false⟩

def prefix304 : Boundary :=
  ⟨45, 94208, 1315514945700052635360961706209026385, 2620208337573284656807414704384245760, [94207, 9397, 8191, 5503, 383, 103], false⟩

def prefix305 : Boundary :=
  ⟨47, 8192, 1486015658288271171121375315, 2959460852750135086169456640, [8191, 5503, 383, 127, 103, 37, 23], false⟩

def prefix306 : Boundary :=
  ⟨42, 524288, 4363600336935948167162528665887671396204001665440945, 8691414418159897070132457278699490568210011641610240, [524287, 150343, 131071, 13183, 5503, 383, 23], false⟩

def prefix307 : Boundary :=
  ⟨45, 18794, 422363181322786407129887448820327495, 841248908022057594552076729696911360, [18793, 13183, 5503, 383, 23], false⟩

def prefix308 : Boundary :=
  ⟨46, 26162, 69813843260334349910925841835185, 139049362933428991231314477711360, [26161, 25447, 383, 23], false⟩

def prefix309 : Boundary :=
  ⟨48, 3182, 104869842562761697476055, 208854773620138164879360, [3181, 383, 127, 103, 23], false⟩

def prefix310 : Boundary :=
  ⟨49, 384, 32967570752204243155, 65636321062268436480, [383, 127, 103, 43, 37, 23], false⟩

def prefix311 : Boundary :=
  ⟨44, 50894, 1819147449368914470624050091037620997555, 3623310477892574760819977742664681390080, [50893, 8191, 823, 761, 23], false⟩

def prefix312 : Boundary :=
  ⟨49, 762, 65504755463256994885, 130247074607938928640, [761, 103, 43, 37, 23], false⟩

def prefix313 : Boundary :=
  ⟨42, 1048448, 561080769677281460868340445056141701841120427302405, 1117558523102313570237731214261783792657202874941440, [1048447, 524287, 131071, 4933, 1471, 127, 43, 37], false⟩

def prefix314 : Boundary :=
  ⟨41, 1048448, 392199385569807482117196049477358442578856066527372211835, 781182348116702004104736020618700965337726067207066091520, [1048447, 699007, 524287, 131071, 4933, 1471, 37], false⟩

def prefix315 : Boundary :=
  ⟨39, 11184128, 66475827546446833628211304195461083235353541738806666543571662038105915, 132406733490401039419598040074904757759021975737390510980312910885027840, [11184127, 10102783, 4194271, 524287, 262111, 1471, 37], false⟩

def prefix316 : Boundary :=
  ⟨41, 4194272, 588329516792606622586767738235435500057334550400901312315, 1171836105452346735717037343876050107898977904171595857920, [4194271, 524287, 262111, 4933, 1471, 127, 43, 37], false⟩

def prefix317 : Boundary :=
  ⟨41, 1696952, 238030962198372637534684358775663400685791147648151462515, 474110792723879304410514614875990632629306433259406622720, [1696951, 524287, 262111, 131071, 1471, 127, 37], false⟩

def prefix318 : Boundary :=
  ⟨42, 524288, 140269791053703163812440287772400853463530265545765, 279389630775578392559432803565445948164300718735360, [524287, 262111, 131071, 4933, 1471, 127, 43, 37], false⟩

def prefix319 : Boundary :=
  ⟨42, 524222, 140252133156006779181862720411407774374541614296495, 279354459809179794510442701627130901028797247651840, [524221, 131071, 4933, 1471, 127, 43, 37], false⟩

def prefix320 : Boundary :=
  ⟨43, 404114, 412489250262066985534146183093848274116044885, 821594187541565158451005370607646680117411840, [404113, 131071, 8191, 4933, 1471], false⟩

def prefix321 : Boundary :=
  ⟨44, 131072, 1020727495185918259333766008749652384645, 2033075289501391088779417121425257922560, [131071, 8191, 4933, 1471, 127, 43, 37], false⟩

def prefix322 : Boundary :=
  ⟨45, 8192, 8687435594992767402708179104388545, 17303056092087392807226272781434880, [8191, 5503, 2467, 1471, 127, 37], false⟩

def prefix323 : Boundary :=
  ⟨47, 2468, 192732590693591719811705665, 383755353264196369420124160, [2467, 1471, 127, 43, 37], false⟩

def prefix324 : Boundary :=
  ⟨38, 10108928, 8243460934170123073788795482790537604163160839369932125638207873197073665, 16419351921320030576659866229624986581236014610299528937319471151379906560, [10108927, 4194271, 1048573, 16381, 12721, 1471, 127], false⟩

def prefix325 : Boundary :=
  ⟨40, 1048574, 194423177284823015663343551042757861612784546460611667691745, 387252577296490381141650927582735230282902592196725346140160, [1048573, 131071, 16381, 12721, 1471, 617, 127], false⟩

def prefix326 : Boundary :=
  ⟨48, 1472, 78124276730276335553995, 155492444596513926021120, [1471, 617, 127, 43, 37], false⟩

def prefix327 : Boundary :=
  ⟨49, 618, 53109637478094041845, 105633454209588264960, [617, 127, 43, 37, 23], false⟩

def prefix328 : Boundary :=
  ⟨50, 128, 86077208230298285, 170927919432990720, [127, 103, 43, 37, 23], false⟩

def prefix329 : Boundary :=
  ⟨51, 104, 677773293151955, 1335374370570240, [103, 43, 37, 23], false⟩

def prefix330 : Boundary :=
  ⟨43, 146408, 47873788211795494774912733263087831674025616905, 95355022904422507974027624223901517617383342080, [146407, 131071, 18541, 8191, 1471, 47], false⟩

def prefix331 : Boundary :=
  ⟨39, 4194272, 152181787441657022122174894753929809258175320955303975325683975634235155, 303116140128651242020048603738406017230916304255734764157095216037232640, [4194271, 1048573, 770047, 262111, 18541, 18301, 1471], false⟩

def prefix332 : Boundary :=
  ⟨40, 2373248, 55904612848779726384593791388620349851808468023214137998696185485, 111350957337243243953580096686925291771550755574085035540988559360, [2373247, 524287, 524221, 131071, 18301, 1471, 47], false⟩

def prefix333 : Boundary :=
  ⟨43, 262112, 85707968211779005996620048415179702117457010065, 170712637038440470535000332226212191859239813120, [262111, 131071, 18541, 18301, 1471, 47], false⟩

def prefix334 : Boundary :=
  ⟨44, 146408, 365250804615784534907895211473841137048055, 727501090274219573776455873290264264048640, [146407, 18541, 8191, 1471, 47], false⟩

def prefix335 : Boundary :=
  ⟨46, 18302, 134553867647981782765980225775765, 267986097095959648066043369226240, [18301, 8191, 1471, 127, 73, 47], false⟩

def prefix336 : Boundary :=
  ⟨45, 18302, 2204126905941589583489522078432806465, 4390148242626010954617922474664263680, [18301, 16381, 1471, 127, 73, 47], false⟩

def prefix337 : Boundary :=
  ⟨43, 524288, 153451320870397413286062463757634517689162795505, 305644830645591593186039279116409195871684526080, [524287, 131071, 18541, 16381, 9151, 1471, 47], false⟩

def prefix338 : Boundary :=
  ⟨44, 131072, 292685725319142784936613846533739188057615, 582971249858077226993635709984606162780160, [131071, 18541, 16381, 9151, 1471, 47], false⟩

def prefix339 : Boundary :=
  ⟨40, 1048574, 523719785824215311013882243481781979848789775666616323250724462815, 1043146765663177672872593138067477102412028720776987928514778890240, [1048573, 770047, 524221, 131071, 9343, 9151, 1471, 127], false⟩

def prefix340 : Boundary :=
  ⟨42, 524288, 648609159829900980743032887284460731726146294093253365, 1291898915563385478355023686365427998060819799731077120, [524287, 524221, 131071, 9343, 9151, 1471, 127, 47], false⟩

def prefix341 : Boundary :=
  ⟨45, 131072, 9003561313795048302587707609153511545, 17933145362596426905847634497539932160, [131071, 9343, 9151, 8191, 1471, 127, 47], false⟩

def prefix342 : Boundary :=
  ⟨48, 8192, 803438815426316193139015, 1599917914555698181570560, [8191, 1471, 127, 73, 47, 13, 11], false⟩

def prefix343 : Boundary :=
  ⟨46, 131072, 1120694101366240353002317604342005, 2232185405017789916249255690895360, [131071, 26407, 1471, 73, 47, 11], false⟩

def prefix344 : Boundary :=
  ⟨49, 1472, 98088000906643412665, 195302479804162375680, [1471, 127, 73, 47, 13, 11], false⟩

def prefix345 : Boundary :=
  ⟨45, 26408, 1685388024106377359996796955188257455, 3356797033857553549171444172319621120, [26407, 16381, 2161, 73, 11], false⟩

def prefix346 : Boundary :=
  ⟨44, 524288, 503981890640565952873842007340335449785755, 1003831705549673228225897598217352663531520, [524287, 26407, 9343, 8191, 2161, 11], false⟩

def prefix347 : Boundary :=
  ⟨47, 8192, 3896192695941417360588464365, 7759301900986156987208171520, [8191, 3301, 2161, 73, 11], false⟩

def prefix348 : Boundary :=
  ⟨46, 131072, 353808026418464009847616610554105, 704711773633173748340210647695360, [131071, 8191, 2287, 2161, 127, 73], false⟩

def prefix349 : Boundary :=
  ⟨49, 2162, 144098008130017957015, 286850517212363489280, [2161, 127, 73, 13, 11], false⟩

def prefix350 : Boundary :=
  ⟨48, 8192, 908306424237908789388295, 1808602859932528379166720, [8191, 1663, 127, 73, 47, 23, 11], false⟩

def prefix351 : Boundary :=
  ⟨49, 1034, 68881648495283919295, 137189377797217320960, [1033, 127, 73, 23, 13], false⟩

def prefix352 : Boundary :=
  ⟨50, 128, 66681169888948615, 132678315084349440, [127, 73, 47, 23, 13, 11], false⟩

def prefix353 : Boundary :=
  ⟨46, 8192, 337296700653753139773772953655, 671722336590380770136036474880, [8191, 1627, 733, 127, 103, 47], false⟩

def prefix354 : Boundary :=
  ⟨46, 8192, 345579566426969451528108442285, 688195091438646238613486960640, [8191, 1627, 751, 367, 127, 103], false⟩

def prefix355 : Boundary :=
  ⟨43, 262112, 71317735942956509131979671154216949806331595, 142049047265601911379186605322069377474887680, [262111, 131071, 6007, 1627, 367, 127, 103], false⟩

def prefix356 : Boundary :=
  ⟨42, 262112, 15043977173015074905827187772283986042997005644085, 29964394226395129593971139273058602762062706769920, [262111, 210943, 131071, 6007, 1627, 367, 127], false⟩

def prefix357 : Boundary :=
  ⟨44, 131072, 272089824322353923078312894743894570645, 541940267006477808643582153133276528640, [131071, 8191, 6007, 1627, 367, 127, 103], false⟩

def prefix358 : Boundary :=
  ⟨45, 8192, 2075896455526805495329347412805995, 4134676109363386601589829659525120, [8191, 6007, 1627, 367, 127, 103], false⟩

def prefix359 : Boundary :=
  ⟨47, 1628, 42190155832861610490551635, 84008189872881620924497920, [1627, 751, 367, 127, 103], false⟩

def prefix360 : Boundary :=
  ⟨48, 752, 25931257426466877990505, 51602082231499767152640, [751, 367, 127, 103, 37, 11], false⟩

def prefix361 : Boundary :=
  ⟨49, 368, 34528971273591049255, 68619790201462456320, [367, 127, 103, 47, 37, 11], false⟩

def prefix362 : Boundary :=
  ⟨52, 48, 7192446326065, 14007423467520, [47, 37, 23, 13, 11], false⟩

def prefix363 : Boundary :=
  ⟨53, 38, 153030772895, 291821322240, [37, 23, 13, 11], false⟩

def prefix364 : Boundary :=
  ⟨42, 19424, 10546143514918663199299507143108726621901285, 21004952040707607534178009670859338746429440, [19423, 8191, 6007, 823, 733, 127, 43], false⟩

def prefix365 : Boundary :=
  ⟨39, 262112, 51574012394078018243538610509144471916366391693469775017595, 102724331387951266568166296327916962326151605594519995678720, [262111, 155383, 131071, 5503, 823, 751, 733, 127], false⟩

def prefix366 : Boundary :=
  ⟨39, 190754, 37533325904702832822772491694170925491347705036051291223685, 74758412852434287262483189208183800175355280847794329354240, [190753, 155383, 131071, 8191, 5503, 823, 733], false⟩

def prefix367 : Boundary :=
  ⟨41, 131072, 1266316223118262741033329034668134626360397197315, 2522203487122747994523580156461073463039062179840, [131071, 19423, 8191, 5503, 823, 751, 733, 127], false⟩

def prefix368 : Boundary :=
  ⟨43, 8192, 497415423845920544222760962135564443555, 990675735757515102290470932602714849280, [8191, 5503, 823, 751, 733, 607, 127], false⟩

def prefix369 : Boundary :=
  ⟨46, 752, 13408585751747550895170685045, 26664653563976263679386583040, [751, 733, 607, 127, 103, 43], false⟩

def prefix370 : Boundary :=
  ⟨44, 524288, 2436684355722099718717997624292650061595, 4853375735560801444032753864861611458560, [524287, 28387, 8191, 1471, 823, 127, 43], false⟩

def prefix371 : Boundary :=
  ⟨45, 28388, 4647615439105107925083012976275685, 9257079573747256172242648820613120, [28387, 8191, 1471, 823, 127, 43], false⟩

def prefix372 : Boundary :=
  ⟨42, 154592, 1628092605654693792848526870279549837724004174905, 3242766612718466231564809440230237923236579901440, [154591, 131071, 69151, 8191, 823, 127, 43], false⟩

def prefix373 : Boundary :=
  ⟨45, 8192, 1161956365895950393755567757030855, 2314269893436814043060662205153280, [8191, 4831, 2161, 823, 127, 43], false⟩

def prefix374 : Boundary :=
  ⟨44, 16382, 21681668761181499356407593607919098315, 43184950568321090572107285682842501120, [16381, 5503, 2161, 823, 151, 127], false⟩

def prefix375 : Boundary :=
  ⟨48, 824, 13588173681756253034455, 27042164277654595829760, [823, 151, 127, 47, 43, 23], false⟩

def prefix376 : Boundary :=
  ⟨42, 26162, 11786857619730657464267611656642895861150689835, 23476487410859498729683115991694075357833461760, [26161, 15823, 9661, 8191, 6007], false⟩

def prefix377 : Boundary :=
  ⟨44, 9662, 28474418816746168309666626953652147445, 56708205178557229076650538751775211520, [9661, 8191, 6007, 127, 103, 43, 23], false⟩

def prefix378 : Boundary :=
  ⟨45, 8192, 2947357293939154156885066447950745, 5869199459589860181810239986728960, [8191, 6007, 4831, 127, 103, 43, 23], false⟩

def prefix379 : Boundary :=
  ⟨44, 9662, 26085354877402058299999242238379851405, 51951058805389312389794368390441205760, [9661, 8191, 5503, 751, 127, 103, 23], false⟩

def prefix380 : Boundary :=
  ⟨40, 1048448, 30570942174552662404212262986787353116129920721119542081865, 60891261973707452677462635381974028133499326827067594506240, [1048447, 524287, 131071, 26161, 6007, 5503, 4831, 23], false⟩

def prefix381 : Boundary :=
  ⟨42, 131072, 55615167936075823711817124971505070632370115785, 110774082525579408979940254669150354874837237760, [131071, 26161, 8191, 6007, 5503, 4831, 23], false⟩

def prefix382 : Boundary :=
  ⟨42, 154592, 65595016642933201573448903010352712454537834985, 130651756025652862495627775953775723730551439360, [154591, 26161, 8191, 6007, 5503, 23], false⟩

def prefix383 : Boundary :=
  ⟨43, 94208, 1527972272311462803804166016106113375685145, 3043302186960484680235916904038369297694720, [94207, 8191, 6007, 5503, 4831, 127, 103], false⟩

def prefix384 : Boundary :=
  ⟨40, 524288, 1799382673871466638184500154297833151998875982813102507845, 3584012414497172525676618838679724185107778717715749928960, [524287, 131071, 52321, 9661, 6007, 5503, 23], false⟩

def prefix385 : Boundary :=
  ⟨45, 6008, 1980137613056667723762485735938585, 3943368386911937309653754991083520, [6007, 5503, 4831, 127, 103, 23], false⟩

def prefix386 : Boundary :=
  ⟨47, 4832, 59901573219295149775818385, 119250168468203287986831360, [4831, 751, 127, 103, 43, 23], false⟩

def prefix387 : Boundary :=
  ⟨48, 752, 12399414866341368200335, 24679256719412932116480, [751, 151, 127, 103, 43, 23], false⟩

def prefix388 : Boundary :=
  ⟨50, 128, 109341318562811335, 215908950862725120, [127, 103, 47, 43, 23, 19], false⟩

def prefix389 : Boundary :=
  ⟨52, 48, 8358788973535, 16219121909760, [47, 43, 23, 19, 13], false⟩

def prefix390 : Boundary :=
  ⟨53, 44, 177846573905, 337898373120, [43, 23, 19, 13], false⟩

def prefix391 : Boundary :=
  ⟨55, 20, 179824645, 319979520, [19, 13, 11], false⟩

def prefix392 : Boundary :=
  ⟨55, 24, 217682465, 383975424, [23, 13, 11, 5], false⟩

def prefix393 : Boundary :=
  ⟨45, 69248, 815656688365415652862207078541398835, 1624606898508644155834017300149698560, [69247, 16381, 571, 127, 73], false⟩

def prefix394 : Boundary :=
  ⟨46, 16382, 11778946212332890274845221865805, 23460704980774089588638188830720, [16381, 571, 541, 127, 73], false⟩

def prefix395 : Boundary :=
  ⟨43, 138494, 16758478291492945498899197068570672025763423305, 33379423622798507997280341439236471716818452480, [138493, 131071, 18541, 8191, 571], false⟩

def prefix396 : Boundary :=
  ⟨40, 524288, 2548473330252588105543296642471882757897808226986974117418875095, 5076051370298307974269112387258088956425316358284215820620922880, [524287, 524221, 292351, 131071, 69247, 18541], false⟩

def prefix397 : Boundary :=
  ⟨44, 131072, 121005959084523734043592073740699327949885, 241017109931105376386560727823851370577920, [131071, 69247, 18541, 8191, 571], false⟩

def prefix398 : Boundary :=
  ⟨47, 8192, 719061486620651381163861905, 1432102611450011572984872960, [8191, 571, 541, 127, 73], false⟩

def prefix399 : Boundary :=
  ⟨46, 262112, 35087730934175021361469838306673995, 69887307346364124330954197418639360, [262111, 131071, 541, 103, 73, 11], false⟩

def prefix400 : Boundary :=
  ⟨41, 33554168, 572652434762156528333638569403694267533138110132385326823024757495, 1140610994417575306138966603973581490655685793497470529659658567680, [33554167, 1048573, 262111, 210943, 541, 73, 11], false⟩

def prefix401 : Boundary :=
  ⟨42, 4431872, 18033302713138262386129216621541588966196691658227626325985, 35918789855290557091405647899308953437973220252861606133760, [4431871, 1048573, 262111, 210943, 131071, 73, 11], false⟩

def prefix402 : Boundary :=
  ⟨45, 262112, 7401511226447681531052532101924732527285, 14742308160871433842868802220277461155840, [262111, 210943, 131071, 541, 73, 11], false⟩

def prefix403 : Boundary :=
  ⟨46, 149504, 20013357080977022019693279703494635, 39862470995264703805911123225477120, [149503, 131071, 8191, 541, 103, 11], false⟩

def prefix404 : Boundary :=
  ⟨47, 131072, 133865922964602864288297089045, 266631468022693063770274529280, [131071, 8191, 541, 103, 73, 11], false⟩

def prefix405 : Boundary :=
  ⟨46, 524288, 37079466440932966476037589913090155, 73854783590541797119855882414325760, [524287, 69247, 8191, 103, 73, 11], false⟩

def prefix406 : Boundary :=
  ⟨48, 8192, 1021323732668575537596395, 2034236663991493711626240, [8191, 541, 103, 73, 11], false⟩

def prefix407 : Boundary :=
  ⟨49, 542, 124688527978094925845, 248319905272399134720, [541, 103, 73, 11], false⟩

def prefix408 : Boundary :=
  ⟨51, 74, 553219551039155, 1101333670133760, [73, 67, 13, 11], false⟩

def prefix409 : Boundary :=
  ⟨46, 30782, 15227228697274790987006218831423595, 30329092018930128292858807304847360, [30781, 8191, 5503, 541], false⟩

def prefix410 : Boundary :=
  ⟨48, 8192, 32141882369681122607513945, 64012902590800933095997440, [8191, 5503, 541, 37, 13], false⟩

def prefix411 : Boundary :=
  ⟨47, 69248, 1555947517310535809220077652335, 3099070051177825043939265085440, [69247, 8191, 3847, 43], false⟩

def prefix412 : Boundary :=
  ⟨50, 542, 713074438496885465, 1419708398127022080, [541, 43, 37, 13], false⟩

def prefix413 : Boundary :=
  ⟨53, 38, 113109701705, 218865991680, [37, 17, 13, 11], false⟩

def prefix414 : Boundary :=
  ⟨45, 274424, 1918344213109691894240466831340265708705, 3820942475390753661633852999946249175040, [274423, 16381, 13183, 127, 43, 19], false⟩

def prefix415 : Boundary :=
  ⟨46, 34304, 6990464403893594539234928673399335, 13923499677108247316684593912872960, [34303, 16381, 13183, 127, 43, 19], false⟩

def prefix416 : Boundary :=
  ⟨49, 8192, 943668075167768665715, 1879271508309159444480, [8191, 127, 103, 67, 43, 19], false⟩

def prefix417 : Boundary :=
  ⟨45, 524288, 19701709324545186794129817691408705880435, 39241880686714057033828648793213459496960, [524287, 131071, 34303, 13183, 5503, 127, 19], false⟩

def prefix418 : Boundary :=
  ⟨47, 34304, 286700338128024043367460471155, 571044521154749338658128527360, [34303, 13183, 5503, 127, 19], false⟩

def prefix419 : Boundary :=
  ⟨45, 131072, 73451242316323032418936451974297701605, 146299669336831023654455800337667194880, [131071, 110281, 8191, 5503, 151], false⟩

def prefix420 : Boundary :=
  ⟨47, 8192, 5081498915491327614294364355, 10121124908526340890395934720, [8191, 5503, 823, 151, 67], false⟩

def prefix421 : Boundary :=
  ⟨50, 152, 136979495788380245, 272416371596328960, [151, 103, 67, 43], false⟩

def prefix422 : Boundary :=
  ⟨52, 68, 8807271638165, 17232817029120, [67, 43, 19, 13], false⟩

def prefix423 : Boundary :=
  ⟨54, 20, 3057018965, 5759631360, [19, 17, 13, 11], false⟩

def prefix424 : Boundary :=
  ⟨56, 14, 9464455, 15998976, [13, 11, 5], false⟩

def prefix425 : Boundary :=
  ⟨56, 20, 13832665, 22855680, [19, 11, 7], false⟩

def prefix426 : Boundary :=
  ⟨58, 8, 66185, 95232, [7, 5], false⟩

def prefix427 : Boundary :=
  ⟨60, 3, 1891, 1984, [], false⟩

/- The four groups keep the independent kernel computations small. Each group
exports the boundaries needed by later parts of the search. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group0 : prefix0.valid ∧ prefix2.valid ∧ prefix15.valid ∧ prefix16.valid ∧ prefix70.valid ∧ prefix83.valid ∧ prefix84.valid ∧ prefix105.valid ∧ prefix106.valid := by
  have closed0 : prefix0.valid := closeCuts emptyCuts (by decide +kernel)
  have closed1 : prefix1.valid := closeCuts emptyCuts (by decide +kernel)
  have closed2 : prefix2.valid := closeCuts (addCut closed1 emptyCuts) (by decide +kernel)
  have closed3 : prefix3.valid := closeCuts emptyCuts (by decide +kernel)
  have closed4 : prefix4.valid := closeCuts (addCut closed3 emptyCuts) (by decide +kernel)
  have closed5 : prefix5.valid := closeCuts emptyCuts (by decide +kernel)
  have closed6 : prefix6.valid := closeCuts (addCut closed5 emptyCuts) (by decide +kernel)
  have closed7 : prefix7.valid := closeCuts emptyCuts (by decide +kernel)
  have closed8 : prefix8.valid := closeCuts emptyCuts (by decide +kernel)
  have closed9 : prefix9.valid := closeCuts (addCut closed8 emptyCuts) (by decide +kernel)
  have closed10 : prefix10.valid := closeCuts emptyCuts (by decide +kernel)
  have closed11 : prefix11.valid := closeCuts (addCut closed9 (addCut closed10 emptyCuts)) (by decide +kernel)
  have closed12 : prefix12.valid := closeCuts (addCut closed4 (addCut closed6 (addCut closed7 (addCut closed11 emptyCuts)))) (by decide +kernel)
  have closed13 : prefix13.valid := closeCuts (addCut closed12 emptyCuts) (by decide +kernel)
  have closed14 : prefix14.valid := closeCuts (addCut closed13 emptyCuts) (by decide +kernel)
  have closed15 : prefix15.valid := closeCuts (addCut closed14 emptyCuts) (by decide +kernel)
  have closed16 : prefix16.valid := closeCuts emptyCuts (by decide +kernel)
  have closed17 : prefix17.valid := closeCuts emptyCuts (by decide +kernel)
  have closed18 : prefix18.valid := closeCuts emptyCuts (by decide +kernel)
  have closed19 : prefix19.valid := closeCuts (addCut closed17 (addCut closed18 emptyCuts)) (by decide +kernel)
  have closed20 : prefix20.valid := closeCuts (addCut closed19 emptyCuts) (by decide +kernel)
  have closed21 : prefix21.valid := closeCuts (addCut closed20 emptyCuts) (by decide +kernel)
  have closed22 : prefix22.valid := closeCuts (addCut closed21 emptyCuts) (by decide +kernel)
  have closed23 : prefix23.valid := closeCuts (addCut closed22 emptyCuts) (by decide +kernel)
  have closed24 : prefix24.valid := closeCuts emptyCuts (by decide +kernel)
  have closed25 : prefix25.valid := closeCuts emptyCuts (by decide +kernel)
  have closed26 : prefix26.valid := closeCuts (addCut closed24 (addCut closed25 emptyCuts)) (by decide +kernel)
  have closed27 : prefix27.valid := closeCuts emptyCuts (by decide +kernel)
  have closed28 : prefix28.valid := closeCuts (addCut closed26 (addCut closed27 emptyCuts)) (by decide +kernel)
  have closed29 : prefix29.valid := closeCuts emptyCuts (by decide +kernel)
  have closed30 : prefix30.valid := closeCuts (addCut closed29 emptyCuts) (by decide +kernel)
  have closed31 : prefix31.valid := closeCuts (addCut closed23 (addCut closed28 (addCut closed30 emptyCuts))) (by decide +kernel)
  have closed32 : prefix32.valid := closeCuts emptyCuts (by decide +kernel)
  have closed33 : prefix33.valid := closeCuts emptyCuts (by decide +kernel)
  have closed34 : prefix34.valid := closeCuts (addCut closed32 (addCut closed33 emptyCuts)) (by decide +kernel)
  have closed35 : prefix35.valid := closeCuts emptyCuts (by decide +kernel)
  have closed36 : prefix36.valid := closeCuts emptyCuts (by decide +kernel)
  have closed37 : prefix37.valid := closeCuts (addCut closed35 (addCut closed36 emptyCuts)) (by decide +kernel)
  have closed38 : prefix38.valid := closeCuts (addCut closed34 (addCut closed37 emptyCuts)) (by decide +kernel)
  have closed39 : prefix39.valid := closeCuts emptyCuts (by decide +kernel)
  have closed40 : prefix40.valid := closeCuts (addCut closed38 (addCut closed39 emptyCuts)) (by decide +kernel)
  have closed41 : prefix41.valid := closeCuts emptyCuts (by decide +kernel)
  have closed42 : prefix42.valid := closeCuts (addCut closed41 emptyCuts) (by decide +kernel)
  have closed43 : prefix43.valid := closeCuts emptyCuts (by decide +kernel)
  have closed44 : prefix44.valid := closeCuts (addCut closed43 emptyCuts) (by decide +kernel)
  have closed45 : prefix45.valid := closeCuts (addCut closed31 (addCut closed40 (addCut closed42 (addCut closed44 emptyCuts)))) (by decide +kernel)
  have closed46 : prefix46.valid := closeCuts emptyCuts (by decide +kernel)
  have closed47 : prefix47.valid := closeCuts emptyCuts (by decide +kernel)
  have closed48 : prefix48.valid := closeCuts (addCut closed45 (addCut closed46 (addCut closed47 emptyCuts))) (by decide +kernel)
  have closed49 : prefix49.valid := closeCuts emptyCuts (by decide +kernel)
  have closed50 : prefix50.valid := closeCuts (addCut closed49 emptyCuts) (by decide +kernel)
  have closed51 : prefix51.valid := closeCuts (addCut closed50 emptyCuts) (by decide +kernel)
  have closed52 : prefix52.valid := closeCuts emptyCuts (by decide +kernel)
  have closed53 : prefix53.valid := closeCuts emptyCuts (by decide +kernel)
  have closed54 : prefix54.valid := closeCuts (addCut closed53 emptyCuts) (by decide +kernel)
  have closed55 : prefix55.valid := closeCuts (addCut closed54 emptyCuts) (by decide +kernel)
  have closed56 : prefix56.valid := closeCuts (addCut closed55 emptyCuts) (by decide +kernel)
  have closed57 : prefix57.valid := closeCuts emptyCuts (by decide +kernel)
  have closed58 : prefix58.valid := closeCuts (addCut closed51 (addCut closed52 (addCut closed56 (addCut closed57 emptyCuts)))) (by decide +kernel)
  have closed59 : prefix59.valid := closeCuts emptyCuts (by decide +kernel)
  have closed60 : prefix60.valid := closeCuts (addCut closed58 (addCut closed59 emptyCuts)) (by decide +kernel)
  have closed61 : prefix61.valid := closeCuts (addCut closed48 (addCut closed60 emptyCuts)) (by decide +kernel)
  have closed62 : prefix62.valid := closeCuts emptyCuts (by decide +kernel)
  have closed63 : prefix63.valid := closeCuts emptyCuts (by decide +kernel)
  have closed64 : prefix64.valid := closeCuts (addCut closed63 emptyCuts) (by decide +kernel)
  have closed65 : prefix65.valid := closeCuts (addCut closed62 (addCut closed64 emptyCuts)) (by decide +kernel)
  have closed66 : prefix66.valid := closeCuts emptyCuts (by decide +kernel)
  have closed67 : prefix67.valid := closeCuts emptyCuts (by decide +kernel)
  have closed68 : prefix68.valid := closeCuts emptyCuts (by decide +kernel)
  have closed69 : prefix69.valid := closeCuts emptyCuts (by decide +kernel)
  have closed70 : prefix70.valid := closeCuts (addCut closed61 (addCut closed65 (addCut closed66 (addCut closed67 (addCut closed68 (addCut closed69 emptyCuts)))))) (by decide +kernel)
  have closed71 : prefix71.valid := closeCuts emptyCuts (by decide +kernel)
  have closed72 : prefix72.valid := closeCuts (addCut closed71 emptyCuts) (by decide +kernel)
  have closed73 : prefix73.valid := closeCuts emptyCuts (by decide +kernel)
  have closed74 : prefix74.valid := closeCuts (addCut closed72 (addCut closed73 emptyCuts)) (by decide +kernel)
  have closed75 : prefix75.valid := closeCuts (addCut closed74 emptyCuts) (by decide +kernel)
  have closed76 : prefix76.valid := closeCuts emptyCuts (by decide +kernel)
  have closed77 : prefix77.valid := closeCuts (addCut closed76 emptyCuts) (by decide +kernel)
  have closed78 : prefix78.valid := closeCuts emptyCuts (by decide +kernel)
  have closed79 : prefix79.valid := closeCuts emptyCuts (by decide +kernel)
  have closed80 : prefix80.valid := closeCuts (addCut closed77 (addCut closed78 (addCut closed79 emptyCuts))) (by decide +kernel)
  have closed81 : prefix81.valid := closeCuts (addCut closed80 emptyCuts) (by decide +kernel)
  have closed82 : prefix82.valid := closeCuts emptyCuts (by decide +kernel)
  have closed83 : prefix83.valid := closeCuts (addCut closed75 (addCut closed81 (addCut closed82 emptyCuts))) (by decide +kernel)
  have closed84 : prefix84.valid := closeCuts emptyCuts (by decide +kernel)
  have closed85 : prefix85.valid := closeCuts emptyCuts (by decide +kernel)
  have closed86 : prefix86.valid := closeCuts (addCut closed85 emptyCuts) (by decide +kernel)
  have closed87 : prefix87.valid := closeCuts emptyCuts (by decide +kernel)
  have closed88 : prefix88.valid := closeCuts emptyCuts (by decide +kernel)
  have closed89 : prefix89.valid := closeCuts (addCut closed86 (addCut closed87 (addCut closed88 emptyCuts))) (by decide +kernel)
  have closed90 : prefix90.valid := closeCuts emptyCuts (by decide +kernel)
  have closed91 : prefix91.valid := closeCuts (addCut closed89 (addCut closed90 emptyCuts)) (by decide +kernel)
  have closed92 : prefix92.valid := closeCuts (addCut closed91 emptyCuts) (by decide +kernel)
  have closed93 : prefix93.valid := closeCuts emptyCuts (by decide +kernel)
  have closed94 : prefix94.valid := closeCuts emptyCuts (by decide +kernel)
  have closed95 : prefix95.valid := closeCuts (addCut closed94 emptyCuts) (by decide +kernel)
  have closed96 : prefix96.valid := closeCuts (addCut closed95 emptyCuts) (by decide +kernel)
  have closed97 : prefix97.valid := closeCuts emptyCuts (by decide +kernel)
  have closed98 : prefix98.valid := closeCuts (addCut closed96 (addCut closed97 emptyCuts)) (by decide +kernel)
  have closed99 : prefix99.valid := closeCuts (addCut closed98 emptyCuts) (by decide +kernel)
  have closed100 : prefix100.valid := closeCuts (addCut closed99 emptyCuts) (by decide +kernel)
  have closed101 : prefix101.valid := closeCuts emptyCuts (by decide +kernel)
  have closed102 : prefix102.valid := closeCuts (addCut closed101 emptyCuts) (by decide +kernel)
  have closed103 : prefix103.valid := closeCuts (addCut closed93 (addCut closed100 (addCut closed102 emptyCuts))) (by decide +kernel)
  have closed104 : prefix104.valid := closeCuts emptyCuts (by decide +kernel)
  have closed105 : prefix105.valid := closeCuts (addCut closed92 (addCut closed103 (addCut closed104 emptyCuts))) (by decide +kernel)
  have closed106 : prefix106.valid := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed0, closed2, closed15, closed16, closed70, closed83, closed84, closed105, closed106⟩

theorem closed0 : prefix0.valid := group0.1

theorem closed2 : prefix2.valid := group0.2.1

theorem closed15 : prefix15.valid := group0.2.2.1

theorem closed16 : prefix16.valid := group0.2.2.2.1

theorem closed70 : prefix70.valid := group0.2.2.2.2.1

theorem closed83 : prefix83.valid := group0.2.2.2.2.2.1

theorem closed84 : prefix84.valid := group0.2.2.2.2.2.2.1

theorem closed105 : prefix105.valid := group0.2.2.2.2.2.2.2.1

theorem closed106 : prefix106.valid := group0.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group1 : prefix148.valid ∧ prefix198.valid ∧ prefix199.valid ∧ prefix200.valid ∧ prefix201.valid ∧ prefix206.valid ∧ prefix211.valid ∧ prefix212.valid ∧ prefix213.valid := by
  have closed107 : prefix107.valid := closeCuts (addCut closed106 emptyCuts) (by decide +kernel)
  have closed108 : prefix108.valid := closeCuts emptyCuts (by decide +kernel)
  have closed109 : prefix109.valid := closeCuts (addCut closed108 emptyCuts) (by decide +kernel)
  have closed110 : prefix110.valid := closeCuts emptyCuts (by decide +kernel)
  have closed111 : prefix111.valid := closeCuts emptyCuts (by decide +kernel)
  have closed112 : prefix112.valid := closeCuts emptyCuts (by decide +kernel)
  have closed113 : prefix113.valid := closeCuts emptyCuts (by decide +kernel)
  have closed114 : prefix114.valid := closeCuts (addCut closed112 (addCut closed113 emptyCuts)) (by decide +kernel)
  have closed115 : prefix115.valid := closeCuts emptyCuts (by decide +kernel)
  have closed116 : prefix116.valid := closeCuts emptyCuts (by decide +kernel)
  have closed117 : prefix117.valid := closeCuts (addCut closed116 emptyCuts) (by decide +kernel)
  have closed118 : prefix118.valid := closeCuts (addCut closed109 (addCut closed110 (addCut closed111 (addCut closed114 (addCut closed115 (addCut closed117 emptyCuts)))))) (by decide +kernel)
  have closed119 : prefix119.valid := closeCuts emptyCuts (by decide +kernel)
  have closed120 : prefix120.valid := closeCuts emptyCuts (by decide +kernel)
  have closed121 : prefix121.valid := closeCuts emptyCuts (by decide +kernel)
  have closed122 : prefix122.valid := closeCuts emptyCuts (by decide +kernel)
  have closed123 : prefix123.valid := closeCuts emptyCuts (by decide +kernel)
  have closed124 : prefix124.valid := closeCuts (addCut closed120 (addCut closed121 (addCut closed122 (addCut closed123 emptyCuts)))) (by decide +kernel)
  have closed125 : prefix125.valid := closeCuts emptyCuts (by decide +kernel)
  have closed126 : prefix126.valid := closeCuts emptyCuts (by decide +kernel)
  have closed127 : prefix127.valid := closeCuts emptyCuts (by decide +kernel)
  have closed128 : prefix128.valid := closeCuts (addCut closed125 (addCut closed126 (addCut closed127 emptyCuts))) (by decide +kernel)
  have closed129 : prefix129.valid := closeCuts (addCut closed128 emptyCuts) (by decide +kernel)
  have closed130 : prefix130.valid := closeCuts (addCut closed129 emptyCuts) (by decide +kernel)
  have closed131 : prefix131.valid := closeCuts emptyCuts (by decide +kernel)
  have closed132 : prefix132.valid := closeCuts emptyCuts (by decide +kernel)
  have closed133 : prefix133.valid := closeCuts (addCut closed132 emptyCuts) (by decide +kernel)
  have closed134 : prefix134.valid := closeCuts (addCut closed131 (addCut closed133 emptyCuts)) (by decide +kernel)
  have closed135 : prefix135.valid := closeCuts (addCut closed134 emptyCuts) (by decide +kernel)
  have closed136 : prefix136.valid := closeCuts emptyCuts (by decide +kernel)
  have closed137 : prefix137.valid := closeCuts (addCut closed136 emptyCuts) (by decide +kernel)
  have closed138 : prefix138.valid := closeCuts (addCut closed137 emptyCuts) (by decide +kernel)
  have closed139 : prefix139.valid := closeCuts (addCut closed135 (addCut closed138 emptyCuts)) (by decide +kernel)
  have closed140 : prefix140.valid := closeCuts emptyCuts (by decide +kernel)
  have closed141 : prefix141.valid := closeCuts emptyCuts (by decide +kernel)
  have closed142 : prefix142.valid := closeCuts (addCut closed141 emptyCuts) (by decide +kernel)
  have closed143 : prefix143.valid := closeCuts (addCut closed142 emptyCuts) (by decide +kernel)
  have closed144 : prefix144.valid := closeCuts (addCut closed140 (addCut closed143 emptyCuts)) (by decide +kernel)
  have closed145 : prefix145.valid := closeCuts emptyCuts (by decide +kernel)
  have closed146 : prefix146.valid := closeCuts emptyCuts (by decide +kernel)
  have closed147 : prefix147.valid := closeCuts (addCut closed145 (addCut closed146 emptyCuts)) (by decide +kernel)
  have closed148 : prefix148.valid := closeCuts (addCut closed84 (addCut closed105 (addCut closed107 (addCut closed118 (addCut closed119 (addCut closed124 (addCut closed130 (addCut closed139 (addCut closed144 (addCut closed147 emptyCuts)))))))))) (by decide +kernel)
  have closed149 : prefix149.valid := closeCuts emptyCuts (by decide +kernel)
  have closed150 : prefix150.valid := closeCuts emptyCuts (by decide +kernel)
  have closed151 : prefix151.valid := closeCuts emptyCuts (by decide +kernel)
  have closed152 : prefix152.valid := closeCuts (addCut closed151 emptyCuts) (by decide +kernel)
  have closed153 : prefix153.valid := closeCuts (addCut closed152 emptyCuts) (by decide +kernel)
  have closed154 : prefix154.valid := closeCuts emptyCuts (by decide +kernel)
  have closed155 : prefix155.valid := closeCuts (addCut closed154 emptyCuts) (by decide +kernel)
  have closed156 : prefix156.valid := closeCuts (addCut closed153 (addCut closed155 emptyCuts)) (by decide +kernel)
  have closed157 : prefix157.valid := closeCuts emptyCuts (by decide +kernel)
  have closed158 : prefix158.valid := closeCuts emptyCuts (by decide +kernel)
  have closed159 : prefix159.valid := closeCuts emptyCuts (by decide +kernel)
  have closed160 : prefix160.valid := closeCuts (addCut closed158 (addCut closed159 emptyCuts)) (by decide +kernel)
  have closed161 : prefix161.valid := closeCuts (addCut closed157 (addCut closed160 emptyCuts)) (by decide +kernel)
  have closed162 : prefix162.valid := closeCuts emptyCuts (by decide +kernel)
  have closed163 : prefix163.valid := closeCuts emptyCuts (by decide +kernel)
  have closed164 : prefix164.valid := closeCuts (addCut closed150 (addCut closed156 (addCut closed161 (addCut closed162 (addCut closed163 emptyCuts))))) (by decide +kernel)
  have closed165 : prefix165.valid := closeCuts emptyCuts (by decide +kernel)
  have closed166 : prefix166.valid := closeCuts emptyCuts (by decide +kernel)
  have closed167 : prefix167.valid := closeCuts emptyCuts (by decide +kernel)
  have closed168 : prefix168.valid := closeCuts (addCut closed166 (addCut closed167 emptyCuts)) (by decide +kernel)
  have closed169 : prefix169.valid := closeCuts emptyCuts (by decide +kernel)
  have closed170 : prefix170.valid := closeCuts emptyCuts (by decide +kernel)
  have closed171 : prefix171.valid := closeCuts (addCut closed169 (addCut closed170 emptyCuts)) (by decide +kernel)
  have closed172 : prefix172.valid := closeCuts emptyCuts (by decide +kernel)
  have closed173 : prefix173.valid := closeCuts (addCut closed171 (addCut closed172 emptyCuts)) (by decide +kernel)
  have closed174 : prefix174.valid := closeCuts emptyCuts (by decide +kernel)
  have closed175 : prefix175.valid := closeCuts (addCut closed174 emptyCuts) (by decide +kernel)
  have closed176 : prefix176.valid := closeCuts (addCut closed175 emptyCuts) (by decide +kernel)
  have closed177 : prefix177.valid := closeCuts (addCut closed176 emptyCuts) (by decide +kernel)
  have closed178 : prefix178.valid := closeCuts emptyCuts (by decide +kernel)
  have closed179 : prefix179.valid := closeCuts (addCut closed178 emptyCuts) (by decide +kernel)
  have closed180 : prefix180.valid := closeCuts (addCut closed179 emptyCuts) (by decide +kernel)
  have closed181 : prefix181.valid := closeCuts (addCut closed180 emptyCuts) (by decide +kernel)
  have closed182 : prefix182.valid := closeCuts emptyCuts (by decide +kernel)
  have closed183 : prefix183.valid := closeCuts (addCut closed182 emptyCuts) (by decide +kernel)
  have closed184 : prefix184.valid := closeCuts (addCut closed183 emptyCuts) (by decide +kernel)
  have closed185 : prefix185.valid := closeCuts (addCut closed173 (addCut closed177 (addCut closed181 (addCut closed184 emptyCuts)))) (by decide +kernel)
  have closed186 : prefix186.valid := closeCuts emptyCuts (by decide +kernel)
  have closed187 : prefix187.valid := closeCuts emptyCuts (by decide +kernel)
  have closed188 : prefix188.valid := closeCuts (addCut closed187 emptyCuts) (by decide +kernel)
  have closed189 : prefix189.valid := closeCuts emptyCuts (by decide +kernel)
  have closed190 : prefix190.valid := closeCuts (addCut closed188 (addCut closed189 emptyCuts)) (by decide +kernel)
  have closed191 : prefix191.valid := closeCuts emptyCuts (by decide +kernel)
  have closed192 : prefix192.valid := closeCuts (addCut closed191 emptyCuts) (by decide +kernel)
  have closed193 : prefix193.valid := closeCuts emptyCuts (by decide +kernel)
  have closed194 : prefix194.valid := closeCuts emptyCuts (by decide +kernel)
  have closed195 : prefix195.valid := closeCuts (addCut closed193 (addCut closed194 emptyCuts)) (by decide +kernel)
  have closed196 : prefix196.valid := closeCuts emptyCuts (by decide +kernel)
  have closed197 : prefix197.valid := closeCuts emptyCuts (by decide +kernel)
  have closed198 : prefix198.valid := closeCuts (addCut closed149 (addCut closed164 (addCut closed165 (addCut closed168 (addCut closed185 (addCut closed186 (addCut closed190 (addCut closed192 (addCut closed195 (addCut closed196 (addCut closed197 emptyCuts))))))))))) (by decide +kernel)
  have closed199 : prefix199.valid := closeCuts emptyCuts (by decide +kernel)
  have closed200 : prefix200.valid := closeCuts emptyCuts (by decide +kernel)
  have closed201 : prefix201.valid := closeCuts emptyCuts (by decide +kernel)
  have closed202 : prefix202.valid := closeCuts emptyCuts (by decide +kernel)
  have closed203 : prefix203.valid := closeCuts (addCut closed202 emptyCuts) (by decide +kernel)
  have closed204 : prefix204.valid := closeCuts emptyCuts (by decide +kernel)
  have closed205 : prefix205.valid := closeCuts emptyCuts (by decide +kernel)
  have closed206 : prefix206.valid := closeCuts (addCut closed203 (addCut closed204 (addCut closed205 emptyCuts))) (by decide +kernel)
  have closed207 : prefix207.valid := closeCuts emptyCuts (by decide +kernel)
  have closed208 : prefix208.valid := closeCuts emptyCuts (by decide +kernel)
  have closed209 : prefix209.valid := closeCuts (addCut closed207 (addCut closed208 emptyCuts)) (by decide +kernel)
  have closed210 : prefix210.valid := closeCuts emptyCuts (by decide +kernel)
  have closed211 : prefix211.valid := closeCuts (addCut closed209 (addCut closed210 emptyCuts)) (by decide +kernel)
  have closed212 : prefix212.valid := closeCuts emptyCuts (by decide +kernel)
  have closed213 : prefix213.valid := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed148, closed198, closed199, closed200, closed201, closed206, closed211, closed212, closed213⟩

theorem closed148 : prefix148.valid := group1.1

theorem closed198 : prefix198.valid := group1.2.1

theorem closed199 : prefix199.valid := group1.2.2.1

theorem closed200 : prefix200.valid := group1.2.2.2.1

theorem closed201 : prefix201.valid := group1.2.2.2.2.1

theorem closed206 : prefix206.valid := group1.2.2.2.2.2.1

theorem closed211 : prefix211.valid := group1.2.2.2.2.2.2.1

theorem closed212 : prefix212.valid := group1.2.2.2.2.2.2.2.1

theorem closed213 : prefix213.valid := group1.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group2 : prefix268.valid ∧ prefix310.valid ∧ prefix312.valid ∧ prefix313.valid ∧ prefix314.valid ∧ prefix318.valid ∧ prefix319.valid ∧ prefix320.valid := by
  have closed214 : prefix214.valid := closeCuts emptyCuts (by decide +kernel)
  have closed215 : prefix215.valid := closeCuts (addCut closed198 (addCut closed199 (addCut closed200 (addCut closed201 (addCut closed206 (addCut closed211 (addCut closed212 (addCut closed213 (addCut closed214 emptyCuts))))))))) (by decide +kernel)
  have closed216 : prefix216.valid := closeCuts emptyCuts (by decide +kernel)
  have closed217 : prefix217.valid := closeCuts (addCut closed216 emptyCuts) (by decide +kernel)
  have closed218 : prefix218.valid := closeCuts (addCut closed217 emptyCuts) (by decide +kernel)
  have closed219 : prefix219.valid := closeCuts (addCut closed218 emptyCuts) (by decide +kernel)
  have closed220 : prefix220.valid := closeCuts emptyCuts (by decide +kernel)
  have closed221 : prefix221.valid := closeCuts (addCut closed220 emptyCuts) (by decide +kernel)
  have closed222 : prefix222.valid := closeCuts (addCut closed215 (addCut closed219 (addCut closed221 emptyCuts))) (by decide +kernel)
  have closed223 : prefix223.valid := closeCuts emptyCuts (by decide +kernel)
  have closed224 : prefix224.valid := closeCuts emptyCuts (by decide +kernel)
  have closed225 : prefix225.valid := closeCuts emptyCuts (by decide +kernel)
  have closed226 : prefix226.valid := closeCuts emptyCuts (by decide +kernel)
  have closed227 : prefix227.valid := closeCuts (addCut closed224 (addCut closed225 (addCut closed226 emptyCuts))) (by decide +kernel)
  have closed228 : prefix228.valid := closeCuts emptyCuts (by decide +kernel)
  have closed229 : prefix229.valid := closeCuts (addCut closed228 emptyCuts) (by decide +kernel)
  have closed230 : prefix230.valid := closeCuts (addCut closed227 (addCut closed229 emptyCuts)) (by decide +kernel)
  have closed231 : prefix231.valid := closeCuts (addCut closed230 emptyCuts) (by decide +kernel)
  have closed232 : prefix232.valid := closeCuts emptyCuts (by decide +kernel)
  have closed233 : prefix233.valid := closeCuts emptyCuts (by decide +kernel)
  have closed234 : prefix234.valid := closeCuts emptyCuts (by decide +kernel)
  have closed235 : prefix235.valid := closeCuts emptyCuts (by decide +kernel)
  have closed236 : prefix236.valid := closeCuts (addCut closed235 emptyCuts) (by decide +kernel)
  have closed237 : prefix237.valid := closeCuts emptyCuts (by decide +kernel)
  have closed238 : prefix238.valid := closeCuts (addCut closed237 emptyCuts) (by decide +kernel)
  have closed239 : prefix239.valid := closeCuts emptyCuts (by decide +kernel)
  have closed240 : prefix240.valid := closeCuts emptyCuts (by decide +kernel)
  have closed241 : prefix241.valid := closeCuts emptyCuts (by decide +kernel)
  have closed242 : prefix242.valid := closeCuts emptyCuts (by decide +kernel)
  have closed243 : prefix243.valid := closeCuts (addCut closed236 (addCut closed238 (addCut closed239 (addCut closed240 (addCut closed241 (addCut closed242 emptyCuts)))))) (by decide +kernel)
  have closed244 : prefix244.valid := closeCuts emptyCuts (by decide +kernel)
  have closed245 : prefix245.valid := closeCuts (addCut closed243 (addCut closed244 emptyCuts)) (by decide +kernel)
  have closed246 : prefix246.valid := closeCuts emptyCuts (by decide +kernel)
  have closed247 : prefix247.valid := closeCuts emptyCuts (by decide +kernel)
  have closed248 : prefix248.valid := closeCuts (addCut closed245 (addCut closed246 (addCut closed247 emptyCuts))) (by decide +kernel)
  have closed249 : prefix249.valid := closeCuts (addCut closed233 (addCut closed234 (addCut closed248 emptyCuts))) (by decide +kernel)
  have closed250 : prefix250.valid := closeCuts emptyCuts (by decide +kernel)
  have closed251 : prefix251.valid := closeCuts emptyCuts (by decide +kernel)
  have closed252 : prefix252.valid := closeCuts emptyCuts (by decide +kernel)
  have closed253 : prefix253.valid := closeCuts (addCut closed252 emptyCuts) (by decide +kernel)
  have closed254 : prefix254.valid := closeCuts (addCut closed249 (addCut closed250 (addCut closed251 (addCut closed253 emptyCuts)))) (by decide +kernel)
  have closed255 : prefix255.valid := closeCuts emptyCuts (by decide +kernel)
  have closed256 : prefix256.valid := closeCuts emptyCuts (by decide +kernel)
  have closed257 : prefix257.valid := closeCuts emptyCuts (by decide +kernel)
  have closed258 : prefix258.valid := closeCuts emptyCuts (by decide +kernel)
  have closed259 : prefix259.valid := closeCuts (addCut closed258 emptyCuts) (by decide +kernel)
  have closed260 : prefix260.valid := closeCuts (addCut closed257 (addCut closed259 emptyCuts)) (by decide +kernel)
  have closed261 : prefix261.valid := closeCuts emptyCuts (by decide +kernel)
  have closed262 : prefix262.valid := closeCuts (addCut closed261 emptyCuts) (by decide +kernel)
  have closed263 : prefix263.valid := closeCuts emptyCuts (by decide +kernel)
  have closed264 : prefix264.valid := closeCuts (addCut closed260 (addCut closed262 (addCut closed263 emptyCuts))) (by decide +kernel)
  have closed265 : prefix265.valid := closeCuts emptyCuts (by decide +kernel)
  have closed266 : prefix266.valid := closeCuts (addCut closed265 emptyCuts) (by decide +kernel)
  have closed267 : prefix267.valid := closeCuts emptyCuts (by decide +kernel)
  have closed268 : prefix268.valid := closeCuts (addCut closed148 (addCut closed222 (addCut closed223 (addCut closed231 (addCut closed232 (addCut closed254 (addCut closed255 (addCut closed256 (addCut closed264 (addCut closed266 (addCut closed267 emptyCuts))))))))))) (by decide +kernel)
  have closed269 : prefix269.valid := closeCuts emptyCuts (by decide +kernel)
  have closed270 : prefix270.valid := closeCuts (addCut closed269 emptyCuts) (by decide +kernel)
  have closed271 : prefix271.valid := closeCuts emptyCuts (by decide +kernel)
  have closed272 : prefix272.valid := closeCuts emptyCuts (by decide +kernel)
  have closed273 : prefix273.valid := closeCuts emptyCuts (by decide +kernel)
  have closed274 : prefix274.valid := closeCuts (addCut closed272 (addCut closed273 emptyCuts)) (by decide +kernel)
  have closed275 : prefix275.valid := closeCuts (addCut closed270 (addCut closed271 (addCut closed274 emptyCuts))) (by decide +kernel)
  have closed276 : prefix276.valid := closeCuts emptyCuts (by decide +kernel)
  have closed277 : prefix277.valid := closeCuts emptyCuts (by decide +kernel)
  have closed278 : prefix278.valid := closeCuts emptyCuts (by decide +kernel)
  have closed279 : prefix279.valid := closeCuts (addCut closed276 (addCut closed277 (addCut closed278 emptyCuts))) (by decide +kernel)
  have closed280 : prefix280.valid := closeCuts emptyCuts (by decide +kernel)
  have closed281 : prefix281.valid := closeCuts (addCut closed279 (addCut closed280 emptyCuts)) (by decide +kernel)
  have closed282 : prefix282.valid := closeCuts emptyCuts (by decide +kernel)
  have closed283 : prefix283.valid := closeCuts (addCut closed281 (addCut closed282 emptyCuts)) (by decide +kernel)
  have closed284 : prefix284.valid := closeCuts emptyCuts (by decide +kernel)
  have closed285 : prefix285.valid := closeCuts (addCut closed284 emptyCuts) (by decide +kernel)
  have closed286 : prefix286.valid := closeCuts (addCut closed285 emptyCuts) (by decide +kernel)
  have closed287 : prefix287.valid := closeCuts (addCut closed283 (addCut closed286 emptyCuts)) (by decide +kernel)
  have closed288 : prefix288.valid := closeCuts emptyCuts (by decide +kernel)
  have closed289 : prefix289.valid := closeCuts emptyCuts (by decide +kernel)
  have closed290 : prefix290.valid := closeCuts emptyCuts (by decide +kernel)
  have closed291 : prefix291.valid := closeCuts (addCut closed290 emptyCuts) (by decide +kernel)
  have closed292 : prefix292.valid := closeCuts emptyCuts (by decide +kernel)
  have closed293 : prefix293.valid := closeCuts (addCut closed291 (addCut closed292 emptyCuts)) (by decide +kernel)
  have closed294 : prefix294.valid := closeCuts (addCut closed288 (addCut closed289 (addCut closed293 emptyCuts))) (by decide +kernel)
  have closed295 : prefix295.valid := closeCuts (addCut closed294 emptyCuts) (by decide +kernel)
  have closed296 : prefix296.valid := closeCuts (addCut closed295 emptyCuts) (by decide +kernel)
  have closed297 : prefix297.valid := closeCuts emptyCuts (by decide +kernel)
  have closed298 : prefix298.valid := closeCuts emptyCuts (by decide +kernel)
  have closed299 : prefix299.valid := closeCuts (addCut closed298 emptyCuts) (by decide +kernel)
  have closed300 : prefix300.valid := closeCuts emptyCuts (by decide +kernel)
  have closed301 : prefix301.valid := closeCuts emptyCuts (by decide +kernel)
  have closed302 : prefix302.valid := closeCuts (addCut closed301 emptyCuts) (by decide +kernel)
  have closed303 : prefix303.valid := closeCuts (addCut closed300 (addCut closed302 emptyCuts)) (by decide +kernel)
  have closed304 : prefix304.valid := closeCuts (addCut closed303 emptyCuts) (by decide +kernel)
  have closed305 : prefix305.valid := closeCuts (addCut closed287 (addCut closed296 (addCut closed297 (addCut closed299 (addCut closed304 emptyCuts))))) (by decide +kernel)
  have closed306 : prefix306.valid := closeCuts emptyCuts (by decide +kernel)
  have closed307 : prefix307.valid := closeCuts (addCut closed306 emptyCuts) (by decide +kernel)
  have closed308 : prefix308.valid := closeCuts emptyCuts (by decide +kernel)
  have closed309 : prefix309.valid := closeCuts (addCut closed308 emptyCuts) (by decide +kernel)
  have closed310 : prefix310.valid := closeCuts (addCut closed275 (addCut closed305 (addCut closed307 (addCut closed309 emptyCuts)))) (by decide +kernel)
  have closed311 : prefix311.valid := closeCuts emptyCuts (by decide +kernel)
  have closed312 : prefix312.valid := closeCuts (addCut closed311 emptyCuts) (by decide +kernel)
  have closed313 : prefix313.valid := closeCuts emptyCuts (by decide +kernel)
  have closed314 : prefix314.valid := closeCuts emptyCuts (by decide +kernel)
  have closed315 : prefix315.valid := closeCuts emptyCuts (by decide +kernel)
  have closed316 : prefix316.valid := closeCuts (addCut closed315 emptyCuts) (by decide +kernel)
  have closed317 : prefix317.valid := closeCuts emptyCuts (by decide +kernel)
  have closed318 : prefix318.valid := closeCuts (addCut closed316 (addCut closed317 emptyCuts)) (by decide +kernel)
  have closed319 : prefix319.valid := closeCuts emptyCuts (by decide +kernel)
  have closed320 : prefix320.valid := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed268, closed310, closed312, closed313, closed314, closed318, closed319, closed320⟩

theorem closed268 : prefix268.valid := group2.1

theorem closed310 : prefix310.valid := group2.2.1

theorem closed312 : prefix312.valid := group2.2.2.1

theorem closed313 : prefix313.valid := group2.2.2.2.1

theorem closed314 : prefix314.valid := group2.2.2.2.2.1

theorem closed318 : prefix318.valid := group2.2.2.2.2.2.1

theorem closed319 : prefix319.valid := group2.2.2.2.2.2.2.1

theorem closed320 : prefix320.valid := group2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group3 : prefix427.valid := by
  have closed321 : prefix321.valid := closeCuts (addCut closed313 (addCut closed314 (addCut closed318 (addCut closed319 (addCut closed320 emptyCuts))))) (by decide +kernel)
  have closed322 : prefix322.valid := closeCuts emptyCuts (by decide +kernel)
  have closed323 : prefix323.valid := closeCuts (addCut closed321 (addCut closed322 emptyCuts)) (by decide +kernel)
  have closed324 : prefix324.valid := closeCuts emptyCuts (by decide +kernel)
  have closed325 : prefix325.valid := closeCuts (addCut closed324 emptyCuts) (by decide +kernel)
  have closed326 : prefix326.valid := closeCuts (addCut closed323 (addCut closed325 emptyCuts)) (by decide +kernel)
  have closed327 : prefix327.valid := closeCuts (addCut closed326 emptyCuts) (by decide +kernel)
  have closed328 : prefix328.valid := closeCuts (addCut closed83 (addCut closed268 (addCut closed310 (addCut closed312 (addCut closed327 emptyCuts))))) (by decide +kernel)
  have closed329 : prefix329.valid := closeCuts (addCut closed328 emptyCuts) (by decide +kernel)
  have closed330 : prefix330.valid := closeCuts emptyCuts (by decide +kernel)
  have closed331 : prefix331.valid := closeCuts emptyCuts (by decide +kernel)
  have closed332 : prefix332.valid := closeCuts emptyCuts (by decide +kernel)
  have closed333 : prefix333.valid := closeCuts (addCut closed331 (addCut closed332 emptyCuts)) (by decide +kernel)
  have closed334 : prefix334.valid := closeCuts emptyCuts (by decide +kernel)
  have closed335 : prefix335.valid := closeCuts (addCut closed330 (addCut closed333 (addCut closed334 emptyCuts))) (by decide +kernel)
  have closed336 : prefix336.valid := closeCuts emptyCuts (by decide +kernel)
  have closed337 : prefix337.valid := closeCuts emptyCuts (by decide +kernel)
  have closed338 : prefix338.valid := closeCuts (addCut closed337 emptyCuts) (by decide +kernel)
  have closed339 : prefix339.valid := closeCuts emptyCuts (by decide +kernel)
  have closed340 : prefix340.valid := closeCuts (addCut closed339 emptyCuts) (by decide +kernel)
  have closed341 : prefix341.valid := closeCuts (addCut closed340 emptyCuts) (by decide +kernel)
  have closed342 : prefix342.valid := closeCuts (addCut closed335 (addCut closed336 (addCut closed338 (addCut closed341 emptyCuts)))) (by decide +kernel)
  have closed343 : prefix343.valid := closeCuts emptyCuts (by decide +kernel)
  have closed344 : prefix344.valid := closeCuts (addCut closed342 (addCut closed343 emptyCuts)) (by decide +kernel)
  have closed345 : prefix345.valid := closeCuts emptyCuts (by decide +kernel)
  have closed346 : prefix346.valid := closeCuts emptyCuts (by decide +kernel)
  have closed347 : prefix347.valid := closeCuts (addCut closed345 (addCut closed346 emptyCuts)) (by decide +kernel)
  have closed348 : prefix348.valid := closeCuts emptyCuts (by decide +kernel)
  have closed349 : prefix349.valid := closeCuts (addCut closed347 (addCut closed348 emptyCuts)) (by decide +kernel)
  have closed350 : prefix350.valid := closeCuts emptyCuts (by decide +kernel)
  have closed351 : prefix351.valid := closeCuts emptyCuts (by decide +kernel)
  have closed352 : prefix352.valid := closeCuts (addCut closed344 (addCut closed349 (addCut closed350 (addCut closed351 emptyCuts)))) (by decide +kernel)
  have closed353 : prefix353.valid := closeCuts emptyCuts (by decide +kernel)
  have closed354 : prefix354.valid := closeCuts emptyCuts (by decide +kernel)
  have closed355 : prefix355.valid := closeCuts emptyCuts (by decide +kernel)
  have closed356 : prefix356.valid := closeCuts emptyCuts (by decide +kernel)
  have closed357 : prefix357.valid := closeCuts (addCut closed355 (addCut closed356 emptyCuts)) (by decide +kernel)
  have closed358 : prefix358.valid := closeCuts (addCut closed357 emptyCuts) (by decide +kernel)
  have closed359 : prefix359.valid := closeCuts (addCut closed354 (addCut closed358 emptyCuts)) (by decide +kernel)
  have closed360 : prefix360.valid := closeCuts (addCut closed359 emptyCuts) (by decide +kernel)
  have closed361 : prefix361.valid := closeCuts (addCut closed353 (addCut closed360 emptyCuts)) (by decide +kernel)
  have closed362 : prefix362.valid := closeCuts (addCut closed352 (addCut closed361 emptyCuts)) (by decide +kernel)
  have closed363 : prefix363.valid := closeCuts (addCut closed15 (addCut closed16 (addCut closed70 (addCut closed329 (addCut closed362 emptyCuts))))) (by decide +kernel)
  have closed364 : prefix364.valid := closeCuts emptyCuts (by decide +kernel)
  have closed365 : prefix365.valid := closeCuts emptyCuts (by decide +kernel)
  have closed366 : prefix366.valid := closeCuts emptyCuts (by decide +kernel)
  have closed367 : prefix367.valid := closeCuts (addCut closed365 (addCut closed366 emptyCuts)) (by decide +kernel)
  have closed368 : prefix368.valid := closeCuts (addCut closed367 emptyCuts) (by decide +kernel)
  have closed369 : prefix369.valid := closeCuts (addCut closed364 (addCut closed368 emptyCuts)) (by decide +kernel)
  have closed370 : prefix370.valid := closeCuts emptyCuts (by decide +kernel)
  have closed371 : prefix371.valid := closeCuts (addCut closed370 emptyCuts) (by decide +kernel)
  have closed372 : prefix372.valid := closeCuts emptyCuts (by decide +kernel)
  have closed373 : prefix373.valid := closeCuts (addCut closed372 emptyCuts) (by decide +kernel)
  have closed374 : prefix374.valid := closeCuts emptyCuts (by decide +kernel)
  have closed375 : prefix375.valid := closeCuts (addCut closed371 (addCut closed373 (addCut closed374 emptyCuts))) (by decide +kernel)
  have closed376 : prefix376.valid := closeCuts emptyCuts (by decide +kernel)
  have closed377 : prefix377.valid := closeCuts (addCut closed376 emptyCuts) (by decide +kernel)
  have closed378 : prefix378.valid := closeCuts (addCut closed377 emptyCuts) (by decide +kernel)
  have closed379 : prefix379.valid := closeCuts emptyCuts (by decide +kernel)
  have closed380 : prefix380.valid := closeCuts emptyCuts (by decide +kernel)
  have closed381 : prefix381.valid := closeCuts (addCut closed380 emptyCuts) (by decide +kernel)
  have closed382 : prefix382.valid := closeCuts emptyCuts (by decide +kernel)
  have closed383 : prefix383.valid := closeCuts emptyCuts (by decide +kernel)
  have closed384 : prefix384.valid := closeCuts emptyCuts (by decide +kernel)
  have closed385 : prefix385.valid := closeCuts (addCut closed381 (addCut closed382 (addCut closed383 (addCut closed384 emptyCuts)))) (by decide +kernel)
  have closed386 : prefix386.valid := closeCuts (addCut closed378 (addCut closed379 (addCut closed385 emptyCuts))) (by decide +kernel)
  have closed387 : prefix387.valid := closeCuts (addCut closed386 emptyCuts) (by decide +kernel)
  have closed388 : prefix388.valid := closeCuts (addCut closed369 (addCut closed375 (addCut closed387 emptyCuts))) (by decide +kernel)
  have closed389 : prefix389.valid := closeCuts (addCut closed388 emptyCuts) (by decide +kernel)
  have closed390 : prefix390.valid := closeCuts (addCut closed389 emptyCuts) (by decide +kernel)
  have closed391 : prefix391.valid := closeCuts (addCut closed2 (addCut closed363 (addCut closed390 emptyCuts))) (by decide +kernel)
  have closed392 : prefix392.valid := closeCuts emptyCuts (by decide +kernel)
  have closed393 : prefix393.valid := closeCuts emptyCuts (by decide +kernel)
  have closed394 : prefix394.valid := closeCuts (addCut closed393 emptyCuts) (by decide +kernel)
  have closed395 : prefix395.valid := closeCuts emptyCuts (by decide +kernel)
  have closed396 : prefix396.valid := closeCuts emptyCuts (by decide +kernel)
  have closed397 : prefix397.valid := closeCuts (addCut closed395 (addCut closed396 emptyCuts)) (by decide +kernel)
  have closed398 : prefix398.valid := closeCuts (addCut closed394 (addCut closed397 emptyCuts)) (by decide +kernel)
  have closed399 : prefix399.valid := closeCuts emptyCuts (by decide +kernel)
  have closed400 : prefix400.valid := closeCuts emptyCuts (by decide +kernel)
  have closed401 : prefix401.valid := closeCuts emptyCuts (by decide +kernel)
  have closed402 : prefix402.valid := closeCuts (addCut closed400 (addCut closed401 emptyCuts)) (by decide +kernel)
  have closed403 : prefix403.valid := closeCuts emptyCuts (by decide +kernel)
  have closed404 : prefix404.valid := closeCuts (addCut closed399 (addCut closed402 (addCut closed403 emptyCuts))) (by decide +kernel)
  have closed405 : prefix405.valid := closeCuts emptyCuts (by decide +kernel)
  have closed406 : prefix406.valid := closeCuts (addCut closed404 (addCut closed405 emptyCuts)) (by decide +kernel)
  have closed407 : prefix407.valid := closeCuts (addCut closed406 emptyCuts) (by decide +kernel)
  have closed408 : prefix408.valid := closeCuts emptyCuts (by decide +kernel)
  have closed409 : prefix409.valid := closeCuts emptyCuts (by decide +kernel)
  have closed410 : prefix410.valid := closeCuts (addCut closed409 emptyCuts) (by decide +kernel)
  have closed411 : prefix411.valid := closeCuts emptyCuts (by decide +kernel)
  have closed412 : prefix412.valid := closeCuts (addCut closed410 (addCut closed411 emptyCuts)) (by decide +kernel)
  have closed413 : prefix413.valid := closeCuts (addCut closed398 (addCut closed407 (addCut closed408 (addCut closed412 emptyCuts)))) (by decide +kernel)
  have closed414 : prefix414.valid := closeCuts emptyCuts (by decide +kernel)
  have closed415 : prefix415.valid := closeCuts (addCut closed414 emptyCuts) (by decide +kernel)
  have closed416 : prefix416.valid := closeCuts (addCut closed415 emptyCuts) (by decide +kernel)
  have closed417 : prefix417.valid := closeCuts emptyCuts (by decide +kernel)
  have closed418 : prefix418.valid := closeCuts (addCut closed417 emptyCuts) (by decide +kernel)
  have closed419 : prefix419.valid := closeCuts emptyCuts (by decide +kernel)
  have closed420 : prefix420.valid := closeCuts (addCut closed419 emptyCuts) (by decide +kernel)
  have closed421 : prefix421.valid := closeCuts (addCut closed420 emptyCuts) (by decide +kernel)
  have closed422 : prefix422.valid := closeCuts (addCut closed416 (addCut closed418 (addCut closed421 emptyCuts))) (by decide +kernel)
  have closed423 : prefix423.valid := closeCuts (addCut closed413 (addCut closed422 emptyCuts)) (by decide +kernel)
  have closed424 : prefix424.valid := closeCuts (addCut closed391 (addCut closed392 (addCut closed423 emptyCuts))) (by decide +kernel)
  have closed425 : prefix425.valid := closeCuts emptyCuts (by decide +kernel)
  have closed426 : prefix426.valid := closeCuts (addCut closed0 (addCut closed424 (addCut closed425 emptyCuts))) (by decide +kernel)
  have closed427 : prefix427.valid := closeCuts (addCut closed426 emptyCuts) (by decide +kernel)
  exact closed427

theorem closed427 : prefix427.valid := group3

end ThreeFifth

private theorem parent_H3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨63, ?_⟩
  intro n hn hthree hfive hmultiple
  by_contra! hlarge
  obtain ⟨P, C, start⟩ := ThreeFifth.initial hn hthree hfive hlarge hmultiple
  apply ThreeFifth.verify_sound C 60 [61,31] 3 (by decide) (by decide) _ ThreeFifth.closed427 start
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  obtain ⟨A, hA⟩ := parent_H3
  exact ⟨A, fun n h h3 h5 hdiv _ _ _ => hA n h h3 h5 hdiv⟩
