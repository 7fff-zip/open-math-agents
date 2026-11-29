import OMAStatements.S_oeis_a361129

-- Problem: oeis-a361129
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a361129.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A361129

open OMA.S_oeis_a361129

def links : List ℕ → ℕ → Bool
  | x :: y :: _, m => decide (1 < Nat.gcd m x ∧ Nat.gcd m y = 1)
  | _, _ => true

def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d ∣ p → d = 1))

theorem primeTest_iff (p : ℕ) : primeTest p = true ↔ p.Prime := by
  simp only [primeTest, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_lt]

def trialFactors (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun p => p ∣ m ∧ primeTest p = true)

theorem trialFactors_eq (m : ℕ) : trialFactors m = m.primeFactors := by
  ext p
  simp only [trialFactors, Finset.mem_filter, Finset.mem_range, primeTest_iff,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨hlt, hd, hp⟩
    have := hp.two_le
    exact ⟨hp, hd, by omega⟩
  · rintro ⟨hp, hd, hm⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd), hd, hp⟩

def accepts (h : List ℕ) (m : ℕ) : Bool :=
  links h m && decide (m ∉ h) && decide (m = 1 ∨ 2 ≤ (trialFactors m).card)

theorem accepts_iff (h : List ℕ) (m : ℕ) : accepts h m = true ↔ cond h m := by
  cases h with
  | nil => simp [accepts, links, trialFactors_eq, OMA.S_oeis_a361129.cond]
  | cons x xs =>
    cases xs <;> simp [accepts, links, trialFactors_eq, OMA.S_oeis_a361129.cond, and_comm, and_assoc]

def leastTest (h : List ℕ) (v : ℕ) : Bool :=
  accepts h v && (List.range v).all (fun m => !(accepts h m))

theorem next_of_test {h : List ℕ} {v : ℕ} (hv : leastTest h v = true) :
    OMA.S_oeis_a361129.next h = v := by
  obtain ⟨yes, smaller⟩ := Bool.and_eq_true_iff.mp hv
  have member : cond h v := (accepts_iff h v).mp yes
  change sInf {m | cond h m} = v
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ member
  · apply le_csInf ⟨v, member⟩
    intro m hm
    by_contra! hlt
    have hn := List.all_eq_true.mp smaller m (List.mem_range.mpr hlt)
    simp [(accepts_iff h m).mpr hm] at hn

def pathTest (h : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => leastTest h v && pathTest (v :: h) vs

theorem hist_of_path (vs h : List ℕ) (n : ℕ) (start : hist n = h)
    (ok : pathTest h vs = true) : hist (n + vs.length) = vs.reverse ++ h := by
  induction vs generalizing h n with
  | nil => simpa using start
  | cons v vs ih =>
    obtain ⟨step, tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have hstep : hist (n + 1) = v :: h := by
      rw [hist, start, next_of_test step]
    have tailHist := ih (v :: h) (n + 1) hstep tailOk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using tailHist

def values : List ℕ := [
  1, 6, 10, 35, 21, 12, 20, 55,
  33, 18, 14, 77, 99, 15, 40, 22,
  143, 39, 24, 28, 91, 65, 30, 34,
  119, 63, 36, 26, 221, 51, 42, 38,
  95, 45, 48, 44, 187, 85, 50, 46,
  69, 57, 76, 52, 117, 75, 70, 56]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem checks : pathTest [] values = true := by decide

theorem hist48 : hist 48 = values.reverse := by
  exact (hist_of_path values [] 0 rfl checks).trans (List.append_nil _)

theorem no_candidate (t : List ℕ) (m : ℕ) : ¬ cond (56 :: 70 :: t) m := by
  rintro ⟨_, _, h56, h70⟩
  have hcop : Nat.Coprime m 70 := h70
  have h := Nat.Coprime.coprime_dvd_right (by decide : 56 ∣ (70 : ℕ)^3) (hcop.pow_right 3)
  exact (not_lt_of_ge (Nat.le_of_eq h.gcd_eq_one)) h56

theorem b49 : b 49 = 0 := by
  have hd : ∀ m, ¬ cond (hist 48) m := by
    rw [hist48]
    exact no_candidate _
  have he : {m | cond (hist 48) m} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hd
  change sInf {m | cond (hist 48) m} = 0
  rw [he, Nat.sInf_empty]

theorem a49 : a 49 = 0 := by
  simp only [a, b49, Nat.zero_div]

end A361129

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361129.main) := by
  intro claim
  have h := claim.1 49 (by decide)
  rw [A361129.a49] at h
  obtain ⟨k, hk⟩ := h
  omega
