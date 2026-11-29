import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-!
For a fixed ratio Q/P, insert the dyadic denominator as one more
entry in the shifted product. The bounded-length argument from
Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1 then bounds that entry.
For larger supports, a bounded prime divisor can occur in at most
one Fermat number by pairwise coprimality.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3

/- For any odd input between consecutive powers of two, expand each
odd prime p by factoring 1+p until only twos remain. The first test
bounds the final power of two relative to the input. The marked tests
bound the multiplicity of each visited label by one plus its multiplicity
in the expansion of c. Keep one copy of each label in S. The excess
labels and their shifts then contribute bounded factors P and Q. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∃ B : ℕ, ∀ a n : ℕ, Odd n → 2^a ≤ n → n ≤ 2*2^a →
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ m, m ≤ f m) →
      (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) →
      f n ≤ 2 * f c * n) →
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ m, 0 < m → 0 < g m) →
      (∀ p, Nat.Prime p → 3 ≤ p →
        g p ≤ (if p = r then 2 else 1) * g (1+p)) →
      g n ≤ 2 * g c) →
    ∃ P ∈ Finset.Icc 1 B, ∃ Q ∈ Finset.Icc 1 B, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) ∧
      P * n * (∏ p ∈ S, (1+p)) = Q * 2^a * ∏ p ∈ S, p

/- On a fixed rational level of the unitary divisor sum divided by
the integer, a sufficiently large odd support forces the Fermat
factor to meet a bounded prime. -/
def H2 : Prop :=
  ∀ P Q : ℕ, 0 < P → 0 < Q → ∃ K D : ℕ, ∀ k : ℕ, ∀ S : Finset ℕ,
    K < S.card → (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
    P * (2^(2^k : ℕ)+1) * (∏ p ∈ S, (1+p)) = Q * 2^(2^k : ℕ) * ∏ p ∈ S, p →
    ∃ r ≤ D, Nat.Prime r ∧ r ∣ Nat.fermatNumber k

/-- The relative excess of the shifted product is controlled by its smallest entry. -/
lemma product_estimate (m : ℕ) (X : List ℕ)
    (hm : ∀ x ∈ X, m ≤ x) (positive : ∀ x ∈ X, 0 < x) :
    m * (X.map (fun x => 1 + x)).prod ≤ (m + 3 ^ X.length) * X.prod := by
  induction X with
  | nil => simp
  | cons y Y ih =>
    have hy : m ≤ y := hm y (by simp)
    have yp : 0 < y := positive y (by simp)
    have rest := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    let V := 3 ^ Y.length
    have vp : 0 < V := by dsimp [V]; positivity
    have error : m + V ≤ 2 * V * y := calc
      m + V ≤ y + V := Nat.add_le_add_right hy V
      _ ≤ V*y + V*y := Nat.add_le_add (Nat.le_mul_of_pos_left y vp) (Nat.le_mul_of_pos_right V yp)
      _ = 2 * V * y := by ring
    have factor : (1+y) * (m+V) ≤ (m+3*V)*y := by nlinarith only [error]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change m * ((1+y) * (Y.map (fun x => 1+x)).prod) ≤ (m+V*3)*(y*Y.prod)
    calc
      _ = (1+y) * (m * (Y.map (fun x => 1+x)).prod) := by ring
      _ ≤ (1+y) * ((m+V)*Y.prod) := Nat.mul_le_mul_left _ rest
      _ = ((1+y)*(m+V))*Y.prod := by ring
      _ ≤ ((m+3*V)*y)*Y.prod := Nat.mul_le_mul_right _ factor
      _ = _ := by ring

lemma product_le_shift (X : List ℕ) :
    X.prod ≤ (X.map (fun x => 1+x)).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

lemma minimum_bound {P Q m : ℕ} {X : List ℕ}
    (hP : 0 < P) (mem : m ∈ X) (least : ∀ x ∈ X, m ≤ x)
    (positive : ∀ x ∈ X, 0 < x)
    (balance : P * (X.map (fun x => 1+x)).prod = Q * X.prod) :
    m ≤ P * 3 ^ X.length := by
  have denom : 0 < X.prod := List.prod_pos positive
  have strict : X.prod < (X.map (fun x => 1+x)).prod := by
    cases X with
    | nil => simp at mem
    | cons y Y =>
      have rest : 0 < Y.prod := List.prod_pos (fun x hx => positive x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.prod_cons]
      exact (Nat.mul_lt_mul_of_pos_right (show y < 1+y by omega) rest).trans_le
        (Nat.mul_le_mul_left _ (product_le_shift Y))
  have ratio : P < Q := by
    by_contra! h
    have lo := Nat.mul_lt_mul_of_pos_left strict hP
    have hi := Nat.mul_le_mul_right X.prod h
    omega
  have estimate := product_estimate m X least positive
  have cancel : m * Q ≤ P * (m + 3 ^ X.length) := by
    apply Nat.le_of_mul_le_mul_right _ denom
    calc
      (m*Q)*X.prod = m*(Q*X.prod) := by ring
      _ = P*(m*(X.map (fun x => 1+x)).prod) := by rw [← balance]; ring
      _ ≤ P*((m + 3 ^ X.length)*X.prod) := Nat.mul_le_mul_left P estimate
      _ = (P * (m + 3 ^ X.length))*X.prod := by ring
  have comparison := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt ratio)).trans cancel
  nlinarith only [comparison]

/-- The bound can be chosen uniformly for all numerators P ≤ A and all Q. -/
lemma bounded_length (K A : ℕ) : ∃ M : ℕ,
    ∀ P Q : ℕ, 0 < P → P ≤ A → ∀ X : List ℕ, X.length ≤ K →
    (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
    ∀ x ∈ X, x ≤ M := by
  induction K generalizing A with
  | zero =>
    refine ⟨0, ?_⟩
    intro P Q hP hA X len pos bal x hx
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hx
  | succ K ih =>
    let L := A * 3 ^ (K+1)
    obtain ⟨M, peel⟩ := ih (A*(1+L))
    refine ⟨max L M, ?_⟩
    intro P Q hP hA X len pos bal x hx
    obtain ⟨m, hm, least⟩ := X.toFinset.exists_min_image id ⟨x, List.mem_toFinset.mpr hx⟩
    have member := List.mem_toFinset.mp hm
    have small : m ≤ L := (minimum_bound hP member
      (fun t ht => least t (List.mem_toFinset.mpr ht)) pos bal).trans
      (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide : 0 < 3) len))
    let Y := X.erase m
    have perm : X.Perm (m :: Y) := List.perm_cons_erase member
    have remLen : Y.length ≤ K := by
      have h := perm.length_eq
      simp only [List.length_cons] at h
      omega
    have remPos : ∀ y ∈ Y, 0 < y :=
      fun y hy => pos y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    have remBal : (P*(1+m)) * (Y.map (fun t => 1+t)).prod = (Q*m)*Y.prod := by
      have hp := (perm.map (fun t => 1+t)).prod_eq
      have hq := perm.prod_eq
      rw [hp,hq] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      simpa only [Nat.mul_assoc] using bal
    rcases List.mem_cons.mp (perm.mem_iff.mp hx) with eq | tail
    · exact eq ▸ small.trans (Nat.le_max_left L M)
    · exact (peel _ _ (Nat.mul_pos hP (by omega)) (Nat.mul_le_mul hA (by omega))
        Y remLen remPos remBal x tail).trans (Nat.le_max_right L M)

lemma bounded_factors (D : ℕ) :
    {k : ℕ | ∃ r ≤ D, Nat.Prime r ∧ r ∣ Nat.fermatNumber k}.Finite := by
  have one (r : ℕ) (hr : Nat.Prime r) :
      {k : ℕ | r ∣ Nat.fermatNumber k}.Subsingleton := by
    intro k hk l hl
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hk,hl⟩)
      (Nat.coprime_fermatNumber_fermatNumber h)
  let primes := (Finset.range (D+1)).filter Nat.Prime
  apply (primes.finite_toSet.biUnion (fun r hr =>
    (one r (Finset.mem_filter.mp hr).2).finite)).subset
  rintro k ⟨r,hr,hp,hd⟩
  exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,hd⟩⟩

lemma finite_level (h : H2) (P Q : ℕ) (hp : 0 < P) (hq : 0 < Q) :
    {k : ℕ | ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) ∧
      P * (2^(2^k : ℕ)+1) * (∏ p ∈ S, (1+p)) = Q * 2^(2^k : ℕ) * ∏ p ∈ S, p}.Finite := by
  obtain ⟨K,D,large⟩ := h P Q hp hq
  obtain ⟨M,bound⟩ := bounded_length (K+1) P
  apply ((Set.finite_Iic M).union (bounded_factors D)).subset
  rintro k ⟨S,primes,bal⟩
  by_cases small : S.card ≤ K
  · left
    let X := (2^(2^k : ℕ) : ℕ) :: S.toList
    have len : X.length ≤ K+1 := by simpa [X] using small
    have pos : ∀ x ∈ X, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with eq | tail
      · exact eq ▸ Nat.two_pow_pos _
      · exact (primes _ (Finset.mem_toList.mp tail)).1.pos
    have eqn : P * (X.map (fun x => 1+x)).prod = Q * X.prod := by
      simpa [X, Finset.prod_map_toList, Finset.prod_toList, Nat.mul_assoc, Nat.add_comm] using bal
    have cap := bound P Q hp le_rfl X len pos eqn _ (List.mem_cons_self ..)
    exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans
      ((Nat.le_of_lt (Nat.lt_two_pow_self)).trans cap)
  · exact Or.inr (large k S (by omega) primes bal)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H1 := by
  intro extract levels c hc _
  obtain ⟨B,encode⟩ := extract c hc
  let I := Finset.Icc 1 B
  apply (I.finite_toSet.biUnion (fun P hP => I.finite_toSet.biUnion (fun Q hQ =>
    finite_level levels P Q (Finset.mem_Icc.mp hP).1 (Finset.mem_Icc.mp hQ).1))).subset
  intro k hk
  obtain ⟨hf,hg⟩ := hk
  have pos := Nat.two_pow_pos (2^k)
  obtain ⟨P,hP,Q,hQ,S,hs,bal⟩ := encode (2^k) (2^(2^k : ℕ)+1)
    (Nat.odd_fermatNumber k) (by omega) (by omega) hf hg
  exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,Set.mem_iUnion.mpr
    ⟨Q,Set.mem_iUnion.mpr ⟨hQ,⟨S,hs,bal⟩⟩⟩⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3
