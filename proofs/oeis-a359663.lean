import OMAStatements.S_oeis_a359663
/- Conjecture: Scott R. Shannon, OEIS A359663. Formal statement: Sudharsan Rajendiran.
Proof: Hermes for my-other-github-account; repunit route from the campaign scout. -/
open OMA.S_oeis_a359663
namespace A359663Proof
private def pref (n : ℕ) := (List.range' 1 n).flatMap (fun m => (Nat.digits 10 m).reverse)
private theorem ps (n : ℕ) : pref (n+1) = pref n ++ (Nat.digits 10 (n+1)).reverse := by
  simp [pref, List.range'_concat, Nat.add_comm]
private theorem plen (n : ℕ) : n ≤ (pref n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ps, List.length_append, List.length_reverse]
    have h := Nat.digits_ne_nil_iff_ne_zero (b:=10) (n:=n+1) |>.2 (by omega)
    have := List.length_pos_iff.mpr h
    omega
private theorem extendP (n d : ℕ) : ∃ l, pref (n+d) = pref n ++ l := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨l,hl⟩ := ih
    rw [← Nat.add_assoc, ps, hl, List.append_assoc]
    exact ⟨_,rfl⟩
private def rep : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+10*rep n
private theorem repbig (n : ℕ) : n ≤ rep n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep]; omega
private theorem repd (n : ℕ) : Nat.digits 10 (rep n) = List.replicate n 1 := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,Nat.digits_add _ (by decide) _ _ (by decide) (Or.inl (by decide)),ih,List.replicate_succ]
private theorem unitblock (N L : ℕ) : ∃ b ≥ N, ∀ i < L, champ (b+i) = 1 := by
  let t := L+N+1
  let r := rep t - 1
  have hr : r+1 = rep t := by have := repbig t; dsimp [r,t] at *; omega
  let b := (pref r).length
  have hb : r ≤ b := plen r
  refine ⟨b, by have := repbig t; dsimp [t] at *; omega, ?_⟩
  intro i hi
  have hle : r+1 ≤ b+i+1 := by omega
  obtain ⟨l,hl⟩ := extendP (r+1) (b+i+1-(r+1))
  rw [Nat.add_sub_of_le hle] at hl
  change ((pref (b+i+1)).getD (b+i) 0) = 1
  rw [hl,ps,hr,repd,List.reverse_replicate,List.getD_eq_getElem?_getD,List.getElem?_append_left, List.getElem?_append_right]
  · simp [show b+i-(pref r).length = i by dsimp [b]; omega,show i<t by dsimp [t]; omega]
  · change b ≤ b+i; omega
  · simp only [List.length_append,List.length_replicate]; change b+i < b+t; dsimp [t]; omega
private theorem recurrent (N m : ℕ) (hm : 0 < m) : ∃ n ≥ N, m ∣ csum n := by
  obtain ⟨b,hb,H⟩ := unitblock N m
  have step (i : ℕ) (hi : i ≤ m) : csum (b+i) = csum b+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      change csum ((b+i)+1) = _
      rw [csum,Finset.sum_range_succ,H i (by omega)]
      change csum (b+i)+1 = _
      rw [ih (by omega)]; omega
  let i := m - csum b % m
  refine ⟨b+i,by omega,?_⟩
  rw [step i (by dsimp [i]; omega)]
  have Hm := Nat.mod_add_div (csum b) m
  have Hlt := Nat.mod_lt (csum b) hm
  exact ⟨(csum b)/m+1, by dsimp [i]; rw [Nat.mul_add_one]; omega⟩
private theorem tlen (k : ℕ) : (terms k).length = k+1 := by induction k <;> simp_all [terms]
private theorem cslarge (k : ℕ) : 1 < csum (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 1 < csum ((k+2)+1)
    rw [csum, Finset.sum_range_succ]; change 1 < csum (k+2) + _; omega
private theorem nspec (k : ℕ) : 1 ≤ next (terms k) ∧ next (terms k) ∉ terms k ∧ 1 < Nat.gcd (next (terms k)) (csum (k+2)) := by
  have hh := cslarge k
  rw [next,tlen]; apply Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (csum (k+2))})
  let M := (terms k).sum+1
  let c := csum (k+2)
  have hc : 1 < c := hh
  have hge : M ≤ c*M := by nlinarith
  refine ⟨c*M,by dsimp [M] at *; omega,?_,?_⟩
  · intro H
    have := List.single_le_sum (fun x _ => Nat.zero_le x) _ H
    dsimp [M] at *; omega
  · change 1 < (c*M).gcd c
    simpa using hc
private theorem memOld {i k x : ℕ} (hik : i ≤ k) (hx : x ∈ terms i) : x ∈ terms k := by
  induction k,hik using Nat.le_induction with
  | base => exact hx
  | succ k h ih => exact List.mem_cons_of_mem _ ih
private theorem cover (m : ℕ) : ∃ k, ∀ x, 1 ≤ x → x ≤ m → x ∈ terms k := by
  induction m with
  | zero => exact ⟨0,by omega⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨n,hn,hd⟩ := recurrent (k+2) (m+1) (by omega)
    have E : n-2+2=n := by omega
    refine ⟨(n-2)+1,?_⟩
    intro x hx Hx
    by_cases h : x ≤ m
    · exact memOld (by omega) (hk x hx h)
    have ex : x=m+1 := by omega
    by_cases ho : x ∈ terms (n-2)
    · exact memOld (by omega) ho
    by_cases hm : m=0
    · have : x=1 := by omega
      exact memOld (i:=0) (by omega) (by simp [terms,this])
    have hle : next (terms (n-2)) ≤ x := by
      unfold next; apply Nat.sInf_le
      refine ⟨hx,ho,?_⟩
      rw [tlen,E,ex,Nat.gcd_eq_left_iff_dvd.mpr hd]; omega
    have hsp := nspec (n-2)
    have heq : next (terms (n-2)) = x := by
      by_contra hne
      exact hsp.2.1 (memOld (by omega) (hk _ hsp.1 (by omega)))
    simp [terms,heq]
private theorem ahead (k : ℕ) : a (k+2) = next (terms k) := by simp [a,terms]
private theorem amem (k : ℕ) : a (k+1) ∈ terms k := by
  cases k with
  | zero => decide
  | succ k => rw [ahead]; simp [terms]
private theorem earlier {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  have H : a i ∈ terms k := memOld (i:=i-1) (by omega) (by simpa [Nat.sub_add_cancel hi] using amem (i-1))
  rw [ahead]; intro e; exact (nspec k).2.1 (e ▸ H)
private theorem repr {x k : ℕ} (h : x ∈ terms k) : ∃ i ≥ 1, a i = x := by
  induction k with
  | zero => exact ⟨1,by decide,by simpa [terms,a] using (List.mem_singleton.mp h).symm⟩
  | succ k ih =>
    rcases List.mem_cons.mp h with e|e
    · exact ⟨k+2,by omega,(ahead k).trans e.symm⟩
    · exact ih e
private theorem solve : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · intro n (hn : 1 ≤ n); change 1 ≤ a n
    rcases eq_or_lt_of_le hn with h|h
    · subst n; decide
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
      rw [ahead]; exact (nspec k).1
  · intro i (hi : 1 ≤ i) j (hj : 1 ≤ j) e
    rcases lt_trichotomy i j with h|h|h
    · exact (earlier hi h e).elim
    · exact h
    · exact (earlier hj h e.symm).elim
  · intro x (hx : 1 ≤ x)
    obtain ⟨k,h⟩ := cover x
    exact repr (h x hx le_rfl)
end A359663Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a359663.main := A359663Proof.solve
