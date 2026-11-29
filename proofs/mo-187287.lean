import OMAStatements.S_mo_187287
import Mathlib

private def unary : List ℕ → List Bool
  | [] => []
  | e :: es => List.replicate e true ++ false :: unary es

private lemma unary_length (es : List ℕ) : (unary es).length = es.sum + es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [unary,ih]; omega

private lemma read_head (n : ℕ) (s : List Bool) :
    ((List.replicate n true ++ false :: s).takeWhile id).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,List.takeWhile,ih]

private lemma unary_inj_length (a b : List ℕ) (len : a.length = b.length)
    (h : unary a = unary b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons i is ih =>
    cases b with
    | nil => simp at len
    | cons j js =>
      change List.replicate i true ++ false :: unary is = List.replicate j true ++ false :: unary js at h
      have ij := congrArg (fun s : List Bool => (s.takeWhile id).length) h
      simp only [read_head] at ij
      subst j
      have tails : false :: unary is = false :: unary js := List.append_cancel_left h
      exact congrArg (List.cons i) (ih js (by simpa using len) (List.cons.inj tails).2)

private def bits : List Bool → ℕ
  | [] => 1
  | b :: bs => 2*bits bs + if b then 1 else 0

private lemma bits_pos (s : List Bool) : 0 < bits s := by
  induction s with
  | nil => decide
  | cons b s hs => cases b <;> simp [bits] <;> omega

private lemma bits_inj : Function.Injective bits := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => have := bits_pos ys; cases y <;> simp [bits] at h <;> omega
  | cons x xs ih =>
    cases b with
    | nil => have := bits_pos xs; cases x <;> simp [bits] at h <;> omega
    | cons y ys =>
      cases x <;> cases y <;> simp [bits] at h <;> first
        | exact congrArg _ (ih (by omega))
        | omega

private lemma bits_bound (s : List Bool) : bits s < 2^(s.length+1) := by
  induction s with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons, pow_succ (2:ℕ) (bs.length+1)]
    cases b <;> simp [bits] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_187287.main := by
  classical
  intro n Q L t hn hQ hL ht
  let S := (Finset.Ico 1 Q).filter (fun m => m.primeFactors = n.primeFactors)
  let P := n.primeFactors.filter (fun p => 2^t ≤ p)
  let exps (m : ℕ) := P.toList.map (m.factorization ·)
  have props (m : S) : 0 < (m:ℕ) ∧ (m:ℕ) ≤ 2^L ∧ (m:ℕ).primeFactors = n.primeFactors := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp m.prop
    obtain ⟨hp,lt⟩ := Finset.mem_Ico.mp hm
    exact ⟨hp,lt.le.trans hL,he⟩
  have small (m : S) (p : ℕ) : (m:ℕ).factorization p ≤ L := by
    by_cases prime : p.Prime
    · have hd := Nat.le_of_dvd (props m).1 (Nat.ordProj_dvd (m:ℕ) p)
      have le := (Nat.pow_le_pow_left prime.two_le ((m:ℕ).factorization p)).trans (hd.trans (props m).2.1)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
  have expbound (m : S) : (unary (exps m)).length ≤ 2*(L/t) := by
    have sub : P ⊆ (m:ℕ).primeFactors := by
      rw [(props m).2.2]
      exact Finset.filter_subset _ _
    have prod_le : (∏ p ∈ P, p ^ (m:ℕ).factorization p) ≤ (m:ℕ) := by
      apply Nat.le_of_dvd (props m).1
      nth_rw 2 [Nat.prod_primeFactors_pow_factorization (props m).1.ne']
      exact Finset.prod_dvd_prod_of_subset P _ _ sub
    have powers : 2^(t * ∑ p ∈ P, (m:ℕ).factorization p) ≤ 2^L := by
      rw [pow_mul, ← Finset.prod_pow_eq_pow_sum]
      exact (Finset.prod_le_prod' (fun p hp =>
        Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2 _)).trans (prod_le.trans (props m).2.1)
    have sumle : (∑ p ∈ P, (m:ℕ).factorization p) ≤ L/t := by
      apply (Nat.le_div_iff_mul_le ht).2
      rw [Nat.mul_comm]
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers
    have count : P.card ≤ ∑ p ∈ P, (m:ℕ).factorization p := by
      calc
        P.card = ∑ _ ∈ P, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp => by
          have hh : p ∈ (m:ℕ).factorization.support := sub hp
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
    simp only [unary_length,exps,List.length_map,Finset.length_toList,Finset.sum_map_toList]
    omega
  let code (m : S) : (Fin (2^t) → Fin (L+1)) × Fin (2^(2*(L/t)+1)) :=
    (fun i => ⟨m.val.factorization i,Nat.lt_succ_of_le (small m i)⟩,
     ⟨bits (unary (exps m)),(bits_bound _).trans_le (Nat.pow_le_pow_right (by decide) (by have := expbound m; omega))⟩)
  have inj : Function.Injective code := by
    intro u v h
    have small_eq (p : Fin (2^t)) : u.val.factorization p = v.val.factorization p :=
      congrArg Fin.val (congrFun (congrArg Prod.fst h) p)
    have hl : exps u = exps v := unary_inj_length _ _ (by simp [exps])
      (bits_inj (congrArg Fin.val (congrArg Prod.snd h)))
    have fg : u.val.factorization = v.val.factorization := by
      ext p
      by_cases hp : p < 2^t
      · exact small_eq ⟨p,hp⟩
      by_cases hP : p ∈ n.primeFactors
      · exact List.map_inj_left.mp hl p (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hP,by omega⟩))
      · have hu : p ∉ u.val.factorization.support := by change p ∉ u.val.primeFactors; rwa [(props u).2.2]
        have hv : p ∉ v.val.factorization.support := by change p ∉ v.val.primeFactors; rwa [(props v).2.2]
        rw [Finsupp.notMem_support_iff.mp hu,Finsupp.notMem_support_iff.mp hv]
    apply Subtype.ext
    rw [← Nat.prod_factorization_pow_eq_self (props u).1.ne', fg,Nat.prod_factorization_pow_eq_self (props v).1.ne']
  have bound := Fintype.card_le_of_injective code inj
  have lower : 1 ≤ ((Finset.Ico 1 Q).filter (fun d => d ∣ n)).card :=
    Finset.card_pos.mpr ⟨1,by simp [show 1 < Q by omega]⟩
  calc
    S.card ≤ (L+1)^(2^t) * 2^(2*(L/t)+1) := by simpa using bound
    _ ≤ _ := Nat.le_mul_of_pos_left _ lower
