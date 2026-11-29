import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
The seven-factor gap in @nocluetoday's reduction #50413 has a distinguished
Fermat divisor. The small-multiplier subproblem is finite and is checked by
modular squaring and successor-factor contradictions. Once these multipliers
are excluded, the remaining prime has multiplier greater than 2048 and its
Fermat level is at most 244. -/

namespace OMA.SevenSeedWindow

/-- The size cap acts on the Fermat level once small multipliers are excluded. -/
theorem level_below {q t k v : ℕ} (form : q=k*2^(t+2)+1) (large : 2048<k)
    (cap : q≤2^v) : t+13<v := by
  by_contra! opposite
  have small : (2:ℕ)^v≤2^(t+13) := Nat.pow_le_pow_right (by decide) opposite
  have power : (2:ℕ)^(t+13)=2048*2^(t+2) := by
    rw [show t+13=11+(t+2) by omega,pow_add]
    rfl
  have grow := Nat.mul_lt_mul_of_pos_right large (by positivity : 0<(2:ℕ)^(t+2))
  omega

end OMA.SevenSeedWindow

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1


/-- The complete small-multiplier check for the distinguished Fermat divisor. -/
def H1 : Prop := ∀ (P : Finset ℕ) (q t : ℕ),
  (∀p∈P,p.Prime ∧ 3<p) → ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) →
  q∈P → q<2^258 → q%3=2 → 20≤t → t≤256 → q∣2^(2^t)+1 →
  ∃k : ℕ, 2048<k ∧ q=k*2^(t+2)+1

/-- The distinguished Fermat divisor lies at a level from 20 through 244,
with multiplier greater than 2048 relative to the period 2^(t+2). -/
def H2 : Prop := ∀ P : Finset ℕ,
  (∀p∈P,p.Prime ∧ 3<p) →
  ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃a : ℕ,(∏p∈P,(p+1))∣2^a*3^7*∏p∈P.erase 547,p) →
  (∃q∈P, q<2^258 ∧ q%3=2 ∧ q%2097152=1 ∧
    ∃t k : ℕ, 20≤t ∧ t≤244 ∧ 2048<k ∧ q=k*2^(t+2)+1 ∧ q∣2^(2^t)+1) →
  2188*(∏p∈P,(p+1))<4374*∏p∈P,p →
  (2^256+1)*2188*(∏p∈P,(p+1))<2^256*4374*∏p∈P,p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro eliminate remaining P pr anchors ledger seed below
  obtain ⟨q,mq,cap,three,modulus,t,lo,hi,div⟩ := seed
  obtain ⟨k,large,form⟩ := eliminate P q t pr anchors ledger mq cap three lo hi div
  have level := OMA.SevenSeedWindow.level_below form large cap.le
  exact remaining P pr anchors ledger ⟨q,mq,cap,three,modulus,t,k,lo,by omega,large,form,div⟩ below

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1
