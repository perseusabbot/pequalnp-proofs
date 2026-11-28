import TripleRouting
namespace Checkpoint141.Triples
open Finset PEqualNP.Outside.L_meta_9338

private theorem childData : ∀ v : Fin 2,
    bit (pivot v).1 (pivot v).2 = false ∧
    (∀ j ∈ markedIds (parent v), ¬hit (oval j) (pivot v).1 (pivot v).2) ∧
    (∀ k ∈ children v, leaf k ∧ slots k = 9 ∧ markedIds k = markedIds (parent v)) := by
  unfold hit leaf
  decide +kernel

private def remaining (k : tK) (T : Finset Box) : Prop := ∀ p q, bit p q = false →
  (∀ b ∈ fixed k, ¬hit b p q) → ∃ b ∈ T, hit b p q

private theorem rootRemaining (k : tK) (T : Finset Box) (cv : covered (markedIds k) T) : remaining k T := by
  intro p q z outside
  rcases cv p q z with ⟨j,hj,inJ⟩|yes
  · exact False.elim (outside (oval j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)) inJ)
  · exact yes

private theorem totalSupply (k : tK) (T : Finset Box) (cv : remaining k T) :
    tally (univ,univ) (tWeight k) ≤ ∑ b ∈ T, tally b (tWeight k) := by
  apply weightCovered
  intro p q pos
  have z : bit p q = false := by
    cases e : bit p q with
    | false => rfl
    | true =>
      have dark := supportFacts.1 p q e
      simp [tWeight,tSlot,dark] at pos
  apply cv p q z
  intro b hb touch
  have none := List.all_eq_true.mp (supportFacts.2 k) b hb
  have cap : tally b (tWeight k) = 0 := by simpa only [tReadTally,beq_iff_eq] using none
  have := oneCell (tWeight k) touch
  omega

private theorem memberCap (k : tK) {b : Box} (ok : legal b) (ex : ∀ h : H, ¬fits b (oval h)) :
    tally b (tWeight k) ≤ tLim k := by
  obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 ok
  cases h : ovalType o with
  | none => exact (tallyMono sub _).trans (tOrdinaryBound o s h k)
  | some j => rw [specialTile h s] at sub; exact False.elim (ex _ sub)

private theorem supplyCap (k : tK) {T : Finset Box} (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    (∑ b ∈ T, tally b (tWeight k)) ≤ T.card * tLim k := by
  calc
    _ ≤ ∑ _b ∈ T, tLim k := sum_le_sum (fun b hb => memberCap k (ok b hb) (ex b hb))
    _ = _ := by simp

theorem leafImpossible (k : tK) (isLeaf : leaf k) (T : Finset Box)
    (size : T.card ≤ slots k) (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    ¬remaining k T := by
  intro cv
  have lo := massFacts.1 k isLeaf
  rw [tReadTally] at lo
  have hi := (totalSupply k T cv).trans ((supplyCap k ok ex).trans (Nat.mul_le_mul_right (tLim k) size))
  omega

theorem branchImpossible (v : Fin 2) (T : Finset Box) (budget : T.card ≤ 10)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) : ¬covered (markedIds (parent v)) T := by
  intro cv
  let k := parent v
  obtain ⟨zero,notFixed,valid⟩ := childData v
  obtain ⟨b,hb,touch⟩ : ∃ b ∈ T, hit b (pivot v).1 (pivot v).2 := by
    rcases cv _ _ zero with ⟨j,hj,yes⟩|yes
    · exact False.elim (notFixed j hj yes)
    · exact yes
  have ok' : family (T.erase b) := fun c h => ok c (mem_erase.mp h).2
  have ex' : ∀ c ∈ T.erase b, ∀ h : H, ¬fits c (oval h) := fun c h => ex c (mem_erase.mp h).2
  have size' : (T.erase b).card ≤ 9 := by rw [card_erase_of_mem hb]; omega
  have rest := (supplyCap k ok' ex').trans (Nat.mul_le_mul_right (tLim k) size')
  have total := totalSupply k T (rootRemaining k T cv)
  rw [←sum_erase_add T (fun c => tally c (tWeight k)) hb] at total
  have floor := (massFacts.2 v)
  rw [tReadTally] at floor
  change minimumLoad v + 9*tLim k = tally (univ,univ) (tWeight k) at floor
  have enough : minimumLoad v ≤ tally b (tWeight k) := by omega
  obtain ⟨o,s,sub⟩ := containingTile b.1 b.2 (ok b hb)
  cases h : ovalType o with
  | some j => rw [specialTile h s] at sub; exact ex b hb _ sub
  | none =>
    obtain ⟨a,ha,eq⟩ := eligiblePivot o s v h ⟨sub.1 touch.1,sub.2 touch.2⟩ (enough.trans (tallyMono sub _))
    obtain ⟨isLeaf,nine,same⟩ := valid a ha
    apply leafImpossible a isLeaf (T.erase b) (by simpa only [nine] using size') ok' ex'
    intro p q z outside
    rcases cv p q z with ⟨j,hj,yes⟩|⟨b',hb',yes⟩
    · apply False.elim (outside (oval j) _ yes)
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨j,same.symm ▸ hj,rfl⟩
    · refine ⟨b',mem_erase.mpr ⟨?_,hb'⟩,yes⟩
      intro eb
      subst b'
      apply outside (extra a) (List.mem_cons_self) _
      rw [←eq]
      exact ⟨sub.1 yes.1,sub.2 yes.2⟩

/-- The twenty published orbit representatives each exclude all ten exceptional companions. -/
theorem tripleRepresentatives (i : Fin 20) (T : Finset Box) (budget : T.card ≤ 10)
    (ok : family T) (ex : ∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) :
    ¬covered (markedIds (Fin.castLE (by decide) i)) T := by
  let k : tK := Fin.castLE (by decide) i
  change ¬covered (markedIds k) T
  by_cases a : k = parent 0
  · rw [a]; exact branchImpossible 0 T budget ok ex
  by_cases b : k = parent 1
  · rw [b]; exact branchImpossible 1 T budget ok ex
  have sz : slots k = 10 := by simp [slots,k,i.isLt]
  intro cv
  exact leafImpossible k ⟨a,b⟩ T (by simpa only [sz] using budget) ok ex (rootRemaining k T cv)

#print axioms leafImpossible
#print axioms branchImpossible
#print axioms tripleRepresentatives
end Checkpoint141.Triples
