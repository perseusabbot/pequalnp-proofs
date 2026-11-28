import AllTriples
import OvalCount

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

/-- The desk's list formulation, including lists that contain repeated boxes. -/
def DeskCover (L : List Box) := (∀ b ∈ L, legal b) ∧
  (∀ p q, bit p q = false → ∃ b ∈ L, hit b p q)

private theorem backLegal (w : List G) (h : H) (ok : legal (oval (walk w h))) : legal (oval h) := by
  induction w generalizing h with
  | nil => exact ok
  | cons g w ih =>
    have step := ih (act g h) ok
    rw [←genOval] at step
    intro p hp q hq
    rw [←(genFacts g).1 p q]
    exact step _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)

/-- A checked legal root and transitivity make every listed oval legal. -/
theorem ovalLegal (h : H) : legal (oval h) := by
  apply backLegal (firstMoves[h.val]!)
  rw [startFacts.1]
  unfold legal
  decide +kernel

private theorem replaceLists {A B : List H} {T : Finset Box}
    (eq : A.toFinset = B.toFinset) (cv : covered A T) : covered B T :=
  moreSeeds cv (fun _ hm => List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hm))

/-- Promote any box that fits an oval, identifying repeated oval labels along the way. -/
theorem extractOvals (A : Finset H) (T : Finset Box) (ok : family T) (cv : covered A.toList T) :
    ∃ S : Finset H, ∃ U : Finset Box, S.card + U.card ≤ A.card + T.card ∧ family U ∧
      (∀ b ∈ U, ∀ h : H, ¬fits b (oval h)) ∧ covered S.toList U := by
  classical
  by_cases ey : ∃ b ∈ T, ∃ h : H, fits b (oval h)
  · obtain ⟨b,hb,h,sub⟩ := ey
    have pos : 0 < T.card := card_pos.mpr ⟨b,hb⟩
    have er := card_erase_of_mem hb
    have cv' : covered (insert h A).toList (T.erase b) :=
      replaceLists (by simp) (removeTile cv sub)
    obtain ⟨S,U,count,fu,ex,cu⟩ := extractOvals (insert h A) (T.erase b)
      (fun t ht => ok t (mem_of_mem_erase ht)) cv'
    exact ⟨S,U,by have := card_insert_le h A; omega,fu,ex,cu⟩
  · exact ⟨A,T,le_rfl,ok,fun b hm h sub => ey ⟨b,hm,h,sub⟩,cv⟩
termination_by T.card

/-- Turn designated ovals and their legal companions back into an ordinary cover list. -/
theorem toDeskCover {A : List H} {T : Finset Box} (ok : family T) (cv : covered A T) :
    DeskCover (A.map oval ++ T.toList) := by
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ovalLegal i
    · exact ok b (mem_toList.mp h)
  · intro p q z
    rcases cv p q z with ⟨h,hm,v⟩ | ⟨b,hm,v⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), v⟩
    · exact ⟨_, List.mem_append_right _ (mem_toList.mpr hm), v⟩

private theorem sumBound (L : List Box) (k : Nat) (h : ∀ b ∈ L, area b ≤ k) :
    (L.map area).sum ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Two distinct designated ovals are necessary once every remaining box is exceptional. -/
theorem atLeastTwo (S : Finset H) (T : Finset Box) (ct : S.card + T.card ≤ 13)
    (ok : family T) (ex : ∀ t ∈ T, ∀ h : H, ¬fits t (oval h)) (cv : covered S.toList T) :
    2 ≤ S.card := by
  have desk := toDeskCover ok cv
  have len : (S.toList.map oval ++ T.toList).length ≤ 13 := by simpa using ct
  have total := Checkpoint141.thirteenArea _ len desk.1 desk.2
  change 375 ≤ ((S.toList.map oval ++ T.toList).map area).sum at total
  rw [List.map_append,List.sum_append] at total
  have capped := sumBound (S.toList.map oval) 36 (by
    rintro _ hb
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hb
    apply Checkpoint141.oneArea
    intro p hp q hq
    unfold Checkpoint141.zeroEntry
    rw [show (Checkpoint141.incidence.getD p.val 0).testBit q.val = false from ovalLegal h p hp q hq]
    rfl)
  have others := sumBound T.toList 28 (fun b hb =>
    Checkpoint141.Geometry.exceptionalArea (ok b (mem_toList.mp hb)) (ex b (mem_toList.mp hb)))
  simp only [List.length_map,length_toList] at capped others
  omega

/-- A distinct oval family plus exceptional companions has exactly thirteen members. -/
def Normalized (minimum : Nat) := ∃ S : Finset H, ∃ T : Finset Box,
  minimum ≤ S.card ∧ S.card + T.card = 13 ∧ family T ∧
  (∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) ∧ covered S.toList T

theorem normalizedToDesk {k : Nat} (h : Normalized k) : ∃ L : List Box, L.length ≤ 13 ∧ DeskCover L := by
  obtain ⟨S,T,_,ct,ok,_,cv⟩ := h
  exact ⟨_,by simpa using ct.le,toDeskCover ok cv⟩

theorem deskNormalized : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized 2 := by
  refine ⟨?_,normalizedToDesk⟩
  rintro ⟨L,len,ok,cv⟩
  have hitAll : covered (∅ : Finset H).toList L.toFinset := fun p q z =>
    (cv p q z).elim (fun b ⟨hb,h⟩ => Or.inr ⟨b,List.mem_toFinset.mpr hb,h⟩)
  obtain ⟨S,T,card,leg,ex,hits⟩ := extractOvals ∅ L.toFinset
    (fun b hb => ok b (List.mem_toFinset.mp hb)) hitAll
  simp only [card_empty,Nat.zero_add] at card
  have bound := card.trans (L.toFinset_card_le.trans len)
  have full : S.card + T.card = 13 := by
    by_contra ne
    have small : (S.toList.map oval ++ T.toList).length ≤ 12 := by
      simp only [List.length_append,List.length_map,length_toList]
      omega
    have ds := toDeskCover leg hits
    exact noCover _ small ds.1 ds.2
  exact ⟨S,T,atLeastTwo S T bound leg ex hits,full,leg,ex,hits⟩

/-- Eliminate one exact count of distinct ovals without altering any witness in the remaining counts. -/
theorem raiseMinimum {k : Nat} (no : ∀ A : List H, A.Nodup → A.length = k →
    ∀ T : Finset Box, T.card ≤ 13-k → family T → (∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) → ¬covered A T) :
    Normalized k ↔ Normalized (k+1) := by
  constructor
  · rintro ⟨S,T,low,total,ok,ex,cv⟩
    refine ⟨S,T,?_,total,ok,ex,cv⟩
    by_contra ns
    exact no S.toList S.nodup_toList (by rw [length_toList]; omega) T (by omega) ok ex cv
  · rintro ⟨S,T,low,total,ok,ex,cv⟩
    exact ⟨S,T,by omega,total,ok,ex,cv⟩

/-- Keep the first `k` distinct ovals and return all later ovals to the companion family. -/
theorem keepSeeds (k : Nat) (S : Finset H) (T : Finset Box) (ct : S.card + T.card ≤ 13)
    (ok : family T) (cv : covered S.toList T) (enough : k ≤ S.card) :
    ∃ A : List H, A.Nodup ∧ A.length = k ∧ ∃ U : Finset Box, U.card ≤ 13-k ∧ family U ∧ covered A U := by
  classical
  let A := S.toList.take k
  let B := S.toList.drop k
  have allMarks : A ++ B = S.toList := List.take_append_drop _ _
  let W := (B.map oval).toFinset
  have bound : W.card ≤ S.card - k := by
    simpa [W,B] using (B.map oval).toFinset_card_le
  have cnt := card_union_le T W
  refine ⟨A,S.nodup_toList.take,by simp [A,enough],T ∪ W,by omega,?_,?_⟩
  · intro b hm
    rcases mem_union.mp hm with h | h
    · exact ok b h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ovalLegal i
  · intro p q z
    rcases cv p q z with ⟨i,hm,hi⟩ | ⟨b,hb,v⟩
    · rw [←allMarks] at hm
      rcases List.mem_append.mp hm with ha | hb
      · exact Or.inl ⟨_,ha,hi⟩
      · exact Or.inr ⟨_,mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hb)),hi⟩
    · exact Or.inr ⟨_,mem_union_left _ hb,v⟩

/-- Designate `k` distinct ovals and let all companions be arbitrary legal boxes. -/
theorem deskSeeds {k : Nat} (hk : k ≤ 13)
    (normalize : (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔ Normalized k) :
    (∃ L : List Box, L.length ≤ 13 ∧ DeskCover L) ↔
      ∃ A : List H, A.Nodup ∧ A.length = k ∧
        ∃ T : Finset Box, T.card ≤ 13-k ∧ family T ∧ covered A T := by
  constructor
  · intro ds
    obtain ⟨S,T,lo,total,ok,_,cv⟩ := normalize.mp ds
    exact keepSeeds k S T total.le ok cv lo
  · rintro ⟨A,_,len,T,ct,ok,cv⟩
    refine ⟨_,?_,toDeskCover ok cv⟩
    simp only [List.length_append,List.length_map,length_toList,len]
    omega

/-- The first four labels of a duplicate-free list give a distinct quartet. -/
theorem firstFourDistinct {a b c d : H} {L : List H} (dist : (a::b::c::d::L).Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ∉ [a,b,c] := by
  have cut : ([a,b,c,d] ++ L).Nodup := dist
  have small := (List.nodup_append.mp cut).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at small ⊢
  exact ⟨small.1.1,small.1.2.1,small.2.1.1,Ne.symm small.1.2.2,Ne.symm small.2.1.2,Ne.symm small.2.2.1⟩

#print axioms deskNormalized
#print axioms extractOvals
#print axioms atLeastTwo
#print axioms keepSeeds
end Checkpoint142.Reduction
