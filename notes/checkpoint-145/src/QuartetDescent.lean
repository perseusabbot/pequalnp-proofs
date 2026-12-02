import QuadMotion
import QuadSymmetry
import SevenRule

namespace Checkpoint145.Descent
open Finset PEqualNP.Outside.L_meta_9338 Checkpoint142.Pairs Checkpoint143.Seven
open Checkpoint142.QuadSymmetry (moveBy moveBy_injective transportBy normalizeCover quadMarks)

abbrev K := Fin 235
abbrev marks := Checkpoint142.QuadSymmetry.quadMarks
def seeds (k : K) := (marks k).toFinset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem seedFacts : ∀ k : K, (seeds k).card = 4 ∧ (marks k).length = 4 := by decide +kernel

/-- A candidate retains the quartet, both types of rectangle, and the total budget. -/
structure Candidate (q b : Nat) (k : K) where
  maxima : Finset H
  others : Finset Box
  included : seeds k ⊆ maxima
  maximumCount : maxima.card ≤ 4+q
  otherCount : others.card ≤ b
  total : maxima.card + others.card ≤ 13
  legalOther : family others
  exceptional : ∀ r ∈ others, ∀ h : H, ¬fits r (oval h)
  covers : covered maxima.toList others

private theorem grow {A B : List H} {T : Finset Box} (sub : ∀ h ∈ A, h ∈ B)
    (cv : covered A T) : covered B T := by
  intro p q zero
  rcases cv p q zero with ⟨h,mem,touch⟩ | e
  · exact Or.inl ⟨h,sub h mem,touch⟩
  · exact Or.inr e

theorem initial {q b : Nat} {a c d e : H} (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (fresh : e ∉ [a,c,d]) (Q : List H) (T : Finset Box)
    (mu : Q.length ≤ q) (ot : T.card ≤ b) (total : 4+Q.length+T.card ≤ 13)
    (ok : family T) (ex : ∀ r ∈ T, ∀ h : H, ¬fits r (oval h)) (cv : covered ([a,c,d,e] ++ Q) T) :
    ∃ k, Nonempty (Candidate q b k) := by
  obtain ⟨k,R,len,U,ct,leg,exc,hit⟩ := normalizeCover a c d e ac ad cd fresh Q T (le_refl T.card) ok ex cv
  let S := (marks k ++ R).toFinset
  have n : S.card ≤ 4 + Q.length := by
    simpa only [List.length_append,(seedFacts k).2,len] using (marks k ++ R).toFinset_card_le
  refine ⟨k,⟨⟨S,U,?_,by omega,by omega,by omega,leg,exc,?_⟩⟩⟩
  · intro h mem
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp mem))
  · exact grow (fun h hh => mem_toList.mpr (List.mem_toFinset.mpr hh)) hit

/-- Replacing the starting quartet transports the entire hypothetical cover. -/
theorem Candidate.redirect {q b : Nat} {k j : K} (c : Candidate q b k) {h : H}
    (mem : h ∈ c.maxima) (w : List (Fin 10))
    (sub : seeds j ⊆ ((h :: marks k).map (moveBy w)).toFinset) : Nonempty (Candidate q b j) := by
  classical
  let S := c.maxima.image (moveBy w)
  have card : S.card = c.maxima.card := card_image_of_injective _ (moveBy_injective w)
  obtain ⟨U,ct,leg,exc,cv⟩ := transportBy w _ c.others (le_refl c.others.card) c.legalOther c.exceptional c.covers
  refine ⟨⟨S,U,?_,card ▸ c.maximumCount,ct.trans c.otherCount,?_,leg,exc,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hx))
    exact mem_image_of_mem _ ((List.mem_cons.mp hy).elim (fun eq => eq ▸ mem)
      (fun hy => c.included (List.mem_toFinset.mpr hy)))
  · rw [card]
    exact (Nat.add_le_add_left ct _).trans c.total
  · apply grow _ cv
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mem_toList.mpr (mem_image_of_mem _ (mem_toList.mp hy))

def extra {q b : Nat} {k : K} (c : Candidate q b k) := c.maxima \ seeds k

theorem extraCounts {q b : Nat} {k : K} (c : Candidate q b k) :
    (extra c).card ≤ q ∧ (extra c).card+c.others.card ≤ 9 := by
  have e := card_sdiff_add_card_eq_card c.included
  have four := (seedFacts k).1
  have lim := c.maximumCount
  have total := c.total
  unfold extra
  omega

theorem supply {q b : Nat} {k : K} (c : Candidate q b k) (m : Measure (marks k)) :
    m.mass ≤ c.others.card*m.cap + ∑ h ∈ extra c, m.load h := by
  have cv : covered (marks k ++ (extra c).toList) c.others := by
    apply grow _ c.covers
    intro h mem
    by_cases a : h ∈ seeds k
    · exact List.mem_append_left _ (List.mem_toFinset.mp a)
    · exact List.mem_append_right _ (mem_toList.mpr (mem_sdiff.mpr ⟨mem_toList.mp mem,a⟩))
  have need := mixedSupply m.support (extra c).toList c.others cv
  have cap := boundedSupply (fun r hr => m.exceptionalCap r (c.legalOther r hr) (c.exceptional r hr))
  rw [←m.board] at need
  simp only [←m.maximumLoad] at need
  have eq := List.sum_toFinset m.load (extra c).nodup_toList
  simp only [toList_toFinset] at eq
  rw [eq]
  exact need.trans (Nat.add_le_add_right cap _)

/-- A least rank exists among all marked versions of a hypothetical cover. -/
theorem leastCandidate {q b : Nat} (rank : K → Nat) (someRoot : ∃ k, Nonempty (Candidate q b k)) :
    ∃ (k : K) (_c : Candidate q b k), ∀ j, rank j < rank k → ¬Nonempty (Candidate q b j) := by
  classical
  let F := univ.filter (fun k => Nonempty (Candidate q b k))
  obtain ⟨i,ci⟩ := someRoot
  obtain ⟨k,hk,low⟩ := exists_min_image F rank ⟨i,by simp [F,ci]⟩
  obtain ⟨c⟩ := (mem_filter.mp hk).2
  refine ⟨k,c,?_⟩
  intro j lt feasible
  exact (Nat.not_le_of_gt lt) (low j (mem_filter.mpr ⟨mem_univ _,feasible⟩))

#print axioms initial
#print axioms Candidate.redirect
#print axioms extraCounts
#print axioms supply
#print axioms leastCandidate
end Checkpoint145.Descent
