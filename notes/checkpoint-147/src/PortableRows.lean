import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.FinRange

namespace PortableRows

abbrev Box (R C : Type*) := Finset R × Finset C

def Cover {R C : Type*} (m : R → C → Bool) (L : List (Box R C)) : Prop :=
  (∀ b ∈ L, ∀ i ∈ b.1, ∀ j ∈ b.2, m i j = false) ∧
  ∀ i j, m i j = false → ∃ b ∈ L, i ∈ b.1 ∧ j ∈ b.2

/-- A zero in a column needs a row label absent from every one in that column. -/
def Separates {R C : Type*} (m : R → C → Bool) (k : ℕ) (F : R → Finset (Fin k)) : Prop :=
  ∀ i j, m i j = false → ∃ t ∈ F i, ∀ r, m r j = true → t ∉ F r

theorem cover_iff_separates {R C : Type*} [Fintype R] [Fintype C]
    (m : R → C → Bool) (k : ℕ) :
    (∃ L : List (Box R C), L.length ≤ k ∧ Cover m L) ↔
    ∃ F : R → Finset (Fin k), Separates m k F := by
  classical
  constructor
  · rintro ⟨L, size, legal, covers⟩
    let row (i : R) : Finset (Fin k) :=
      (Finset.univ.filter fun p : Fin L.length => i ∈ (L.get p).1).image (Fin.castLE size)
    refine ⟨row, ?_⟩
    intro i j h
    obtain ⟨b, hb, hi, hj⟩ := covers i j h
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hb
    refine ⟨p.castLE size, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩, ?_⟩
    intro r hr ht
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp ht
    have qp : q = p := Fin.ext (congrArg (fun t : Fin k => t.val) eq)
    subst q
    have bad := legal (L.get p) (List.get_mem _ _) r (Finset.mem_filter.mp hq).2 j hj
    simp [hr] at bad
  · rintro ⟨F, sep⟩
    let box (t : Fin k) : Box R C :=
      (Finset.univ.filter fun i => t ∈ F i,
       Finset.univ.filter fun j => ∀ r, m r j = true → t ∉ F r)
    refine ⟨(List.finRange k).map box, by simp, ?_, ?_⟩
    · intro b hb i hi j hj
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
      have hit := (Finset.mem_filter.mp hi).2
      have avoid := (Finset.mem_filter.mp hj).2
      cases hm : m i j with
      | false => rfl
      | true => exact False.elim (avoid i hm hit)
    · intro i j h
      obtain ⟨t, hi, hj⟩ := sep i j h
      refine ⟨box t, List.mem_map.mpr ⟨t, by simp, rfl⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

def matrix (i j : Fin 21) : Bool :=
  (([1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,
     330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480] :
     List ℕ).getD i.val 0).testBit j.val

theorem desk_reduction :
    (¬ ∃ L : List (Box (Fin 21) (Fin 21)), L.length ≤ 13 ∧ Cover matrix L) ↔
    ¬ ∃ F : Fin 21 → Finset (Fin 13), Separates matrix 13 F :=
  not_congr (cover_iff_separates matrix 13)

#print axioms desk_reduction

end PortableRows
