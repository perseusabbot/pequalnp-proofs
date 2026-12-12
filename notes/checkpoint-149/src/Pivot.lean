import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.FinRange

namespace Checkpoint149

variable {n : ℕ}

/-- A pivot with no child ends the current search if the pivot is unsupported.
A branch provides a refutation for each distinct eligible mask. -/
inductive Proof (n : ℕ) where
  | stop (i : Fin n)
  | step (i : Fin n) (next : ℕ → Proof n)

def check (links : Fin n → ℕ) : Proof n → List ℕ → Bool
  | .stop i, ms => ms.all fun m => !m.testBit i.val
  | .step i next, ms => ms.eraseDups.all fun m =>
      !m.testBit i.val || check links (next m) ((m &&& links i) :: ms.erase m)

section
variable {α : Type*} (hit : α → Fin n → Prop)

/-- A family covering every required cell, with each member restricted by
a mask. The mask need only contain the trace of that member. -/
def feasible (ms : List ℕ) : Prop :=
  ∃ bs : List α, List.Forall₂ (fun b (m : ℕ) => ∀ i, hit b i → m.testBit i.val = true) bs ms ∧
                 (∀ i, ∃ b ∈ bs, hit b i)

theorem advance (links : Fin n → ℕ) (pair : ∀ b i j, hit b i → hit b j →
    (links i).testBit j.val = true) (i : Fin n) (ms : List ℕ) (h : feasible hit ms) :
    ∃ m ∈ ms, m.testBit i.val = true ∧ feasible hit ((m &&& links i) :: ms.erase m) := by
  classical
  rcases h with ⟨bs, rel, cover⟩
  obtain ⟨b, hb, hbi⟩ := cover i
  have pb := List.perm_cons_erase hb
  obtain ⟨ms', r, pm⟩ := List.perm_comp_forall₂ pb.symm rel
  obtain ⟨m, rest, good, tail, rfl⟩ := List.forall₂_cons_left_iff.mp r
  have hm : m ∈ ms := pm.mem_iff.mp (by simp)
  have pr : (ms.erase m).Perm rest := List.Perm.cons_inv ((List.perm_cons_erase hm).symm.trans pm.symm)
  obtain ⟨bs', r', pb'⟩ := List.perm_comp_forall₂ pr tail.flip
  refine ⟨m, hm, good i hbi, b :: bs', List.Forall₂.cons ?_ r'.flip, ?_⟩
  · intro j hj
    rw [Nat.testBit_and, good j hj, pair b i j hbi hj]
    rfl
  · intro j
    obtain ⟨b', hb', hj⟩ := cover j
    exact ⟨b', (pb.trans (pb'.symm.cons b)).mem_iff.mp hb', hj⟩

theorem sound (links : Fin n → ℕ) (pair : ∀ b i j, hit b i → hit b j →
    (links i).testBit j.val = true) (tree : Proof n) (ms : List ℕ)
    (cert : check links tree ms = true) : ¬feasible hit ms := by
  induction tree generalizing ms with
  | stop i =>
    intro h
    obtain ⟨m, hm, val, _⟩ := advance hit links pair i ms h
    have bad := List.all_eq_true.mp cert m hm
    simp [val] at bad
  | step i next ih =>
    intro h
    obtain ⟨m, hm, val, sub⟩ := advance hit links pair i ms h
    have child := List.all_eq_true.mp cert m (List.mem_eraseDups.mpr hm)
    exact ih m _ (by simpa [val] using child) sub

theorem lower (links : Fin n → ℕ) (pair : ∀ b i j, hit b i → hit b j →
    (links i).testBit j.val = true) (tree : Proof n) (k : ℕ)
    (cert : check links tree (List.replicate k (2^n-1)) = true)
    (bs : List α) (cover : ∀ i, ∃ b ∈ bs, hit b i) : k < bs.length := by
  classical
  by_contra! small
  by_cases h : bs = []
  · subst bs
    cases tree with
    | stop i | step i _ => simpa using cover i
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
  let more := bs ++ List.replicate (k-bs.length) b
  have len : more.length = k := by simp only [more, List.length_append, List.length_replicate]; omega
  apply sound hit links pair tree _ cert
  refine ⟨more, ?_, fun i => ?_⟩
  · rw [← len]
    generalize more = l
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      simp only [List.length_cons, List.replicate_succ]
      exact .cons (fun i _ => by simp [Nat.testBit_two_pow_sub_one]) ih
  · obtain ⟨a, ha, good⟩ := cover i
    exact ⟨a,List.mem_append_left _ ha,good⟩

end
#print axioms lower
end Checkpoint149
