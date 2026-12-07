import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Group.Fin.Basic

namespace PortableGeometry

abbrev V := Fin 21

def matrix (i j : V) : Bool :=
  (([1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,
     330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480] :
     List ℕ).getD i.val 0).testBit j.val

def points (j : V) := Finset.univ.filter fun i => matrix i j = true

theorem line_size : ∀ j, (points j).card = 5 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem line_meet : ∀ j k, j ≠ k → (points j ∩ points k).card ≤ 1 := by decide +kernel

/-- Pair intersections bound the amount of overcount in a union of lines. -/
theorem union_bound (s : Finset V) :
    5 * s.card ≤ (s.biUnion points).card + s.card.choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s outside ih =>
    have meet : (points j ∩ s.biUnion points).card ≤ s.card := by
      rw [Finset.inter_biUnion]
      calc _ ≤ ∑ k ∈ s, (points j ∩ points k).card := Finset.card_biUnion_le
           _ ≤ ∑ _k ∈ s, 1 := Finset.sum_le_sum fun k hk =>
             line_meet _ _ (fun e => outside (e ▸ hk))
           _ = _ := by simp
    have size := Finset.card_union_add_card_inter (points j) (s.biUnion points)
    rw [line_size] at size
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem outside, Nat.choose_succ_succ']
    simp only [Nat.choose_one_right]
    change 5 * (s.card + 1) ≤ (points j ∪ s.biUnion points).card + (s.card + s.card.choose 2)
    omega

/-- Every legal rectangle with at least six columns has at most six rows. -/
theorem six_bound (a b : Finset V)
    (legal : ∀ i ∈ a, ∀ j ∈ b, matrix i j = false)
    (six : 6 ≤ b.card) : a.card ≤ 6 := by
  obtain ⟨s, sub, eq⟩ := Finset.exists_subset_card_eq six
  have bound := union_bound s
  rw [eq] at bound
  have dis : Disjoint a (s.biUnion points) := by
    rw [Finset.disjoint_left]
    intro i hi hin
    obtain ⟨j, hj, one⟩ := Finset.mem_biUnion.mp hin
    have one' := (Finset.mem_filter.mp one).2
    simp [legal i hi j (sub hj)] at one'
  have card := Finset.card_le_univ (a ∪ s.biUnion points)
  rw [Finset.card_union_of_disjoint dis] at card
  change a.card + (s.biUnion points).card ≤ 21 at card
  change 30 ≤ (s.biUnion points).card + 15 at bound
  omega

def allowed (m : V → V → Bool) (s : Finset V) : Finset V :=
  Finset.univ.filter fun j => ∀ i ∈ s, m i j = false

abbrev Box := Finset V × Finset V

def legal (r : Box) : Prop := ∀ i ∈ r.1, ∀ j ∈ r.2, matrix i j = false

/-- A rectangle from a short row seed or a short column seed, extended on the
opposite side by taking all compatible positions. -/
def candidate (r : Box) : Prop :=
  (∃ s : Finset V, s.card ≤ 6 ∧ r = (s, allowed matrix s)) ∨
  (∃ s : Finset V, s.card ≤ 5 ∧ r = (allowed (fun j i => matrix i j) s, s))

theorem candidate_legal {r : Box} (h : candidate r) : legal r := by
  rcases h with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
  · exact fun i hi j hj => (Finset.mem_filter.mp hj).2 i hi
  · exact fun i hi j hj => (Finset.mem_filter.mp hi).2 j hj

theorem candidate_complete (r : Box) (h : legal r) :
    ∃ t : Box, candidate t ∧ r.1 ⊆ t.1 ∧ r.2 ⊆ t.2 := by
  by_cases small : r.1.card ≤ 6
  · refine ⟨(r.1, allowed matrix r.1), Or.inl ⟨_, small, rfl⟩, fun _ h => h, ?_⟩
    exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => h i hi j hj⟩
  · have small' : r.2.card ≤ 5 := by
      by_contra! big
      exact small (six_bound r.1 r.2 h (by omega))
    refine ⟨(allowed (fun j i => matrix i j) r.2, r.2), Or.inr ⟨_, small', rfl⟩, ?_, fun _ h => h⟩
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩

def flip (m : V → V → Bool) : V → V → Bool := fun i j => m j i

theorem extensive (m : V → V → Bool) (s : Finset V) :
    s ⊆ allowed (flip m) (allowed m s) := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hj => (Finset.mem_filter.mp hj).2 i hi⟩

theorem antitone_allowed (m : V → V → Bool) {a b : Finset V} (h : a ⊆ b) :
    allowed m b ⊆ allowed m a := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp hj).2 i (h hi)⟩

theorem triple (m : V → V → Bool) (s : Finset V) :
    allowed m (allowed (flip m) (allowed m s)) = allowed m s :=
  Finset.Subset.antisymm (antitone_allowed m (extensive m s)) (extensive (flip m) (allowed m s))

def close (r : Box) : Box :=
  let a := allowed (flip matrix) r.2
  (a, allowed matrix a)

def contains (t r : Box) : Prop := r.1 ⊆ t.1 ∧ r.2 ⊆ t.2

def saturated (r : Box) : Prop :=
  r.1 = allowed (flip matrix) r.2 ∧ r.2 = allowed matrix r.1

theorem close_saturated (r : Box) : saturated (close r) :=
  ⟨(triple (flip matrix) r.2).symm, rfl⟩

theorem close_legal (r : Box) : legal (close r) :=
  fun i hi _ hj => (Finset.mem_filter.mp hj).2 i hi

theorem close_contains (r : Box) (h : legal r) : contains (close r) r :=
  ⟨fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ hi⟩,
   extensive (flip matrix) r.2⟩

/-- A saturated box admits no larger legal rectangle. This also covers the
degenerate limiting rectangles with an empty side. -/
theorem saturated_maximal {s t : Box} (sat : saturated s) (ok : legal t) (larger : contains t s) :
    s = t := by
  have ht := close_contains t ok
  apply Prod.ext
  · apply Finset.Subset.antisymm larger.1
    rw [sat.1]
    exact ht.1.trans (antitone_allowed _ larger.2)
  · apply Finset.Subset.antisymm larger.2
    rw [sat.2]
    apply Finset.Subset.trans _ (antitone_allowed _ larger.1)
    exact fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => ok _ hi _ hj⟩

def fromSeed (t : Box) : Prop := ∃ s, candidate s ∧ t = close s

theorem cofinal (r : Box) (h : legal r) : ∃ t, fromSeed t ∧ contains t r := by
  obtain ⟨s, hs, hr⟩ := candidate_complete r h
  have sub := close_contains s (candidate_legal hs)
  exact ⟨close s, ⟨s, hs, rfl⟩, hr.1.trans sub.1, hr.2.trans sub.2⟩

def covers (L : List Box) : Prop :=
  ∀ i j, matrix i j = false → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2

theorem closed_cover_iff (k : ℕ) :
    (∃ L : List Box, L.length ≤ k ∧ (∀ r ∈ L, legal r) ∧ covers L) ↔
    ∃ L : List Box, L.length ≤ k ∧ (∀ r ∈ L, fromSeed r) ∧ covers L := by
  classical
  constructor
  · rintro ⟨L, size, ok, cover⟩
    let f (r : Box) := if h : legal r then (cofinal r h).choose else r
    have hf (r : Box) (h : legal r) : fromSeed (f r) ∧ contains (f r) r := by
      simpa only [f, dite_eq_left h] using (cofinal r h).choose_spec
    refine ⟨L.map f, by simpa using size, ?_, ?_⟩
    · intro t ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact (hf r (ok r hr)).1
    · intro i j zero
      obtain ⟨r, hr, hi, hj⟩ := cover i j zero
      have sub := (hf r (ok r hr)).2
      exact ⟨f r, List.mem_map.mpr ⟨r, hr, rfl⟩, sub.1 hi, sub.2 hj⟩
  · rintro ⟨L, size, packed, cover⟩
    refine ⟨L, size, ?_, cover⟩
    intro t ht
    obtain ⟨s, _, rfl⟩ := packed t ht
    exact close_legal s

def shift (k : V) (s : Finset V) := s.image fun i => i + k
def move (k : V) (r : Box) : Box := (shift k r.1, shift k r.2)

theorem shift_add (k l : V) (s : Finset V) : shift l (shift k s) = shift (k+l) s := by
  simp [shift, Finset.image_image]

theorem move_add (k l : V) (r : Box) : move l (move k r) = move (k+l) r := by
  simp [move, shift_add]

theorem move_zero (r : Box) : move 0 r = r := by simp [move, shift]

theorem matrix_shift : ∀ (i j k : V), matrix (i+k) (j+k) = matrix i j := by decide +kernel

theorem legal_move {r : Box} (h : legal r) (k : V) : legal (move k r) := by
  intro i hi j hj
  change i ∈ r.1.image (fun x => x + k) at hi
  change j ∈ r.2.image (fun x => x + k) at hj
  obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp hi
  obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hj
  rw [←ea, ←eb, matrix_shift]
  exact h a ha b hb

theorem contains_move {r s : Box} (h : contains r s) (k : V) :
    contains (move k r) (move k s) :=
  ⟨Finset.image_subset_image h.1, Finset.image_subset_image h.2⟩

theorem fromSeed_move {r : Box} (hr : fromSeed r) (k : V) : fromSeed (move k r) := by
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨t, ht, larger⟩ := cofinal _ (legal_move (close_legal x) k)
  have inv := contains_move larger (-k)
  rw [move_add, add_neg_cancel, move_zero] at inv
  have back := saturated_maximal (close_saturated x)
    (legal_move (ht.elim fun y hy => hy.2 ▸ close_legal y) (-k)) inv
  have eq := congrArg (move k) back
  rw [move_add, neg_add_cancel, move_zero] at eq
  exact eq.symm ▸ ht

def code (r : Box) : ℕ := (∑ i ∈ r.1, 2 ^ i.val) * 2^21 + ∑ j ∈ r.2, 2 ^ j.val

def representative (r : Box) : Prop := fromSeed r ∧ ∀ k, code r ≤ code (move k r)

/-- It suffices to generate the shift orbit of one least-code member of each
class of maximal boxes. -/
theorem representative_complete (r : Box) (ok : legal r) :
    ∃ t : Box, representative t ∧ ∃ k : V, contains (move k t) r := by
  obtain ⟨s, hs, sub⟩ := cofinal r ok
  have nonempty : ∃ n : ℕ, ∃ k : V, code (move k s) = n := ⟨_, 0, rfl⟩
  obtain ⟨k, eq⟩ := Nat.find_spec nonempty
  refine ⟨move k s, ⟨fromSeed_move hs k, ?_⟩, -k, ?_⟩
  · intro l
    rw [move_add, eq]
    exact Nat.find_min' nonempty ⟨k+l, rfl⟩
  · simpa [move_add, move_zero] using sub

#print axioms closed_cover_iff
#print axioms saturated_maximal
#print axioms representative_complete
end PortableGeometry
