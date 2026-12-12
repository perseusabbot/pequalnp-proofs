import Pivot

namespace Checkpoint149

abbrev V := Fin 21
abbrev Cell := V × V
abbrev Box := Finset V × Finset V

def entry (i j : V) : Bool :=
  (([1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,
     330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480] :
     List ℕ).getD i.val 0).testBit j.val

def good (x : Cell) := entry x.1 x.2 = false
def across (x y : Cell) := entry x.1 y.2
def together (x y : Cell) : Bool := !(across x y || across y x)
def avoid (x y : Cell) : ℕ :=
  if x.1 = y.1 ∨ x.2 = y.2 then 5 else if across x y && across y x then 4 else 6

def containsCell (b : Box) (x : Cell) : Bool := decide (x.1 ∈ b.1 ∧ x.2 ∈ b.2)
def touches (x y : Cell) (b : Box) : Bool := containsCell b x || containsCell b y

def Legal (bs : List Box) := ∀ b ∈ bs, ∀ r ∈ b.1, ∀ c ∈ b.2, entry r c = false
def Covers (bs : List Box) :=
  ∀ r c, entry r c = false → ∃ b ∈ bs, r ∈ b.1 ∧ c ∈ b.2

theorem common {b : Box} (legal : ∀ r ∈ b.1, ∀ c ∈ b.2, entry r c = false)
    {x y : Cell} (hx : containsCell b x) (hy : containsCell b y) : together x y = true := by
  have h := of_decide_eq_true hx
  have g := of_decide_eq_true hy
  simp [together,across,legal _ h.1 _ g.2,legal _ g.1 _ h.2]

def witness (x y : Cell) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Cell) (links : Fin n → ℕ) (tree : Proof n),
    (∀ i, good (p i) ∧ together (p i) x = false ∧ together (p i) y = false) ∧
    (∀ i j, together (p i) (p j) = true → (links i).testBit j.val = true) ∧
    check links tree (List.replicate k (2^n-1)) = true

theorem misses {x y : Cell} {k : ℕ} (cert : witness x y k)
    (bs : List Box) (legal : Legal bs) (cover : Covers bs) :
    k < (bs.filter (fun b => !touches x y b)).length := by
  obtain ⟨n, p, links, tree, sites, pair, ok⟩ := cert
  let hit (b : Box) (i : Fin n) : Prop := b ∈ bs ∧ containsCell b (p i)
  refine lower hit links (fun b i j hi hj => pair i j (common (legal _ hi.1) hi.2 hj.2))
    tree k ok _ ?_
  intro i
  obtain ⟨b,hb,h₁,h₂⟩ := cover _ _ (sites i).1
  have val : containsCell b (p i) := decide_eq_true ⟨h₁,h₂⟩
  refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hb, val⟩
  have cx : containsCell b x = false := by
    by_contra! h
    have := common (legal b hb) val (Bool.eq_true_of_not_eq_false h)
    simp [(sites i).2.1] at this
  have cy : containsCell b y = false := by
    by_contra! h
    have := common (legal b hb) val (Bool.eq_true_of_not_eq_false h)
    simp [(sites i).2.2] at this
  simp [touches,cx,cy]

theorem partition {α : Type} (p : α → Bool) (bs : List α) :
    (bs.filter p).length + (bs.filter (fun b => !p b)).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons a bs ih => cases h : p a <;> simp [h] <;> omega

/-- A symmetry acts on row and column labels and may exchange the axes. -/
structure Motion where
  swap : Bool
  row : V → V
  col : V → V

def Motion.map (s : Motion) (x : Cell) : Cell :=
  if s.swap then (s.col x.2, s.row x.1) else (s.row x.1, s.col x.2)

def Motion.valid (s : Motion) :=
  ∀ i j : V, entry (s.map (i,j)).1 (s.map (i,j)).2 = entry i j

theorem Motion.preserves {s : Motion} (ok : s.valid) (x y : Cell) :
    together (s.map x) (s.map y) = together x y := by
  have u := ok x.1 y.2
  have v := ok y.1 x.2
  cases h : s.swap <;> simp [together, across, Motion.map,h] at u v ⊢ <;>
    simp [u,v,Bool.and_comm]

theorem move {s : Motion} (ok : s.valid) {x y : Cell} {k : ℕ} (h : witness x y k) :
    witness (s.map x) (s.map y) k := by
  obtain ⟨n, p, links, tree, sites, pair, chk⟩ := h
  refine ⟨n,s.map ∘ p,links,tree,fun i => ?_,fun i j => ?_,chk⟩
  · exact ⟨(ok (p i).1 (p i).2).trans (sites i).1,
      (Motion.preserves ok _ _).trans (sites i).2.1, (Motion.preserves ok _ _).trans (sites i).2.2⟩
  · simpa only [Function.comp_apply,Motion.preserves ok] using pair i j

def base : Cell := (0,1)
theorem Motion.avoid_preserves {s : Motion} (ok : s.valid)
    (inj : ∀ r c : V, (s.row r = s.row c ↔ r = c) ∧ (s.col r = s.col c ↔ r = c))
    (x y : Cell) : avoid (s.map x) (s.map y) = avoid x y := by
  have u := ok x.1 y.2
  have v := ok y.1 x.2
  have ir := (inj x.1 y.1).1
  have ic := (inj x.2 y.2).2
  cases h : s.swap <;> simp [across,Motion.map,h,avoid,ir,ic] at u v ⊢ <;>
    simp [u,v]; simp [or_comm,and_comm]

theorem liftBack (s t : Motion) (ok : s.valid) (rev : t.valid)
    (inj : ∀ r c : V, (s.row r = s.row c ↔ r = c) ∧ (s.col r = s.col c ↔ r = c))
    (back : ∀ r c, t.map (s.map (r,c)) = (r,c)) {x y : Cell}
    (w : witness (s.map x) (s.map y) (avoid (s.map x) (s.map y) - 1)) :
    witness x y (avoid x y - 1) := by
  have m := move rev w
  rw [Motion.avoid_preserves ok inj, show t.map (s.map x) = x from back x.1 x.2,
    show t.map (s.map y) = y from back y.1 y.2] at m
  exact m
#print axioms misses
#print axioms liftBack
end Checkpoint149
