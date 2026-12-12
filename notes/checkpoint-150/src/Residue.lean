import Skew

namespace Checkpoint150
open Checkpoint141 Checkpoint142.Concentration Checkpoint148 Finset

/-- At the threshold b+1 write x = d−b and record the side with a bit. -/
def cost (x : ℤ) := x*(x-1)
def bit (x : ℤ) : ℤ := if 1 ≤ x then 1 else 0

theorem costNonneg (x : ℤ) : 0 ≤ cost x := by
  by_cases h : x ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem mirror (x : ℤ) : bit (1-x) = 1-bit x ∧ cost (1-x) = cost x := by
  refine ⟨?_,by unfold cost; ring⟩
  unfold bit
  split <;> split <;> omega

theorem localBounds (x : ℤ) :
    4*x - 6*bit x ≤ cost x ∧ 2*x - 2*bit x ≤ cost x ∧
    0 ≤ bit x ∧ bit x ≤ 1 ∧ bit x^2 = bit x := by
  have c := costNonneg x
  by_cases h : 1 ≤ x
  · simp only [bit,h,ite_true]
    have d := costNonneg (x-2)
    have e := costNonneg (x-1)
    unfold cost at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · simp only [bit,h,ite_false]
    unfold cost at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem squareFloor (z a : ℤ) (ha : 0 ≤ a) (h : z ≤ -a ∨ a ≤ z) : a^2 ≤ z^2 := by
  rcases h with h|h
  · nlinarith only [h,ha]
  · nlinarith only [h,ha]

/-- Charge for a crossing when y is on the upper side. -/
theorem crossing (x y t z : ℤ) (hz : z = 10*(x-y)-39*t) (hx : x ≤ 0) (hy : 1 ≤ y) :
    100 + 52*(x+y-1) ≤ z^2 + 26*(cost x+cost y) := by
  have c : 2*(x+y-1) ≤ cost x+cost y := by
    have a := costNonneg x
    have b := costNonneg (y-1)
    unfold cost at *
    linarith
  by_cases large : 4 ≤ y-x
  · by_cases h : x ≤ -2
    · have a := costNonneg (y-1)
      unfold cost at *
      nlinarith only [sq_nonneg z,a,h]
    · have ty : 3 ≤ y := by omega
      unfold cost
      by_cases h3 : y = 3
      · have hx1 : x = -1 := by omega
        subst x y
        linarith only [sq_nonneg z]
      · have hy4 : 4 ≤ y := by omega
        linarith only [sq_nonneg z,sq_nonneg x,hx, mul_nonneg (sub_nonneg.mpr hy4) (show (0:ℤ) ≤ y-1 by omega),hy4]
  by_cases far : 3 ≤ y-x
  · have h := squareFloor z 9 (by decide) (by omega)
    have eq : y = x+3 := by omega
    subst y
    have a := costNonneg (x+1)
    unfold cost at *
    linarith
  have h := squareFloor z 10 (by decide) (by rcases lt_trichotomy t 0 with h|h|h <;> omega)
  linarith only [h,c]

theorem skewCost (x y t z : ℤ) (hz : z = 10*(x-y)-39*t) :
    100*((bit x-bit y)^2) + 52*((x-bit x)+(y-bit y)) ≤ z^2 + 26*(cost x+cost y) := by
  have a := (localBounds x).2.1
  have b := (localBounds y).2.1
  by_cases h : bit x = bit y
  · rw [h] at a ⊢
    linarith only [sq_nonneg z,a,b]
  unfold bit at h ⊢
  split <;> split
  · omega
  · have k := crossing y x (-t) (-z) (by omega) (by omega) (by omega)
    linarith only [k]
  · have k := crossing x y t z hz (by omega) (by omega)
    linarith only [k]
  · omega

def offset (b : ℤ) {k : ℕ} (R C : Fin k → Finset V) (p : V) : ℤ :=
  (∑ q : V, (coverCount R C p q : ℤ)) - b

def blocked {k : ℕ} (R C : Fin k → Finset V) (p r : V) : ℤ :=
  ∑ q : V, (coverCount R C p q : ℤ) * (1-target r q)

noncomputable def delta {k : ℕ} (R C : Fin k → Finset V) (p r : V) : ℝ :=
  product R C p r - product R C r p

theorem offsetSum (b : ℤ) {k : ℕ} (R C : Fin k → Finset V) (p : V) :
    (offset b R C p : ℝ) = (∑ q : V, hits R C p q) - b := by
  simp only [offset,Int.cast_sub,Int.cast_sum,Int.cast_natCast,countHits]

theorem productOffset (b : ℤ) {k : ℕ} (R C : Fin k → Finset V) (p r : V) :
    product R C p r = 10*((offset b R C p : ℝ)+b) - 39*(blocked R C p r : ℝ) := by
  rw [offsetSum b,sub_add_cancel]
  simp only [blocked,product,Int.cast_sum,Int.cast_mul,Int.cast_natCast,countHits,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [shift,direction,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_one]
  ring

theorem pairCost (b : ℤ) {k : ℕ} (R C : Fin k → Finset V) (p r : V) :
    100*((bit (offset b R C p) : ℝ) - bit (offset b R C r))^2 +
      52*(((offset b R C p : ℝ) - bit (offset b R C p))+
          ((offset b R C r : ℝ) - bit (offset b R C r))) ≤
      (delta R C p r)^2 + 26*((cost (offset b R C p) : ℝ) + cost (offset b R C r)) := by
  let x := offset b R C p
  let y := offset b R C r
  let t := blocked R C p r - blocked R C r p
  let z := 10*(x-y)-39*t
  have eq : delta R C p r = (z:ℝ) := by
    simp only [delta,productOffset b,z,t,x,y,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [eq]
  exact_mod_cast skewCost x y t z rfl

#print axioms skewCost
#print axioms pairCost
end Checkpoint150
