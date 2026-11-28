import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Checkpoint141

open Finset
open scoped RealInnerProductSpace

abbrev V := Fin 21
abbrev Space := EuclideanSpace ℝ V

def incidence : List Nat :=
  [1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]

def zeroEntry (p q : V) : Bool := !((incidence.getD p.val 0).testBit q.val)
def target (p q : V) : ℤ := if zeroEntry p q then 1 else 0
def direction (p q : V) : ℤ := 3 * target p q - 2

set_option maxHeartbeats 0 in
theorem boardProduct : ∀ p r : V, (∑ q : V, target p q * direction r q) =
    (if p = r then 12 else 0) + 4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem boardDifference : ∀ p q : V, zeroEntry p q = true →
    (∑ r : V, ((if r = p then (6 : ℤ) else 0) - direction r q)^2) = 60 := by decide +kernel

theorem boardTotal : (∑ p : V, ∑ q : V, target p q) = 336 := by decide +kernel

noncomputable def vector (f : V → ℝ) : Space := WithLp.toLp 2 f
theorem vector_apply (f : V → ℝ) (i : V) : vector f i = f i := rfl

theorem euclidDot (x y : Space) : inner ℝ x y = ∑ r : V, x r * y r := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

noncomputable def score (x : Space) (q : V) : ℝ := ∑ r : V, x r * (direction r q : ℝ)

theorem permuteSum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem boardEnergy (x : Space) :
    (∑ p : V, ∑ q : V, (target p q : ℝ) * (x p * score x q)) =
      12 * ‖x‖ ^ 2 + 4 * (∑ p : V, x p)^2 := by
  have product (p r : V) : (∑ q : V, (target p q : ℝ) * (direction r q : ℝ)) =
        (if p = r then (12 : ℝ) else 0) + 4 := by
    exact_mod_cast boardProduct p r
  have separate (p : V) : (∑ q : V, (target p q : ℝ) * (x p * score x q)) =
      ∑ r : V, x p * x r * (∑ q : V, (target p q : ℝ) * (direction r q : ℝ)) := by
    simp only [score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro q _
    ring
  have norm : (∑ p : V, (x p)^2) = ‖x‖^2 := by
    simpa only [sq, euclidDot] using real_inner_self_eq_norm_sq x
  calc
    _ = ∑ p : V, ∑ r : V, ((if r = p then 12 * (x p)^2 else 0) + (4*x p)*x r) := by
      simp_rw [separate, product]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro r _
      by_cases h : r = p
      · subst r; simp; ring
      · simp [h,Ne.symm h]; ring
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
      rw [← sum_mul, ← mul_sum, norm]
      ring

/-- Bessel's inequality limits the contribution of one repeated zero cell. -/
theorem entryCost {d : ℕ} (x : Fin d → Space) (on : Orthonormal ℝ x)
    {p q : V} (zero : zeroEntry p q = true) :
    -5 ≤ 2 * ∑ l, x l p * score (x l) q := by
  let z := vector fun r => (((if r = p then (6 : ℤ) else 0) - direction r q : ℤ) : ℝ)
  have hz : ‖z‖^2 = 60 := by
    rw [← real_inner_self_eq_norm_sq,euclidDot]
    change (∑ r : V, (((if r=p then (6 : ℤ) else 0) - direction r q : ℤ) : ℝ) *
      (((if r=p then (6 : ℤ) else 0) - direction r q : ℤ) : ℝ)) = 60
    simp only [← sq, ← Int.cast_pow, ← Int.cast_sum, boardDifference p q zero, Int.cast_ofNat]
  have coeff (l : Fin d) : inner ℝ (x l) z = 6 * x l p - score (x l) q := by
    rw [euclidDot]
    change (∑ r : V, x l r * (((if r = p then (6 : ℤ) else 0) - direction r q : ℤ) : ℝ)) = _
    simp only [Int.cast_sub, mul_sub, sum_sub_distrib, score]
    congr 1
    simp [apply_ite, mul_comm]
  have bound := on.sum_inner_products_le (s := univ) z
  simp only [coeff, Real.norm_eq_abs,sq_abs,hz] at bound
  have term (l : Fin d) : (-24 : ℝ) * (x l p * score (x l) q) ≤ (6*x l p - score (x l) q)^2 := by
    nlinarith [sq_nonneg (6*x l p + score (x l) q)]
  have b := sum_le_sum (s := univ) (fun l _ => term l)
  rw [← mul_sum] at b
  linarith

noncomputable def flag (R : Finset V) (p : V) : ℝ := if p ∈ R then 1 else 0
noncomputable def hits {k : ℕ} (R C : Fin k → Finset V) (p q : V) : ℝ :=
  ∑ h, flag (R h) p * flag (C h) q

def totalArea {k : ℕ} (R C : Fin k → Finset V) : ℕ := ∑ h, (R h).card * (C h).card

theorem factorHits {k : ℕ} (R C : Fin k → Finset V) (x y : V → ℝ) :
    (∑ p, ∑ q, hits R C p q * (x p * y q)) =
      ∑ h, (∑ p, flag (R h) p * x p) * (∑ q, flag (C h) q * y q) := by
  simp only [hits, sum_mul]
  rw [permuteSum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

theorem sumFlags (s : Finset V) : (∑ p, flag s p) = (s.card : ℝ) := by
  simp [flag]

theorem sumHits {k : ℕ} (R C : Fin k → Finset V) :
    (∑ p, ∑ q, hits R C p q) = (totalArea R C : ℝ) := by
  simpa [sumFlags, totalArea] using factorHits R C (fun _ => 1) (fun _ => 1)

theorem hitProperties {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) (p q : V) :
    0 ≤ hits R C p q - (target p q : ℝ) ∧
    (zeroEntry p q = false → hits R C p q - (target p q : ℝ) = 0) := by
  cases e : zeroEntry p q with
  | false =>
    have none (h : Fin k) : flag (R h) p * flag (C h) q = 0 := by
      by_cases hr : p ∈ R h
      · have hc : q ∉ C h := fun hc => by simpa [e] using legal h p q hr hc
        simp [flag,hc]
      · simp [flag,hr]
    simp [hits,none,target,e]
  | true =>
    obtain ⟨h,hr,hc⟩ := covers p q e
    have nn (j : Fin k) : 0 ≤ flag (R j) p * flag (C j) q := by
      unfold flag
      split <;> split <;> norm_num
    have hsum := single_le_sum (s := univ) (f := fun j => flag (R j) p * flag (C j) q)
      (fun j _ => nn j) (mem_univ h)
    simp only [flag,hr,hc,ite_true,one_mul] at hsum
    simpa [hits,target,e,flag] using hsum

/-- Any legal cover of the posted board must pay for overlap in proportion to its rank deficit. -/
theorem rankArea {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    2184 ≤ 5 * totalArea R C + 24 * k := by
  classical
  let rows := fun h => vector (flag (R h))
  let S := Submodule.span ℝ (Set.range rows)
  let Y := Sᗮ
  let d := Module.finrank ℝ Y
  let b := stdOrthonormalBasis ℝ Y
  let x : Fin d → Space := fun l => (b l : Space)
  have on : Orthonormal ℝ x := (Y.subtypeₗᵢ.orthonormal_comp_iff).2 b.orthonormal
  have dimS : Module.finrank ℝ S ≤ k := by
    apply (finrank_span_le_card (Set.range rows)).trans
    simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le rows
  have dim : 21 ≤ k + d := by
    have ht := S.finrank_add_finrank_orthogonal
    change Module.finrank ℝ S + d = Module.finrank ℝ Space at ht
    rw [finrank_euclideanSpace_fin] at ht
    omega
  have rowzero (l : Fin d) (h : Fin k) : (∑ p, flag (R h) p * x l p) = 0 := by
    have hr : rows h ∈ S := Submodule.subset_span ⟨h,rfl⟩
    have hh := (S.mem_orthogonal (x l)).mp (b l).property (rows h) hr
    simpa only [euclidDot,rows,vector_apply] using hh
  let D := fun p q => hits R C p q - (target p q : ℝ)
  have energy (l : Fin d) : (∑ p, ∑ q, D p q * (x l p * score (x l) q)) ≤ -12 := by
    simp only [D,sub_mul,sum_sub_distrib]
    rw [factorHits,boardEnergy,on.norm_eq_one l]
    simp only [rowzero,zero_mul,sum_const_zero,one_pow,mul_one,zero_sub]
    nlinarith [sq_nonneg (∑ p, x l p)]
  let term := fun p q => ∑ l, x l p * score (x l) q
  have upper : (∑ p, ∑ q, D p q * term p q) ≤ (-12 : ℝ) * d := by
    have h := sum_le_sum (s := univ) (fun l _ => energy l)
    simp only [term,mul_sum]
    rw [permuteSum]
    simpa [mul_comm] using h
  have cell (p q : V) : -5 * D p q ≤ 2 * (D p q * term p q) := by
    obtain ⟨hn,hf⟩ := hitProperties R C legal covers p q
    change 0 ≤ D p q at hn
    cases e : zeroEntry p q with
    | false =>
      have hz : D p q = 0 := hf e
      simp [hz]
    | true =>
      have h := mul_le_mul_of_nonneg_left (entryCost x on e) hn
      change D p q * (-5) ≤ D p q * (2 * term p q) at h
      linarith
  have lower := sum_le_sum (s := univ) (fun p _ =>
    sum_le_sum (s := univ) (fun q _ => cell p q))
  simp only [← mul_sum] at lower
  have totalM : (∑ p, ∑ q, (target p q : ℝ)) = 336 := by exact_mod_cast boardTotal
  have totalD : (∑ p, ∑ q, D p q) = (totalArea R C : ℝ) - 336 := by
    simp only [D,sum_sub_distrib,sumHits,totalM]
  rw [totalD] at lower
  have dim' : (21 : ℝ) ≤ k + d := by exact_mod_cast dim
  have result : (2184 : ℝ) ≤ 5 * totalArea R C + 24 * k := by linarith
  exact_mod_cast result

abbrev Box := Finset V × Finset V

/-- The board, legality and coverage hypotheses use the desk's list-of-rectangles format. -/
theorem listRankArea (L : List Box)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false)
    (covers : ∀ p q : V, (incidence.getD p.val 0).testBit q.val = false →
      ∃ b ∈ L, p ∈ b.1 ∧ q ∈ b.2) :
    2184 ≤ 5 * (L.map (fun b => b.1.card * b.2.card)).sum + 24 * L.length := by
  let R := fun i : Fin L.length => (L.get i).1
  let C := fun i : Fin L.length => (L.get i).2
  have hl (i : Fin L.length) (p q : V) (hr : p ∈ R i) (hc : q ∈ C i) : zeroEntry p q = true := by
    unfold zeroEntry
    rw [legal _ (L.get_mem i) p hr q hc]
    rfl
  have hc (p q : V) (z : zeroEntry p q = true) : ∃ i, p ∈ R i ∧ q ∈ C i := by
    obtain ⟨b,hb,hr,hc⟩ := covers p q (by simpa [zeroEntry] using z)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i,hr,hc⟩
  have sa : totalArea R C = (L.map (fun b => b.1.card * b.2.card)).sum := by
    have maps := congrArg (List.map (fun b : Box => b.1.card * b.2.card)) (List.ofFn_get L)
    rw [List.map_ofFn] at maps
    simpa only [List.sum_ofFn,totalArea,R,C,Function.comp_apply] using congrArg List.sum maps
  simpa only [sa] using rankArea R C hl hc

theorem thirteenArea (L : List Box) (size : L.length ≤ 13)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false)
    (covers : ∀ p q : V, (incidence.getD p.val 0).testBit q.val = false →
      ∃ b ∈ L, p ∈ b.1 ∧ q ∈ b.2) : 375 ≤ (L.map (fun b => b.1.card * b.2.card)).sum := by
  have := listRankArea L legal covers
  omega

theorem fourteenArea (L : List Box) (size : L.length ≤ 14)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false)
    (covers : ∀ p q : V, (incidence.getD p.val 0).testBit q.val = false →
      ∃ b ∈ L, p ∈ b.1 ∧ q ∈ b.2) : 370 ≤ (L.map (fun b => b.1.card * b.2.card)).sum := by
  have := listRankArea L legal covers
  omega


set_option maxHeartbeats 0 in
theorem boardGram : ∀ q t : V, (∑ p : V, direction p q * direction p t) =
    (if q = t then (36 : ℤ) else 0) := by decide +kernel

/-- A single legal rectangle has area at most 36, by the same board directions. -/
theorem oneArea (R C : Finset V) (ok : ∀ p ∈ R, ∀ q ∈ C, zeroEntry p q = true) :
    R.card * C.card ≤ 36 := by
  classical
  let v (p : V) := ∑ q ∈ C, direction p q
  have en : (∑ p : V, v p ^ 2) = 36 * (C.card : ℤ) := by
    calc
      _ = ∑ p : V, ∑ q ∈ C, ∑ t ∈ C, direction p q * direction p t := by
        simp only [v,sq,sum_mul,mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ q ∈ C, ∑ t ∈ C, ∑ p : V, direction p q * direction p t := by
        rw [sum_comm (s := (univ : Finset V)) (t := C)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp [boardGram,mul_comm]
  have eq (p : V) (hp : p ∈ R) : v p = (C.card : ℤ) := by
    have h (q : V) (hq : q ∈ C) : direction p q = 1 := by simp [direction,target,ok p hp q hq]
    simp [v,sum_congr rfl h]
  have le := sum_le_univ_sum_of_nonneg (s := R) (f := fun p : V => v p ^ 2)
    (fun i => sq_nonneg (v i))
  rw [en] at le
  have scaled : (R.card : ℤ) * C.card ^ 2 ≤ 36 * C.card := by
    calc
      _ = ∑ p ∈ R, v p ^ 2 := by
        rw [sum_congr rfl (fun p hp => congrArg (fun n : ℤ => n ^ 2) (eq p hp))]
        simp
      _ ≤ _ := le
  by_cases empty : C.card = 0
  · simp [empty]
  have pos : (0 : ℤ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero empty
  have cap : (R.card : ℤ) * C.card ≤ 36 := by
    apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [scaled]
  exact_mod_cast cap

/-- Two positions must contribute more than 28 cells each. Positions count with multiplicity. -/
theorem twoLargeAreas {k : Nat} (R C : Fin k → Finset V) (size : k ≤ 13)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    2 ≤ (univ.filter (fun i => 28 < (R i).card * (C i).card)).card := by
  classical
  let a := fun i => (R i).card * (C i).card
  let large := univ.filter fun i => 28 < a i
  have lo := rankArea R C legal covers
  have bound (i : Fin k) : a i ≤ 28 + (if i ∈ large then 8 else 0) := by
    by_cases hi : 28 < a i
    · have cap := oneArea (R i) (C i) (fun p hp q hq => legal i p q hp hq)
      simpa [large,hi] using cap
    · simp [large,hi]; omega
  have cap := sum_le_sum (s := univ) (fun i _ => bound i)
  have extra : (∑ i, if i ∈ large then 8 else 0) = large.card * 8 := by simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,extra] at cap
  change 2184 ≤ 5*(∑ i, a i) + 24*k at lo
  change 2 ≤ large.card
  omega

#print axioms boardGram
#print axioms oneArea
#print axioms twoLargeAreas
#print axioms boardProduct
#print axioms boardDifference
#print axioms boardEnergy
#print axioms entryCost
#print axioms rankArea
#print axioms listRankArea
#print axioms thirteenArea
#print axioms fourteenArea
end Checkpoint141
