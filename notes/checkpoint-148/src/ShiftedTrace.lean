import ShapeConcentration

namespace Checkpoint148

open Checkpoint141 Checkpoint142.Concentration Finset
open scoped RealInnerProductSpace

/-- The shifted board takes value 10 on every legal cell and −29 elsewhere. -/
def shift (p q : V) : ℤ := 13 * direction p q - 3

set_option maxHeartbeats 0 in
theorem shiftGram : ∀ q t : V, (∑ r : V, shift r q * shift r t) =
    (if q = t then (6084 : ℤ) else 0) - 279 := by decide +kernel

/-- The Gram identity on an arbitrary row, including the correction for its total. -/
theorem rowGram (u : V → ℝ) :
    (∑ r : V, (∑ q : V, u q * (shift r q : ℝ)) ^ 2) =
    6084 * (∑ q : V, (u q)^2) - 279 * (∑ q, u q)^2 := by
  have gram (q t : V) : (∑ r : V, (shift r q : ℝ) * (shift r t : ℝ)) =
      (if q = t then (6084 : ℝ) else 0) - 279 := by exact_mod_cast shiftGram q t
  calc
    _ = ∑ r : V, ∑ q : V, ∑ t : V, (u q * u t) * ((shift r q : ℝ) * shift r t) := by
      simp only [sq,sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ q : V, ∑ t : V, (u q * u t) * (∑ r : V, (shift r q : ℝ) * shift r t) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset V)) (t := univ)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ q, (6084 * (u q)^2 - (279 * u q) * (∑ t, u t)) := by
      refine sum_congr rfl fun q _ => ?_
      simp_rw [gram, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq,
        mem_univ, ite_true, ← sum_mul, ← mul_sum]
      ring
    _ = _ := by simp only [sum_sub_distrib, ← sum_mul, ← mul_sum]; ring

noncomputable def product {k : ℕ} (R C : Fin k → Finset V) (p r : V) : ℝ :=
  ∑ q : V, hits R C p q * (shift r q : ℝ)

theorem diagonal {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (∑ p, product R C p p) = 10 * (totalArea R C : ℝ) := by
  rw [← sumHits]
  simp only [product,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  cases e : zeroEntry p q with
  | false =>
    have h := (hitProperties R C legal covers p q).2 e
    simp [target,e] at h
    simp [h]
  | true => norm_num [shift,direction,target,e]; ring

/-- The off-image part of subtracting a scalar matrix costs at least
(21−k) times the squared scalar in Frobenius norm. -/
theorem traceBound {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14) (a : ℝ) :
    2*a*(∑ p, product R C p p) ≤
      (∑ p, ∑ r, (product R C p r)^2) + 14*a^2 := by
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
  have dim : 7 ≤ d := by
    have ht := S.finrank_add_finrank_orthogonal
    change Module.finrank ℝ S + d = Module.finrank ℝ Space at ht
    rw [finrank_euclideanSpace_fin] at ht
    omega
  have rowzero (l : Fin d) (h : Fin k) : (∑ p, flag (R h) p * x l p) = 0 := by
    have hr : rows h ∈ S := Submodule.subset_span ⟨h,rfl⟩
    have hh := (S.mem_orthogonal (x l)).mp (b l).property (rows h) hr
    simpa only [euclidDot,rows,vector_apply] using hh
  have prodzero (l : Fin d) (r : V) : ∑ p, x l p * product R C p r = 0 := by
    have hf := factorHits R C (x l) (fun q => (shift r q : ℝ))
    simp only [rowzero, zero_mul, sum_const_zero] at hf
    rw [← hf]
    simp only [product,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  let z (r : V) := vector fun p => product R C p r - (if p = r then a else 0)
  have lower (r : V) : (∑ l, (a * x l r)^2) ≤
      (∑ p, (product R C p r)^2) + a^2 - 2*a*product R C r r := by
    have innerEq (l : Fin d) : inner ℝ (x l) (z r) = -(a * x l r) := by
      simp only [euclidDot,z,vector_apply,mul_sub,sum_sub_distrib,prodzero,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      ring
    have normEq : ‖z r‖ ^ 2 = (∑ p, (product R C p r)^2) + a^2 - 2*a*product R C r r := by
      rw [← real_inner_self_eq_norm_sq,euclidDot]
      have split (p : V) : z r p * z r p =
          (product R C p r)^2 + (if p=r then a^2 - 2*a*product R C r r else 0) := by
        by_cases eq : p=r <;> simp [z,vector_apply,eq] <;> ring
      simp only [split,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      ring
    have h := on.sum_inner_products_le (s := univ) (z r)
    simpa only [innerEq,Real.norm_eq_abs,sq_abs,neg_sq,normEq] using h
  have all := sum_le_sum (s := univ) (fun r _ => lower r)
  have ortho (l : Fin d) : ∑ r, (x l r)^2 = 1 := by
    simpa only [euclidDot,sq,on.norm_eq_one l,one_mul] using real_inner_self_eq_norm_sq (x l)
  have basisSum : (∑ r, ∑ l, (a*x l r)^2) = d*a^2 := by
    rw [sum_comm]
    simp only [mul_pow, ← mul_sum, ortho, mul_one, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [basisSum] at all
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum] at all
  have dim' : (7:ℝ) ≤ d := by exact_mod_cast dim
  rw [sum_comm (f := fun p r => (product R C p r)^2)]
  linarith only [all,mul_le_mul_of_nonneg_right dim' (sq_nonneg a)]


theorem totalSquare {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (∑ p, ∑ q, (hits R C p q)^2) =
      3 * (totalArea R C : ℝ) - 672 + 2 * excessPairs R C := by
  have cell (p q : V) : (hits R C p q)^2 =
      (excess R C p q : ℝ)^2 + (excess R C p q : ℝ) + hits R C p q := by
    rw [castExcess R C legal covers]
    cases e : zeroEntry p q with
    | false =>
      have h := (hitProperties R C legal covers p q).2 e
      simp [target,e] at h
      simp [target,e,h]
    | true => simp [target,e]; ring
  have sec := secondMomentPairs R C legal covers
  have total := totalExcess R C legal covers
  simp only [Nat.cast_sum,Nat.cast_pow] at sec total
  simp only [cell,sum_add_distrib,sumHits]
  linarith

/-- Keep the integer part of the mean row total when bounding the second moment. -/
theorem rowVariance {k : ℕ} (R C : Fin k → Finset V) (b : ℕ) :
    (2*(b:ℝ)+1)*totalArea R C - 21*b*(b+1) ≤
      ∑ p, (∑ q, hits R C p q)^2 := by
  let row (p : V) := ∑ q, hits R C p q
  have localCost (p : V) : (2*(b:ℝ)+1)*row p - b*(b+1) ≤ (row p)^2 := by
    let n := ∑ q, coverCount R C p q
    have eq : (n:ℝ) = row p := by simp only [n,row,Nat.cast_sum,countHits]
    rcases le_or_gt n b with h|h
    · have lo : row p ≤ b := by rw [← eq]; exact_mod_cast h
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo)
        (sub_nonneg.mpr (show row p ≤ (b:ℝ)+1 by linarith))]
    · have hi : (b:ℝ)+1 ≤ row p := by rw [← eq]; exact_mod_cast h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
        (sub_nonneg.mpr (show (b:ℝ) ≤ row p by linarith))]
  have h := sum_le_sum (s := univ) (fun p _ => localCost p)
  simp only [row,sum_sub_distrib,← mul_sum,sumHits,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem shiftedMoment {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (a : ℝ) (b : ℕ) :
    20*a*totalArea R C ≤
      6084 * (3*(totalArea R C : ℝ) - 672 + 2*excessPairs R C)
      - 279*((2*(b:ℝ)+1)*totalArea R C - 21*b*(b+1)) + 14*a^2 := by
  have h := traceBound R C hk a
  have gram (p : V) : ∑ r, (product R C p r)^2 =
      6084 * (∑ q, (hits R C p q)^2) - 279 * (∑ q, hits R C p q)^2 :=
    rowGram (hits R C p)
  rw [diagonal R C legal covers] at h
  simp only [gram,sum_sub_distrib, ← mul_sum, totalSquare R C legal covers] at h
  linarith only [h,rowVariance R C b]

theorem fourteenExcess {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    2 ≤ excessPairs R C := by
  have h := shiftedMoment R C hk legal covers (1251/4) 21
  have strict : (1:ℝ) < excessPairs R C := by
    generalize (totalArea R C : ℝ) = A at h
    generalize (excessPairs R C : ℝ) = F at h ⊢
    norm_num at h
    linarith only [h]
  have : 1 < excessPairs R C := by exact_mod_cast strict
  omega

theorem fourteenProfile {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (totalArea R C ≤ 392 → 7 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 400 → 5 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 408 → 4 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 416 → 3 ≤ excessPairs R C) := by
  have a := shiftedMoment R C hk legal covers 280 18
  have b := shiftedMoment R C hk legal covers 291 19
  generalize totalArea R C = A at a b ⊢
  generalize excessPairs R C = F at a b ⊢
  norm_num at a b
  have first : (987070:ℝ) ≤ 2329 * A + 12168 * F := by linarith only [a]
  have second : (676494:ℝ) ≤ 1551 * A + 12168 * F := by linarith only [b]
  have f : 987070 ≤ 2329 * A + 12168 * F := by exact_mod_cast first
  have s : 676494 ≤ 1551 * A + 12168 * F := by exact_mod_cast second
  omega

/-- An unconditional alternative that needs no external area bound. -/
theorem fourteenMultiple {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (∃ p q, 4 ≤ coverCount R C p q) ∨
      2 ≤ (univ.filter (fun z : V × V => coverCount R C z.1 z.2 = 3)).card := by
  by_cases high : ∃ p q, 4 ≤ coverCount R C p q
  · exact Or.inl high
  push Not at high
  have cap (p q : V) : coverCount R C p q ≤ 3 := by have := high p q; omega
  have pairs := fourteenExcess R C hk legal covers
  rw [pairsWhenAtMostThree R C cap] at pairs
  exact Or.inr pairs

#print axioms shiftedMoment
#print axioms fourteenMultiple
#print axioms fourteenExcess
#print axioms fourteenProfile
end Checkpoint148
