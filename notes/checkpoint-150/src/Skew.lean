import ShiftedTrace

namespace Checkpoint150
open Checkpoint141 Checkpoint142.Concentration Checkpoint148 Finset
open scoped RealInnerProductSpace

/-- Penalize the skew part of the shifted trace even after orthogonal projection. -/
theorem skewTrace {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14) (a : ℝ) :
    2*a*(∑ p, product R C p p) +
      (∑ p, ∑ r, (product R C p r - product R C r p)^2) / 4 ≤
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
  let T (p r : V) := z r p + ∑ l, (a*x l r)*x l p
  have orth (i j : Fin d) : (∑ p, x i p * x j p) = if i = j then (1:ℝ) else 0 := by
    rw [← euclidDot]
    by_cases h : i = j
    · simp [h,on.norm_eq_one]
    · simp [h,on.2 h]
  have lower (r : V) : (∑ p, (T p r)^2) + (∑ l, (a * x l r)^2) =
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
    have orthT (i : Fin d) : ∑ p, x i p * T p r = 0 := by
      simp only [T,mul_add,sum_add_distrib,mul_sum]
      rw [← euclidDot,innerEq,sum_comm]
      have fact (l : Fin d) : ∑ p, x i p * (a*x l r*x l p) =
          a*x l r * (if i = l then (1:ℝ) else 0) := by
        rw [← orth i l,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      simp only [fact,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,neg_add_cancel]
    have pair (p : V) : (T p r)^2 + ∑ l, (a*x l r)*(x l p*T p r - x l p*z r p) =
        z r p * z r p + 2 * ∑ l, (a*x l r)*(x l p*T p r) := by
      simp only [← mul_assoc,mul_sub,sum_sub_distrib,← sum_mul,T]
      ring
    have s := sum_congr (s₁ := univ) rfl (fun p _ => pair p)
    simp only [sum_add_distrib,← mul_sum] at s
    have collapse (v : V → ℝ) : (∑ p, ∑ l, (a*x l r)*(x l p * v p)) =
        ∑ l, (a*x l r)*(∑ p, x l p * v p) := by rw [sum_comm]; simp only [mul_sum]
    have innerZ (l : Fin d) : ∑ p, x l p * z r p = -(a * x l r) := by
      rw [← euclidDot,innerEq]
    simp only [mul_sub,sum_sub_distrib] at s
    rw [collapse, collapse] at s
    simp only [orthT,innerZ,mul_zero,sum_const_zero,mul_neg,← sq,sum_neg_distrib] at s
    rw [← real_inner_self_eq_norm_sq,euclidDot] at normEq
    simp only [← sq] at normEq
    linarith only [s,normEq]
  have all := sum_congr (s₁ := univ) rfl (fun r _ => lower r)
  have ortho (l : Fin d) : ∑ r, (x l r)^2 = 1 := by
    simpa only [euclidDot,sq,on.norm_eq_one l,one_mul] using real_inner_self_eq_norm_sq (x l)
  have basisSum : (∑ r, ∑ l, (a*x l r)^2) = d*a^2 := by
    rw [sum_comm]
    simp only [mul_pow, ← mul_sum, ortho, mul_one, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_add_distrib,basisSum] at all
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum] at all
  have dim' : (7:ℝ) ≤ d := by exact_mod_cast dim
  have diff (p r : V) : T p r - T r p = product R C p r - product R C r p := by
    have eq : (∑ l, a*x l r*x l p) = ∑ l, a*x l p*x l r := sum_congr rfl fun l _ => by ring
    simp only [T,eq,z,vector_apply]
    simp only [eq_comm (a := p) (b := r)]
    ring
  have bound (p r : V) : (product R C p r - product R C r p)^2 ≤
      2*(T p r)^2 + 2*(T r p)^2 := by
    rw [← diff]
    nlinarith only [sq_nonneg (T p r + T r p)]
  have both := sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ) fun r _ => bound p r
  simp only [sum_add_distrib,← mul_sum] at both
  rw [sum_comm (f := fun p r => (T p r)^2)] at both
  rw [sum_comm (f := fun p r => (product R C p r)^2)]
  linarith only [all,both,mul_le_mul_of_nonneg_right dim' (sq_nonneg a)]
#print axioms skewTrace
end Checkpoint150
