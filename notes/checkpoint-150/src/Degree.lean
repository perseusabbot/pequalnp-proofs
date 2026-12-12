import Residue

namespace Checkpoint150
open Checkpoint141 Checkpoint142.Concentration Checkpoint148 Finset

theorem binaryGap (b : V → ℝ) (hb : ∀ i, (b i)^2 = b i) :
    (∑ i, ∑ j, (b i - b j)^2) = 2*(∑ i, b i)*(21-∑ i, b i) := by
  have h (i j : V) : (b i - b j)^2 = b i + b j - 2*b i*b j := by
    nlinarith only [hb i,hb j]
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← sum_mul]
  ring

theorem reversePair (b : ℤ) {k : ℕ} (R C : Fin k → Finset V) (p r : V) :
    100*((bit (offset b R C p) : ℝ) - bit (offset b R C r))^2 +
      (-52)*(((offset b R C p : ℝ) - bit (offset b R C p))+
          ((offset b R C r : ℝ) - bit (offset b R C r))) ≤
      (delta R C p r)^2 + 26*((cost (offset b R C p) : ℝ) + cost (offset b R C r)) := by
  let x := offset b R C p
  let y := offset b R C r
  let t := blocked R C p r - blocked R C r p
  let z := 10*(x-y)-39*t
  have eq : delta R C p r = (z:ℝ) := by
    simp only [delta,productOffset b,z,t,x,y,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    ring
  have h := skewCost (1-x) (1-y) (-t) (-z) (by unfold z;ring)
  rw [(mirror x).1,(mirror y).1,(mirror x).2,(mirror y).2] at h
  have rhs : 100*((bit x - bit y)^2) + (-52)*((x-bit x)+(y-bit y)) ≤
      z^2 + 26*(cost x+cost y) := by linarith only [h]
  rw [eq]
  exact_mod_cast rhs

theorem degreeGap (x : V → ℤ) (D : V → V → ℝ) (c : ℝ)
    (hD : ∀ i j, 100*((bit (x i) : ℝ) - bit (x j))^2 +
        c*(((x i : ℝ)-bit (x i))+((x j:ℝ)-bit (x j))) ≤
      (D i j)^2 + 26*((cost (x i) : ℝ) + cost (x j))) :
    let n := ∑ i, (bit (x i) : ℝ)
    let E := ∑ i, (x i : ℝ)
    let Q := ∑ i, (cost (x i) : ℝ)
    200*n*(21-n) + 42*c*(E-n) ≤ (∑ i, ∑ j, (D i j)^2) + 1092*Q := by
  have point (i : V) : (bit (x i) : ℝ)^2 = bit (x i) := by
    exact_mod_cast (localBounds (x i)).2.2.2.2
  have b := binaryGap (fun i => (bit (x i) : ℝ)) point
  have skew := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hD i j
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,b,sum_sub_distrib] at skew
  dsimp only
  linarith only [skew]

def budget (a b A F : ℤ) :=
  6084 * (3*A - 672 + 2*F) - 279*((2*b+1)*A-21*b*(b+1)) - 20*a*A + 14*a^2

theorem appliedSkew {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (a b : ℤ) :
    let Q := ∑ i, (cost (offset b R C i):ℝ)
    279*Q + (∑ i, ∑ j, (delta R C i j)^2)/4 ≤
      (budget a b (totalArea R C) (excessPairs R C) : ℝ) := by
  have h := skewTrace R C hk a
  have gram (p : V) : ∑ r, (product R C p r)^2 =
      6084 * (∑ q, (hits R C p q)^2) - 279 * (∑ q, hits R C p q)^2 :=
    rowGram (hits R C p)
  have row (p : V) : (∑ q, hits R C p q)^2 =
      (cost (offset b R C p):ℝ) + (2*(b:ℝ)+1)*(∑ q, hits R C p q) - 1*b*(b+1) := by
    simp only [cost, Int.cast_mul,Int.cast_sub,Int.cast_one,offsetSum]
    ring
  rw [diagonal R C legal covers] at h
  simp only [gram,row,sum_sub_distrib,sum_add_distrib, ← mul_sum,
    totalSquare R C legal covers,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,sumHits] at h
  simp only [delta,budget,Int.cast_sub,Int.cast_ofNat,Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_one]
  linarith only [h]

/-- All geometry is now reduced to a single threshold count n and a variance Q. -/
theorem necessary {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (a b : ℤ) :
    let E := (totalArea R C : ℤ) - 21*b
    let U := budget a b (totalArea R C) (excessPairs R C)
    ∃ n Q : ℤ, 0 ≤ n ∧ n ≤ 21 ∧ 0 ≤ Q ∧
      4*E-6*n ≤ Q ∧ 6*n-4*E-42 ≤ Q ∧ 2*(E-n) ≤ Q ∧ 2*(n-E) ≤ Q ∧
      279*Q ≤ U ∧ 50*n*(21-n) + 546*(E-n) + 6*Q ≤ U ∧
        50*n*(21-n) + 546*(n-E) + 6*Q ≤ U := by
  let x := offset b R C
  have E : (∑ i, x i) = (totalArea R C : ℤ) - 21*b := by
    have v : (∑ i, (x i : ℝ)) = (totalArea R C : ℝ) - 21*b := by
      simp only [x,offsetSum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat,sumHits]
    exact_mod_cast v
  have f (i : V) : 6*bit (x i)-4*x i-2 ≤ cost (x i) ∧
      2*bit (x i) - 2*x i ≤ cost (x i) := by
    have h := localBounds (1-x i)
    rw [(mirror (x i)).1,(mirror (x i)).2] at h
    omega
  have t := appliedSkew R C hk legal covers a b
  have plus := degreeGap x (delta R C) 52 (pairCost b R C)
  have minus := degreeGap x (delta R C) (-52) (reversePair b R C)
  have pos : 0 ≤ (∑ i, ∑ j, (delta R C i j)^2) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  dsimp only at t plus minus ⊢
  refine ⟨∑ i, bit (x i),∑ i, cost (x i),sum_nonneg (fun i _ => (localBounds _).2.2.1),
    ?_,sum_nonneg (fun i _ => costNonneg _),?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using
      sum_le_sum (s := univ) (fun i _ => (localBounds (x i)).2.2.2.1)
  · simpa only [sum_sub_distrib,← mul_sum,E] using
      sum_le_sum (s := univ) (fun i _ => (localBounds (x i)).1)
  · have g := sum_le_sum (s := univ) (fun i _ => (f i).1)
    simp only [sum_sub_distrib,← mul_sum,E,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at g
    linarith only [g]
  · rw [mul_sub]
    simpa only [sum_sub_distrib,← mul_sum,E] using
      sum_le_sum (s := univ) (fun i _ => (localBounds (x i)).2.1)
  · rw [mul_sub]
    simpa only [sum_sub_distrib,← mul_sum,E] using
      sum_le_sum (s := univ) (fun i _ => (f i).2)
  · have v : 279*(∑ i,(cost (x i):ℝ)) ≤
        (budget a b (totalArea R C) (excessPairs R C) : ℝ) := by linarith only [t,pos]
    exact_mod_cast v
  · rw [← E]
    have v : 50*(∑ i,(bit (x i):ℝ))*(21-∑ i,(bit (x i):ℝ)) +
        546*((∑ i,(x i : ℝ))-∑ i,(bit (x i):ℝ)) + 6*(∑ i,(cost (x i):ℝ)) ≤
        (budget a b (totalArea R C) (excessPairs R C) : ℝ) := by linarith only [t,plus]
    exact_mod_cast v
  · rw [← E]
    have v : 50*(∑ i,(bit (x i):ℝ))*(21-∑ i,(bit (x i):ℝ)) +
        546*((∑ i,(bit (x i):ℝ))-∑ i,(x i:ℝ)) + 6*(∑ i,(cost (x i):ℝ)) ≤
        (budget a b (totalArea R C) (excessPairs R C) : ℝ) := by linarith only [t,minus]
    exact_mod_cast v

#print axioms degreeGap
#print axioms appliedSkew
#print axioms necessary
end Checkpoint150
