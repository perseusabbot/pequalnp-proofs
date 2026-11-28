import RankBound
import Mathlib.Data.Nat.Choose.Cast

namespace Checkpoint142.Concentration

open Checkpoint141 Finset
open scoped RealInnerProductSpace

/-- Squared length after applying the signed board matrix to a row of excess counts. -/
theorem weightedGram (u : V → ℝ) :
    (∑ r : V, (∑ q : V, u q * (direction r q : ℝ)) ^ 2) = 36 * ∑ q : V, (u q)^2 := by
  have gram (q t : V) : (∑ r : V, (direction r q : ℝ) * (direction r t : ℝ)) =
      (if q = t then (36 : ℝ) else 0) := by exact_mod_cast boardGram q t
  calc
    _ = ∑ r : V, ∑ q : V, ∑ t : V, (u q * u t) * ((direction r q : ℝ) * direction r t) := by
      simp only [sq,sum_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ q : V, ∑ t : V, (u q * u t) * (∑ r : V, (direction r q : ℝ) * direction r t) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset V)) (t := univ)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [gram]; simp [mul_ite, ← sum_mul, sq, mul_comm]

/-- Bessel's inequality applied once to a whole row of excess counts. -/
theorem rowCost {d : ℕ} (x : Fin d → Space) (on : Orthonormal ℝ x)
    (p : V) (u : V → ℝ) (a : ℝ) :
    -4*a*(∑ l, x l p * (∑ q, u q * score (x l) q)) ≤
      36*(∑ q, (u q)^2) - 2*a*(∑ q, u q * (direction p q : ℝ)) + a^2 := by
  classical
  let v (r : V) := ∑ q, u q * (direction r q : ℝ)
  let z := vector fun r => v r - (if r=p then a else 0)
  have vz : ‖z‖ ^ 2 = 36*(∑ q, (u q)^2) - 2*a*v p + a^2 := by
    rw [← real_inner_self_eq_norm_sq,euclidDot]
    have split (r : V) : z r * z r = (v r)^2 + (if r=p then a^2 - 2*a*v p else 0) := by
      by_cases eq : r=p <;> simp [z,vector_apply,eq] <;> ring
    simp only [split,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [show (∑ r, (v r)^2) = _ from weightedGram u]
    ring
  let proj (l : Fin d) := ∑ q, u q * score (x l) q
  have cv (l : Fin d) : (∑ r, x l r * v r) = proj l := by
    simp only [v,proj,score,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have coeff (l : Fin d) : inner ℝ (x l) z = proj l - a * x l p := by
    simp only [euclidDot,z,vector_apply,mul_sub,sum_sub_distrib,cv,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true]
    ring
  have bound := on.sum_inner_products_le (s := univ) z
  simp only [coeff,Real.norm_eq_abs,sq_abs,vz] at bound
  have entry (l : Fin d) : (-4*a) * (x l p * proj l) ≤ (proj l - a * x l p)^2 := by
    nlinarith only [sq_nonneg (proj l + a*x l p)]
  have total := sum_le_sum (s := univ) (fun l _ => entry l)
  rw [← mul_sum] at total
  exact total.trans bound


def coverCount {k : ℕ} (R C : Fin k → Finset V) (p q : V) : ℕ :=
  (univ.filter (fun h => p ∈ R h ∧ q ∈ C h)).card

/-- Every incidence after the first at a covered cell. -/
def excess {k : ℕ} (R C : Fin k → Finset V) (p q : V) : ℕ :=
  coverCount R C p q - 1

theorem countHits {k : ℕ} (R C : Fin k → Finset V) (p q : V) :
    (coverCount R C p q : ℝ) = hits R C p q := by
  classical
  rw [coverCount,← sum_boole]
  unfold hits
  apply sum_congr rfl
  intro h _
  by_cases hr : p ∈ R h <;> by_cases hc : q ∈ C h <;> simp [flag,hr,hc]

theorem castExcess {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) (p q : V) :
    (excess R C p q : ℝ) = hits R C p q - (target p q : ℝ) := by
  have h := hitProperties R C legal covers p q
  cases e : zeroEntry p q with
  | false =>
    have hz : coverCount R C p q = 0 := by
      have ht := h.2 e
      rw [← countHits] at ht
      simpa [target,e] using ht
    simp [excess,hz,h.2 e]
  | true =>
    obtain ⟨i,hr,hc⟩ := covers p q e
    have one : 1 ≤ coverCount R C p q := Finset.card_pos.mpr ⟨i,by simp [hr,hc]⟩
    simp [excess,Nat.cast_sub one,countHits,target,e]

private theorem rowRoot {d : ℕ} (x : Fin d → Space) (on : Orthonormal ℝ x)
    (p : V) (u : V → ℝ) :
    -2*(∑ l, x l p * (∑ q, u q * score (x l) q)) + (∑ q, u q * (direction p q : ℝ)) ≤
      6*Real.sqrt (∑ q, (u q)^2) := by
  by_cases null : ∀ q, u q = 0
  · simp [null]
  push Not at null
  obtain ⟨q,hq⟩ := null
  let rad := Real.sqrt (∑ i, (u i)^2)
  have pos : 0 < ∑ i, (u i)^2 :=
    (sq_pos_of_ne_zero hq).trans_le (single_le_sum
      (s := univ) (fun i _ => sq_nonneg (u i)) (mem_univ q))
  have radpos : 0 < rad := Real.sqrt_pos.mpr pos
  have hs : rad^2 = ∑ i, (u i)^2 := Real.sq_sqrt pos.le
  have h := rowCost x on p u (6*rad)
  apply (mul_le_mul_iff_of_pos_left radpos).mp
  change rad * _ ≤ rad * (6*rad)
  nlinarith only [h,hs]

/-- A separate Euclidean length for each row of excess multiplicities. -/
theorem rowOverlap {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (totalArea R C : ℝ)-336 + 24*(21-(k:ℝ)) ≤
      6 * ∑ p : V, Real.sqrt ((∑ q : V, (excess R C p q)^2 : ℕ):ℝ) := by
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
  have mass (p q : V) : D p q * (direction p q : ℝ) = D p q := by
    cases e : zeroEntry p q with
    | false =>
      have hz : D p q = 0 := (hitProperties R C legal covers p q).2 e
      simp [hz]
    | true => simp [direction,target,e]
  have regroup (p : V) : (∑ l, x l p * ∑ q, D p q * score (x l) q) =
      ∑ q, D p q * term p q := by
    simp only [term,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have lower := sum_le_sum (s := univ) (fun p _ => rowRoot x on p (D p))
  simp only [regroup,mass,sum_add_distrib,← mul_sum] at lower
  have totalM : (∑ p : V, ∑ q : V, (target p q : ℝ)) = 336 := by exact_mod_cast boardTotal
  have totalD : (∑ p, ∑ q, D p q) = (totalArea R C : ℝ) - 336 := by
    simp only [D,sum_sub_distrib,sumHits,totalM]
  rw [totalD] at lower
  have dim' : (21 : ℝ) ≤ k + d := by exact_mod_cast dim
  simp only [Nat.cast_sum,Nat.cast_pow,castExcess R C legal covers]
  linarith only [lower,upper,dim']

/-- Excess mass and its second moment force a lower bound on the number of rectangles.
The parameter allows optimizing the inequality for any specified area budget. -/
theorem overlapMoment {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (a : ℝ) (ha : 0 ≤ a) :
    2*a*((totalArea R C : ℝ)-336 + 24*(21-(k:ℝ))) ≤
      36*((∑ p : V, ∑ q : V, (excess R C p q)^2 : ℕ):ℝ) + 21*a^2 := by
  let energy (p : V) := ((∑ q : V, (excess R C p q)^2 : ℕ):ℝ)
  have sharp := rowOverlap R C legal covers
  have term (p : V) : 2*a*(6*Real.sqrt (energy p)) ≤ 36 * energy p + a^2 := by
    have nn : 0 ≤ energy p := Nat.cast_nonneg _
    nlinarith only [sq_nonneg (6 * Real.sqrt (energy p) - a),Real.sq_sqrt nn]
  have upper := sum_le_sum (s := univ) (fun p _ => term p)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at upper
  have h := mul_le_mul_of_nonneg_left sharp (by positivity : 0 ≤ 2*a)
  change 2*a*(6*∑ p, Real.sqrt (energy p)) ≤ 36*(∑ p, energy p) + 21*a^2 at upper
  have castTotal : (∑ p, energy p) = ((∑ p : V, ∑ q : V, (excess R C p q)^2 : ℕ):ℝ) := by
    simp only [energy,Nat.cast_sum]
  rw [castTotal] at upper
  exact h.trans upper

/-- Count pairs of incidences left over after the first hit at each covered cell. -/
def excessPairs {k : ℕ} (R C : Fin k → Finset V) : ℕ :=
  ∑ p : V, ∑ q : V, (excess R C p q).choose 2

theorem totalExcess {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    ((∑ p : V, ∑ q : V, excess R C p q : ℕ):ℝ) = (totalArea R C : ℝ) - 336 := by
  have totalM : (∑ p : V, ∑ q : V, (target p q : ℝ)) = 336 := by exact_mod_cast boardTotal
  simp only [Nat.cast_sum,castExcess R C legal covers,sum_sub_distrib,sumHits,totalM]

theorem secondMomentPairs {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    ((∑ p : V, ∑ q : V, (excess R C p q)^2 : ℕ):ℝ) =
      (totalArea R C : ℝ) - 336 + 2 * excessPairs R C := by
  have expand (n : ℕ) : (n:ℝ)^2 = n + 2*(n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    ring
  rw [← totalExcess R C legal covers]
  simp only [Nat.cast_sum,Nat.cast_pow,expand,sum_add_distrib,← mul_sum,excessPairs]

/-- The count of rectangles and the number of pairs of excess hits obey a uniform inequality. -/
theorem pairRank {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    315 ≤ 2 * excessPairs R C + 24*k := by
  have h := overlapMoment R C legal covers 18 (by norm_num)
  rw [secondMomentPairs R C legal covers] at h
  have ht : (315:ℝ) ≤ 2 * excessPairs R C + 24*k := by linarith
  exact_mod_cast ht

/-- Any cover of size fourteen needs area at least 420 when no cell is covered three times. -/
theorem pairArea {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    1092 ≤ totalArea R C + 6 * excessPairs R C + 48*k := by
  have h := overlapMoment R C legal covers 12 (by norm_num)
  rw [secondMomentPairs R C legal covers] at h
  have ht : (1092:ℝ) ≤ totalArea R C + 6 * excessPairs R C + 48*k := by linarith
  exact_mod_cast ht

/-- A row with no excess incidence costs another twelve units in the area tradeoff. -/
theorem emptyRowPairArea {k : ℕ} (R C : Fin k → Finset V) (r : V)
    (empty : ∀ q, excess R C r q = 0)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    1104 ≤ totalArea R C + 6 * excessPairs R C + 48*k := by
  let energy (p : V) := ((∑ q : V, (excess R C p q)^2 : ℕ):ℝ)
  have term (p : V) : 144 * Real.sqrt (energy p) ≤
      36 * energy p + 144 - (if p=r then 144 else 0) := by
    by_cases eq : p=r
    · subst p
      have zero : energy r = 0 := by
        simp only [energy,empty,zero_pow (by decide : 2 ≠ 0),sum_const_zero,Nat.cast_zero]
      rw [zero,Real.sqrt_zero]
      simp only [ite_true]
      norm_num
    · simp only [eq,ite_false,sub_zero]
      have nn : 0 ≤ energy p := Nat.cast_nonneg _
      nlinarith only [sq_nonneg (6*Real.sqrt (energy p)-12), Real.sq_sqrt nn]
  have allRows := sum_le_sum (s := univ) (fun p _ => term p)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,sum_ite_eq',mem_univ,ite_true] at allRows
  have castTotal : (∑ p, energy p) = ((∑ p : V, ∑ q : V, (excess R C p q)^2 : ℕ):ℝ) := by
    simp only [energy,Nat.cast_sum]
  rw [castTotal,secondMomentPairs R C legal covers] at allRows
  have sharp := rowOverlap R C legal covers
  change _ ≤ 6 * ∑ p, Real.sqrt (energy p) at sharp
  have ht : (1104:ℝ) ≤ totalArea R C + 6 * excessPairs R C + 48*k := by linarith
  exact_mod_cast ht

/-- In the three-maximum area budget, two or fewer excess pairs require a repeated hit
in every row. -/
theorem fourteenEveryRow {k : ℕ} (R C : Fin k → Finset V) (size : k ≤ 14)
    (area : totalArea R C ≤ 416) (pairs : excessPairs R C ≤ 2)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    ∀ p : V, ∃ q : V, 2 ≤ coverCount R C p q := by
  intro p
  by_contra! single
  have empty (q : V) : excess R C p q = 0 := by
    unfold excess
    have := single q
    omega
  have := emptyRowPairArea R C p empty legal covers
  omega

/-- A tradeoff for the areas met by fourteen rectangles with at most three maxima. -/
theorem pairTradeoff {k : ℕ} (R C : Fin k → Finset V)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    13251 ≤ 14*totalArea R C + 72*excessPairs R C + 528*k := by
  have h := overlapMoment R C legal covers 11 (by norm_num)
  rw [secondMomentPairs R C legal covers] at h
  have ht : (13251:ℝ) ≤ 14*totalArea R C + 72*excessPairs R C + 528*k := by linarith
  exact_mod_cast ht

/-- Area bounds for zero, one, two or three 36-cell rectangles among fourteen;
the ordinary rectangles each have area at most 28. -/
theorem fourteenProfile {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (totalArea R C ≤ 392 → 6 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 400 → 4 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 408 → 3 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 416 → 1 ≤ excessPairs R C) := by
  have := pairTradeoff R C legal covers
  omega

/-- With the area budget of two maximum rectangles and eleven of area at most 28,
a thirteen-rectangle cover would need fifteen pairs of excess hits. -/
theorem twoMaximumPairs {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 13)
    (ha : totalArea R C ≤ 380)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    15 ≤ excessPairs R C := by
  have := pairTradeoff R C legal covers
  omega

/-- If every cell is hit at most three times, each pair is exactly one triply hit cell. -/
theorem pairsWhenAtMostThree {k : ℕ} (R C : Fin k → Finset V)
    (cap : ∀ p q, coverCount R C p q ≤ 3) :
    excessPairs R C =
      (univ.filter (fun z : V × V => coverCount R C z.1 z.2 = 3)).card := by
  have cell (p q : V) : (excess R C p q).choose 2 =
      if coverCount R C p q = 3 then 1 else 0 := by
    have h := cap p q
    unfold excess
    generalize coverCount R C p q = m at *
    interval_cases m <;> decide
  calc
    _ = ∑ z : V × V, (if coverCount R C z.1 z.2 = 3 then (1:ℕ) else 0) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => cell p q
    _ = _ := by simp

theorem tripleOfPositivePairs {k : ℕ} (R C : Fin k → Finset V)
    (positive : 0 < excessPairs R C) :
    ∃ p q : V, 3 ≤ coverCount R C p q := by
  by_contra! small
  have none (p q : V) : (excess R C p q).choose 2 = 0 := by
    apply Nat.choose_eq_zero_of_lt
    have := small p q
    unfold excess
    omega
  simp [excessPairs,none] at positive

theorem thirteenTriple {k : ℕ} (R C : Fin k → Finset V) (size : k ≤ 13)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    ∃ p q : V, 3 ≤ coverCount R C p q := by
  have h := pairRank R C legal covers
  exact tripleOfPositivePairs R C (by omega)

theorem fourteenTriple {k : ℕ} (R C : Fin k → Finset V) (size : k ≤ 14)
    (ha : totalArea R C < 420)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    ∃ p q : V, 3 ≤ coverCount R C p q := by
  have h := pairArea R C legal covers
  exact tripleOfPositivePairs R C (by omega)

/-- Use the posted list representation directly. Multiplicities count list positions. -/
theorem listFourteenTriple (L : List Box) (size : L.length ≤ 14)
    (area : (L.map (fun b => b.1.card * b.2.card)).sum < 420)
    (legal : ∀ b ∈ L, ∀ p ∈ b.1, ∀ q ∈ b.2, (incidence.getD p.val 0).testBit q.val = false)
    (covers : ∀ p q : V, (incidence.getD p.val 0).testBit q.val = false →
      ∃ b ∈ L, p ∈ b.1 ∧ q ∈ b.2) :
    ∃ p q : V, 3 ≤ L.countP (fun b => decide (p ∈ b.1 ∧ q ∈ b.2)) := by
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
  have sumGet (f : Box → Nat) : (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
    have m := congrArg (List.map f) (List.ofFn_get L)
    rw [List.map_ofFn] at m
    simpa only [List.sum_ofFn,Function.comp_apply] using congrArg List.sum m
  have small : totalArea R C < 420 := by
    calc
      totalArea R C = _ := sumGet (fun b => b.1.card * b.2.card)
      _ < 420 := area
  obtain ⟨p,q,h⟩ := fourteenTriple R C size small hl hc
  refine ⟨p,q,?_⟩
  let f := fun b : Box => if p ∈ b.1 ∧ q ∈ b.2 then 1 else 0
  have count (S : List Box) : (S.map f).sum = S.countP (fun b => decide (p ∈ b.1 ∧ q ∈ b.2)) := by
    induction S with
    | nil => rfl
    | cons b tail ih =>
      by_cases touch : p ∈ b.1 ∧ q ∈ b.2 <;> simp [f,touch,ih,Nat.add_comm]
  rw [← count L,← sumGet f]
  simpa [f,R,C,coverCount] using h

#print axioms rowOverlap
#print axioms fourteenEveryRow
#print axioms pairsWhenAtMostThree
#print axioms fourteenProfile
#print axioms listFourteenTriple
#print axioms overlapMoment
#print axioms twoMaximumPairs
#print axioms thirteenTriple
#print axioms fourteenTriple
end Checkpoint142.Concentration
