import Degree

namespace Checkpoint150
open Checkpoint141 Checkpoint142.Concentration Checkpoint148 Finset

def slope (a b : ℤ) := 3*6084 - 279*(2*b+1) - 20*a

def floorQ (E n : ℤ) :=
  max 0 (max (4*E-6*n) (max (6*n-4*E-42) (max (2*(E-n)) (2*(n-E)))))

def lower (E n : ℤ) :=
  50*n*(21-n) + 546*max (E-n) (n-E) + 6*floorQ E n

/-- Only 22 possible threshold counts are needed for a given cap. -/
def test (a b B f : ℤ) : Bool := decide (570 ≤ slope a b ∧
  ∀ i : Fin 22, budget a b B f < lower (B-21*b) i.val ∨
    (1116 ≤ slope a b ∧ budget a b B f < 279*floorQ (B-21*b) i.val))

set_option maxHeartbeats 1000000 in
theorem threshold {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (a b : ℤ) (B f : ℕ) (ok : test a b B f = true) (cap : totalArea R C ≤ B) :
    f+1 ≤ excessPairs R C := by
  by_contra! hf
  obtain ⟨sl,tests⟩ := of_decide_eq_true ok
  obtain ⟨n,Q,lo,hi,pos,ql,qr,qs,qt,energy,plus,minus⟩ := necessary R C hk legal covers a b
  let i : Fin 22 := ⟨n.toNat,by omega⟩
  have hn : (i.val:ℤ) = n := by dsimp only [i]; omega
  have check := tests i
  rw [hn] at check
  let A : ℤ := totalArea R C
  let F : ℤ := excessPairs R C
  have hA : A ≤ B := by unfold A; exact_mod_cast cap
  have hF : F ≤ f := by unfold F; exact_mod_cast (show excessPairs R C ≤ f by omega)
  have qcap : floorQ (B-21*b) n ≤ Q + 4*(B-A) := by unfold floorQ; omega
  have diff : budget a b A F + slope a b * (B-A) ≤ budget a b B f := by
    unfold budget slope
    linarith only [hF]
  rcases check with h|⟨s,h⟩
  · have update := mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr hA)
    have proj : lower (B-21*b) n ≤ budget a b A F + 570*(B-A) := by
      unfold lower
      rcases le_total ((B:ℤ)-21*b-n) (n-(B-21*b)) with c|c
      · rw [max_eq_right c]
        linarith only [hA,qcap,minus]
      · rw [max_eq_left c]
        linarith only [hA,qcap,plus]
    linarith only [h,proj,diff,update]
  · have update := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr hA)
    linarith only [h,qcap,diff,update,energy]

set_option maxHeartbeats 0 in
theorem fourteenThresholds {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h) :
    (totalArea R C ≤ 429 → 3 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 415 → 4 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 408 → 5 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 398 → 6 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 394 → 7 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 389 → 8 ≤ excessPairs R C) ∧
    (totalArea R C ≤ 384 → 9 ≤ excessPairs R C) := by
  have use := threshold R C hk legal covers
  exact ⟨use 306 20 429 2 (by decide +kernel),
    use 296 19 415 3 (by decide +kernel),
    use 291 19 408 4 (by decide +kernel),
    use 284 18 398 5 (by decide +kernel),
    use 281 18 394 6 (by decide +kernel),
    use 278 18 389 7 (by decide +kernel),
    use 274 18 384 8 (by decide +kernel)⟩

theorem fiveTriples {k : ℕ} (R C : Fin k → Finset V) (hk : k ≤ 14)
    (legal : ∀ h p q, p ∈ R h → q ∈ C h → zeroEntry p q = true)
    (covers : ∀ p q, zeroEntry p q = true → ∃ h, p ∈ R h ∧ q ∈ C h)
    (area : totalArea R C ≤ 408) (cap : ∀ p q, coverCount R C p q ≤ 3) :
    5 ≤ (univ.filter (fun z : V × V => coverCount R C z.1 z.2 = 3)).card := by
  have h := (fourteenThresholds R C hk legal covers).2.2.1 area
  rw [pairsWhenAtMostThree R C cap] at h
  exact h

#print axioms threshold
#print axioms fourteenThresholds
#print axioms fiveTriples
end Checkpoint150
