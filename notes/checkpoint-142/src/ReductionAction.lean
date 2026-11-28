import PEqualNP.Outside.L_meta_9338

namespace Checkpoint142.Reduction
open Finset PEqualNP.Outside.L_meta_9338

abbrev Sym := Fin 10
def reflect (b : Box) : Box :=
  (b.2.image (fun x => -x),b.1.image (fun x => -x))

def flipped : Array H := #[120,84,14,57,8,111,140,78,4,77,142,161,51,167,2,88,118,50,100,115,32,79,116,119,121,141,60,82,138,154,69,155,20,52,81,80,83,85,40,99,38,104,96,55,48,97,109,94,44,110,17,12,33,54,53,43,56,3,130,147,26,68,124,133,72,65,70,139,61,30,66,76,64,136,151,153,71,9,7,21,35,34,27,36,1,37,91,163,15,160,144,86,159,164,47,105,42,45,98,39,18,145,143,146,41,95,106,108,107,46,49,5,123,131,128,19,22,132,16,23,0,24,156,112,62,166,126,165,114,162,58,113,117,63,148,137,73,135,28,67,6,25,10,102,90,101,103,59,134,150,149,74,152,75,29,31,122,158,157,92,89,11,129,87,93,127,125,13]
def labelAt (g : Sym) (h : H) : H :=
  if g.val < 9 then act (Fin.ofNat 9 g.val) h else flipped[h.val]!
def travel (w : List Sym) (h : H) := w.foldl (fun x g => labelAt g x) h

/-- The extra marked boxes count separately from the exceptional companions. -/
def Possible (n : Nat) (S : List H) (B : List Box) := ∃ T : Finset Box, T.card ≤ n ∧ family T ∧
  (∀ b ∈ T, ∀ h : H, ¬fits b (oval h)) ∧ (∀ p q, bit p q = false →
    (∃ h ∈ S, hit (oval h) p q) ∨ (∃ e ∈ B, hit e p q) ∨ ∃ b ∈ T, hit b p q)

def boxAt (g : Sym) (b : Box) : Box :=
  if g.val < 9 then moved (Fin.ofNat 9 g.val) b else reflect b

def travelBox (w : List Sym) (b : Box) := w.foldl (fun x g => boxAt g x) b

end Checkpoint142.Reduction
