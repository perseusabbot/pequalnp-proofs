import SevenRule

namespace Checkpoint144.Packed
open PEqualNP.Outside.L_meta_9338

abbrev radix : Nat := 4294967296
abbrev half : Nat := 2147483648

def packed (f : H → Nat) : Nat := encode radix 168 (fun i => f (Fin.ofNat 168 i))
def ones : Nat := encode radix 168 (fun _ => 1)
def flags : Nat := ones * half

/-- The top bit of each 32-bit digit marks loads greater than or equal to the threshold. -/
def atLeast (row cut : Nat) := (row + ones * (half-cut)) &&& flags

private theorem constantWord (n a : Nat) :
    encode radix n (fun _ => a) = encode radix n (fun _ => 1) * a := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode,ih,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

private theorem flagBits : ∀ h : H, flags.testBit (32*h.val+31) = true := by decide +kernel

private theorem bitDigit (x : Nat) (h : H) :
    (component radix h.val x).testBit 31 = x.testBit (32*h.val+31) := by
  change ((x / (2^32)^h.val) % 2^32).testBit 31 = _
  rw [←pow_mul,←Nat.shiftRight_eq_div_pow]
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show decide (31<32) = true from rfl,Bool.true_and]

theorem bitAtLeast {f : H → Nat} {row cut : Nat} (encoded : row = packed f)
    (small : ∀ h, f h < half) (bound : cut ≤ half) (h : H) :
    (atLeast row cut).testBit (32*h.val+31) = decide (cut ≤ f h) := by
  have digit := readDigit radix 168 (fun j => f (Fin.ofNat 168 j) + (half-cut))
    (fun j _ => by have := small (Fin.ofNat 168 j); dsimp [half,radix] at *; omega) h.isLt
  rw [encodeAdd,constantWord] at digit
  change component radix h.val (packed f + ones * (half-cut)) = _ at digit
  simp only [Fin.ofNat_val_eq_self] at digit
  rw [←encoded] at digit
  rw [atLeast,Nat.testBit_and,flagBits,Bool.and_true,←bitDigit,digit,Nat.testBit_eq_decide_div_mod_eq]
  have fs := small h
  have iff : ((f h + (half-cut)) / 2147483648 % 2 = 1) ↔ cut ≤ f h := by
    dsimp [half] at *
    omega
  exact decide_eq_decide.mpr iff

/-- Every load in the inclusive parent interval must satisfy the child upper bound. -/
def intervalCheck (parent child low high cap : Nat) : Bool :=
  let both := atLeast child (cap+1) &&& atLeast parent low
  (both &&& atLeast parent (high+1)) == both

theorem intervalSound {p c : H → Nat} {pr cr lo hi u : Nat}
    (ep : pr = packed p) (ec : cr = packed c)
    (sp : ∀ h, p h < half) (sc : ∀ h, c h < half)
    (bl : lo ≤ half) (bh : hi < half) (bu : u < half)
    (test : intervalCheck pr cr lo hi u = true) (h : H) (low : lo ≤ p h) (high : p h ≤ hi) :
    c h ≤ u := by
  by_contra! fail
  have hc := bitAtLeast ec sc (cut := u+1) (by omega) h
  have hl := bitAtLeast ep sp bl h
  have hh := bitAtLeast ep sp (cut := hi+1) (by omega) h
  have te := congrArg (fun n : Nat => n.testBit (32*h.val+31)) (beq_iff_eq.mp test)
  have first : u+1 ≤ c h := by omega
  have last : ¬ hi+1 ≤ p h := by omega
  simp only [Nat.testBit_and,hc,hl,hh,first,low,last,decide_true,decide_false] at te
  contradiction

#print axioms bitAtLeast
#print axioms intervalSound
end Checkpoint144.Packed
