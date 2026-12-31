import Std
namespace Graham.Boxes
set_option maxHeartbeats 8000000
-- Representative order 01 02 04 03 12 06 24 05 07 14 16 25 27 34 36.
def masks : List Nat := [27,645,102,1313,6530,8460,3092,26114,10305,20485]
def safe (w : Nat) := masks.all fun m => (w &&& m) != m && (w &&& m) != 0
def count (k : Nat) := ((List.range 256).filter fun i => safe (128*i + k)).length
theorem left : [count 100,count 108,count 116,count 124] = [0,161,161,113] := by decide +kernel
theorem right : [count 30,count 62,count 94,count 126] = [24,72,72,0] := by decide +kernel
theorem budget (x y : Nat)
    (hx : x = 0 ∨ x = 161 ∨ x = 113) (hy : y = 24 ∨ y = 72 ∨ y = 0) :
    x*y ≤ 11592 := by
  exact Nat.mul_le_mul (by omega : x ≤ 161) (by omega : y ≤ 72)
#print axioms left
#print axioms right
#print axioms budget
end Graham.Boxes
