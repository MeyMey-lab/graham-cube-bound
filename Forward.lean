import Std

/-!
# Averaging the forward extension
For each context and each label, the input array records the number of
successful positions. Empty classes have count zero. The pair count is
ordered and excludes the diagonal. No independence assumption is used.
-/
namespace Graham.Forward
set_option maxHeartbeats 1000000

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def pairs (x : Nat) := x * (x-1)

theorem diagonal (x : Nat) : x*x = pairs x + x := by
  cases x with
  | zero => rfl
  | succ x => simp [pairs, Nat.mul_succ]

theorem square (x y : Nat) : 2*x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.le.intro (show 2*x*(x+d)+d*d = x*x+(x+d)*(x+d) by grind)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.le.intro (show 2*(y+d)*y+d*d = (y+d)*(y+d)+y*y by grind)

theorem oneRow (f : Nat → Nat) (l y : Nat) :
    2*y*total f l ≤ l*(y*y) + total (fun i => f i * f i) l := by
  induction l with
  | zero => simp [total]
  | succ l ih =>
    have row := Nat.add_le_add ih (square y (f l))
    rw [total, total, Nat.mul_add, Nat.succ_mul l]
    omega

theorem cs (f : Nat → Nat) (k : Nat) :
    total f k * total f k ≤ k * total (fun i => f i * f i) k := by
  let g := fun i => f i * f i
  have many (l : Nat) :
      2 * total f l * total f k ≤ k * total g l + l * total g k := by
    induction l with
    | zero => simp [total]
    | succ l ih =>
      have h : 2*f l*total f k ≤ k * g l + total g k := oneRow f k (f l)
      rw [total.eq_2 f l, total.eq_2 g l, Nat.mul_add, Nat.add_mul,
          Nat.mul_add k, Nat.succ_mul l]
      omega
  have h := many k
  rw [Nat.mul_assoc] at h
  change total f k * total f k ≤ k * total g k
  omega

theorem countPairs (f : Nat → Nat) (k : Nat) :
    total (fun i => f i * f i) k =
    total (fun i => pairs (f i)) k + total f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, total, total, diagonal, ih]
    omega

/-- The entries f(0), ..., f(tm-1) are the counts in the labelled
    classes. The sum of f(i)(f(i)-1) counts all ordered distinct pairs. -/
theorem forward (t n m d : Nat) (f : Nat → Nat)
    (density : t*n ≤ d * total f (t*m)) (size : 2*m*d ≤ n) :
    t*n*(n-1) ≤ 2*m*d^2 * total (fun i => pairs (f i)) (t*m) := by
  by_cases ht : t = 0
  · simp [ht]
  let s := total f (t*m)
  let a := total (fun i => pairs (f i)) (t*m)
  have h := cs f (t*m)
  rw [countPairs] at h
  have cost : (d*s)*(d*s) ≤ d*d*(t*m*a) + d*d*(t*m*s) := by
    calc
      _ = d*d*(s*s) := by ac_rfl
      _ ≤ d*d*(t*m*(a+s)) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.mul_add (t*m), Nat.mul_add]
  have less : 2*(d*d*(t*m*s)) ≤ (d*s)*(d*s) := by
    calc
      _ = t*(2*m*d)*(d*s) := by ac_rfl
      _ ≤ (t*n)*(d*s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t size)
      _ ≤ _ := Nat.mul_le_mul_right _ density
  have remove : (d*s)*(d*s) ≤ 2*(d*d*(t*m*a)) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
  change t*(t*n*(n-1)) ≤ t*(2*m*d^2*a)
  calc
    _ ≤ t*(t*n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    _ = (t*n)*(t*n) := by ac_rfl
    _ ≤ (d*s)*(d*s) := Nat.mul_le_mul density density
    _ ≤ _ := remove
    _ = _ := by rw [Nat.pow_two]; ac_rfl

#print axioms cs
#print axioms countPairs
#print axioms forward
end Graham.Forward
