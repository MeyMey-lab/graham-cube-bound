import Init
namespace Graham.CrossClasses
def E (n : Nat) : Nat := 2^n
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem packing (n m : Nat) (f : Nat → Nat)
    (ran : ∀ i, i < n → f i < m)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have zn := ran n (by omega)
    let g (i : Nat) := if f i = m-1 then f n else f i
    have small (i : Nat) (hi : i < n) : g i < m-1 := by
      have u := ran i (by omega)
      have v : f i ≠ f n := fun e => (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) e)
      unfold g
      split <;> omega
    have one (i j : Nat) (hi : i < n) (hj : j < n) (e : g i = g j) : i = j := by
      have a : f i ≠ f n := fun h => (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) h)
      have b : f j ≠ f n := fun h => (Nat.ne_of_lt hj) (inj j n (by omega) (by omega) h)
      apply inj i j (by omega) (by omega)
      unfold g at e
      split at e <;> split at e <;> omega
    have t := ih (m-1) g small one
    omega


def k := 455
def cost := 32*k*k*E (2*k)
def width := 133+261*11+236*55
def L := 261+width+124
def top := 33678

theorem arithmetic :
    7+4*(2*56) = k ∧ 15+15-4-4-2 = 20 ∧
    4*E 20*E 20*E 7*E 7 = E 56 ∧
    8*(E 20)^3*(E 7)^4 = E 91 ∧
    99*6^7*36*E 91 ≤ E 123 ∧
    26-4-1+2*(57-1) = 133 ∧ 261-124-133 = 4 ∧
    11 ≤ E 4 ∧ 3+1+2*3 < 11 ∧
    11*10/2 = 55 ∧ 119+117 = 236 ∧
    L = 16369 ∧ 2*L+2*k+30 = top ∧ top < E 16 := by decide +kernel

theorem cap :
    349977328347177138686892440970672256 < E 119 ∧
    132524962666987667474635021759488448 < E 117 ∧
    cost + 1 < E (2*k+30) := by decide +kernel

theorem partition (b d : Nat) (hb : b < 3) (hd : d < 3) :
    (if b = 2 then 2*3 else b*3 + d) < 2*3+1 := by
  split <;> omega

theorem collision (n r : Nat) (sig : Nat → Nat) (large : E width < n)
    (bounded : ∀ i, i < n → sig i < E width)
    (pair : ∀ i j, i < n → j < n → sig i = sig j → i ≠ j →
      ∃ f : Nat → Nat, (∀ h, h < r+1 → f h < r) ∧
      (∀ a b, a < r+1 → b < r+1 → f a = f b → a = b)) : False := by
  apply Nat.not_le.mpr large
  apply packing n _ sig bounded
  intro i j hi hj h
  by_cases eq : i = j
  · exact eq
  obtain ⟨f,u,v⟩ := pair i j hi hj h eq
  have z := packing (r+1) r f u v
  omega

theorem from_extraction {N S : Nat}
    (hN : N ≤ L+S) (hS : S ≤ E (cost*E (2*L))) :
    N < E (E top) := by
  have mono {x y : Nat} (h : x ≤ y) : E x ≤ E y := Nat.pow_le_pow_right (by decide) h
  have strict {x y : Nat} (h : x < y) : E x < E y := Nat.pow_lt_pow_right (by decide) h
  have lin (n : Nat) : n+1 ≤ E n := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [E, Nat.pow_succ] at ih ⊢
      omega
  let m := E (2*L)
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hc : 1 ≤ cost := by decide +kernel
  have hle : m ≤ cost*m := by simpa using Nat.mul_le_mul_right m hc
  have hl : L ≤ m := Nat.le_trans (by omega : L ≤ 2*L+1) (lin (2*L))
  have hs : L ≤ E (cost*m) :=
    Nat.le_trans (Nat.le_trans hl hle) (Nat.le_trans (Nat.le_succ _) (lin _))
  have hs' : L+S ≤ E (cost*m+1) := by
    change S ≤ E (cost*m) at hS
    rw [show E (cost*m+1) = E (cost*m)*2 from Nat.pow_succ _ _]
    exact Nat.le_trans (Nat.add_le_add hs hS) (Nat.le_of_eq (Nat.mul_two _).symm)
  apply Nat.lt_of_le_of_lt (Nat.le_trans hN hs')
  apply strict
  calc
    cost*m+1 ≤ cost*m+m := Nat.add_le_add_left hm _
    _ = (cost+1)*m := by rw [Nat.add_mul,Nat.one_mul]
    _ < E (2*k+30)*m := Nat.mul_lt_mul_of_pos_right cap.2.2 hm
    _ = E top := by
      change 2^(2*k+30)*2^(2*L) = 2^top
      rw [← Nat.pow_add, show 2*k+30+2*L = top by decide]

#print axioms arithmetic
#print axioms cap
#print axioms collision
#print axioms from_extraction
#print axioms partition
end Graham.CrossClasses

