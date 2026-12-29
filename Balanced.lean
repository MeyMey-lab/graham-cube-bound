import Init
namespace Graham.Moment
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
def K : Nat := 2^253
def J : Nat := 2^1012
def R : Nat := 2^126
theorem roundDown : K^4 ≤ J := by decide +kernel

theorem young (x y : Nat) : 4*x*y^3 ≤ x^4+3*y^4 := by
  rcases Nat.le_total y x with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4*(y+t)*y^3 + (6*y^2*t^2+4*y*t^3+t^4)
        = (y+t)^4+3*y^4 := by grind
    exact Nat.le.intro e
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4*x*(x+t)^3 + (6*x^2*t^2+8*x*t^3+3*t^4)
        = x^4+3*(x+t)^4 := by grind
    exact Nat.le.intro e

def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => total f n + f n

theorem linear (x : Nat → Nat) (n y : Nat) :
    4 * total x n * y^3 ≤ total (fun i => x i ^ 4) n + 3*n*y^4 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := young (x n) y
    rw [total, total, Nat.mul_add, Nat.add_mul, Nat.mul_succ, Nat.add_mul]
    omega

theorem mean (x : Nat → Nat) (n y : Nat) (hy : 0 < y)
    (hx : total (fun i => x i ^ 4) n ≤ n*y^4) : total x n ≤ n*y := by
  have h := Nat.le_trans (linear x n y) (Nat.add_le_add_right hx (3*n*y^4))
  rw [show n*y^4+3*n*y^4 = 4*(n*y)*y^3 by grind] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right h (Nat.pow_pos hy)) (by decide : 0 < 4)

def fall (s : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => fall s k * (s-k)

theorem lower (s k : Nat) (h : k ≤ 4) : (s-3)^k ≤ fall s k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [Nat.pow_succ, fall]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

theorem bound (s : Nat → Nat) (D : Nat) (hp : 0 < D)
    (hi : total (fun i => fall (s i) 4) J ≤ D^4) :
    K * total s J ≤ J * (3*K+D) := by
  let x := fun i => K * (s i - 3)
  have aux (n : Nat) : total (fun i => (x i)^4) n ≤ K^4 * total (fun i => fall (s i) 4) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, total, Nat.mul_add]
      apply Nat.add_le_add ih
      unfold x
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (lower _ 4 (by decide))
  have h := mean x J D hp (Nat.le_trans (aux J) (Nat.mul_le_mul roundDown hi))
  have aux' (n : Nat) : K * total s n ≤ n*(3*K) + total x n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have z := Nat.mul_le_mul_left K (show s n ≤ 3 + (s n - 3) by omega)
      rw [Nat.mul_add, Nat.mul_comm K 3] at z
      rw [total, total, Nat.mul_add, Nat.succ_mul]
      unfold x at *
      omega
  rw [Nat.mul_add]
  exact Nat.le_trans (aux' J) (Nat.add_le_add_left h _)


theorem combine (s : Nat → Nat → Nat) (w : Nat → Nat)
    (n k j r : Nat)
    (hs : ∀ i, i < n → k * total (s i) j ≤ j * (3*k+r*w i)) :
    k * total (fun i => total (s i) j) n ≤ j * (3*k*n + r*total w n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := Nat.add_le_add (ih (fun i hi => hs i (by omega))) (hs n (by omega))
    rw [total, total, Nat.mul_add, Nat.mul_succ, Nat.mul_add r]
    rw [← Nat.mul_add j] at h
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

-- Each wing uses precisely two separated factors.
theorem wingScale (f g p q u v : Nat)
    (h : 64*f ≤ p*q) (j : 64*g ≤ u*v) :
    4096*(f*g) ≤ (p*u)*(q*v) := by
  calc
    _ = (64*f)*(64*g) := by grind
    _ ≤ (p*q)*(u*v) := Nat.mul_le_mul h j
    _ = _ := by ac_rfl

theorem unscale (w z : Nat) (h : 4096*w ≤ z) :
    w ≤ (z+4095)/4096 := by omega

#print axioms wingScale
#print axioms unscale

theorem fourthPower {a b : Nat} (h : a^3 ≤ b^2) : a^6 ≤ b^4 := by
  rw [show 6 = 3*2 by decide, show 4 = 2*2 by decide, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left h 2

theorem csStep (x y a b c : Nat) (h : c^2 ≤ a*b) :
    (c+x*y)^2 ≤ (a+x^2)*(b+y^2) := by
  have d : 2*(x*y)*c ≤ b*x^2 + a*y^2 := by
    have z : 4*(b*x^2)*(a*y^2) ≤ (b*x^2 + a*y^2)^2 := by
      generalize b*x^2 = u
      generalize a*y^2 = v
      rcases Nat.le_total u v with s | s
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s
        exact Nat.le.intro (show 4*u*(u+k)+k^2 = (u+(u+k))^2 by grind)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s
        exact Nat.le.intro (show 4*(v+k)*v+k^2 = (v+k+v)^2 by grind)
    have k : (2*(x*y)*c)^2 ≤ (b*x^2 + a*y^2)^2 := by
      apply Nat.le_trans _ z
      rw [Nat.mul_pow]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by grind))
    apply Nat.le_of_not_gt
    intro h'
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_left h' (by decide)) k
  calc
    _ = c^2 + 2*(x*y)*c + (x*y)^2 := by grind
    _ ≤ a*b + (b*x^2 + a*y^2) + (x*y)^2 :=
      Nat.add_le_add_right (Nat.add_le_add h d) _
    _ = _ := by grind

theorem cauchy (f g : Nat → Nat) (n : Nat) :
    (total (fun i => f i * g i) n)^2 ≤
      total (fun i => (f i)^2) n * total (fun i => (g i)^2) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => exact csStep (f n) (g n) _ _ _ ih

#print axioms cauchy

theorem rootBound (a b : Nat) (h : a ≤ b^2) : a^6 ≤ (a*b)^4 := by
  calc
    a^6 = a^4 * a^2 := Nat.pow_add a 4 2
    _ ≤ a^4 * (b^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = (a*b)^4 := by rw [Nat.mul_pow, ← Nat.pow_mul]

-- Two pairs of opposite sides and the two diagonals.
theorem fourChoices (x y u v desired : Bool)
    (avoid : ¬ (x = y ∧ x = u ∧ x = v)) :
    x = desired ∨ y = desired ∨ u = desired ∨ v = desired := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases desired <;> simp_all

theorem quarter (n a b c d : Nat) (cover : n ≤ a+b+c+d) :
    n ≤ 4*a ∨ n ≤ 4*b ∨ n ≤ 4*c ∨ n ≤ 4*d := by omega

#print axioms fourChoices
#print axioms quarter

def hits (a b c d e : Nat) :=
  a*b*c*d*e + (4-a)*(4-b)*(4-c)*(4-d)*(4-e)
def choices := [1,2,3]
theorem table : choices.all (fun a => choices.all (fun b => choices.all (fun c =>
    choices.all (fun d => choices.all (fun e => decide (36 ≤ hits a b c d e)))))) = true :=
  by decide +kernel

theorem balance (a b c d e : Nat) (ha : a ∈ choices) (hb : b ∈ choices)
    (hc : c ∈ choices) (hd : d ∈ choices) (he : e ∈ choices) :
    36 ≤ hits a b c d e := by
  have t := table
  simp only [List.all_eq_true, decide_eq_true_eq] at t
  exact t a ha b hb c hc d hd e he

theorem gridSize (h e : Nat) : 1+h+e ≤ 2*((2+h+e)/2) := by omega
theorem densityFactor : 36*(2*4^5) = 9*(2*4^5)*4 := by decide
#print axioms balance
#print axioms gridSize

def E (n : Nat) := 2^n
def g := 65
def k := 12 + 2*g
-- j counts positions already selected, starting after A.
def budget : Nat → Nat → Nat → Nat → Nat → Nat → Nat
 | 0, _, _, _, _, _ => 0
 | n+1, j, b, x, y, e =>
   let raw := E (2*b+x+y-1) * (E x + E y)
   let h := if j < 4 then raw else raw*121/256
   let a := (2+h+e)/2
   a + if 4 ≤ j ∧ j < 4+g then
       budget n (j+1) b (x+1) y (2+h+2*e)
     else if 8+g ≤ j ∧ j < 8+2*g then
       budget n (j+1) b x (y+1) (2+h+2*e)
     else budget n (j+1) (b+1) x y (2+h+2*e)
def W := 10 + budget (k-1) 1 1 0 0 3
def cost := 6*W
def width := 1012
def L := 126+width
def top := 2497
def m := 11592
def u := E 23 - m*88
def v := m*88^2*(E 23-1)

def num := 9*u*(E 42*u-m*v)
def den := m*v^2*(E 42-1)*2*4^5
def H := 52646479370912
def C := 220584384300616
def M := 273275466044589249334650706794690651498218327278311206 + H
def peak := 5253118318314906563827813575338
def extra := R^3*peak^3
theorem budgetOK : cost + 1 < E 221 := by decide +kernel
theorem numeric :
    den*(J*(3*K*H+R*M) + K*(C*(2*J+extra))) < K*(J*R*num) := by decide +kernel

theorem small (s : Nat → Nat) (n : Nat) :
    total s n ≤ 2*n + total (fun i => fall (s i) 3) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h : s n ≤ 2 + fall (s n) 3 := by
      by_cases z : s n ≤ 2
      · omega
      · have j : 1 ≤ fall (s n) 2 := by
          simp only [fall]
          exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
        rw [fall]
        have q := Nat.mul_le_mul_right (s n-2) j
        rw [Nat.one_mul] at q
        omega
    rw [total, total]
    omega

theorem three (t : Nat → Nat → Nat) (n : Nat)
    (p : ∀ i, i < n → total (fun c => fall (t i c) 3) J ≤ extra) :
    total (fun i => total (t i) J) n ≤ n*(2*J+extra) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => p i (by omega)))
      (Nat.le_trans (small (t n) J) (Nat.add_le_add_left (p n (by omega)) _))

theorem contradiction (s t : Nat → Nat → Nat) (B : Nat → Nat)
    (positive : ∀ i, i < H → 0 < B i)
    (mass : total B H ≤ M)
    (pack4 : ∀ i, i < H → total (fun c => fall (s i c) 4) J ≤ (R*B i)^4)
    (pack3 : ∀ i, i < C → total (fun c => fall (t i c) 3) J ≤ extra)
    (density : J*R*num ≤ den * (total (fun i => total (s i) J) H +
          total (fun i => total (t i) J) C)) : False := by
  have h := combine s B H K J R (fun i hi =>
    bound (s i) _ (Nat.mul_pos (by decide +kernel : 0 < R) (positive i hi)) (pack4 i hi))
  have hh := Nat.le_trans h (Nat.mul_le_mul_left J (Nat.add_le_add_left (Nat.mul_le_mul_left R mass) _))
  have hc := Nat.add_le_add hh (Nat.mul_le_mul_left K (three t C pack3))
  have hd := Nat.mul_le_mul_left K density
  rw [Nat.mul_left_comm K den, Nat.mul_add K] at hd
  exact (Nat.not_le_of_lt numeric) (Nat.le_trans hd (Nat.mul_le_mul_left den hc))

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
    _ < E (221)*m := Nat.mul_lt_mul_of_pos_right budgetOK hm
    _ = E top := by
      change 2^(221)*2^(2*L) = 2^top
      rw [← Nat.pow_add, show 221+2*L = top by decide]

#print axioms numeric
#print axioms contradiction
#print axioms from_extraction
end Graham.Moment
