import Init
namespace Graham.Parallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
-- The two row masks may intersect.  Only agreement of the two
-- centres on the coordinates where the masks DIFFER is needed.
section Geometry
variable {ι : Type}
abbrev Word (ι : Type) := ι → Bool
def shift (x a : Word ι) : Word ι := fun i => xor (x i) (a i)
def crossing (x y a b : Word ι) : Prop :=
  ∀ i, a i ≠ b i → x i = y i
def rect (p q r s : Word ι) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
  ∀ i, (p i).toNat + (s i).toNat = (q i).toNat + (r i).toNat

theorem bitSum (x y a b : Bool) (h : a ≠ b → x = y) :
    (xor x a).toNat + (xor y b).toNat = (xor x b).toNat + (xor y a).toNat := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all
theorem distinctMasks {x y a b : Word ι} (h : crossing x y a b)
    (d : a ≠ b) : shift x a ≠ shift y b := by
  intro eq
  apply d
  funext i
  by_cases e : a i = b i
  · exact e
  · have f := congrFun eq i
    simp only [shift, h i e] at f
    cases g : y i <;> cases l : a i <;> cases r : b i <;> simp_all
theorem distinctCentres {x y : Word ι} (a : Word ι) (d : x ≠ y) :
    shift x a ≠ shift y a := by
  intro eq
  apply d
  funext i
  have f := congrFun eq i
  simp only [shift] at f
  cases g : a i <;> cases l : x i <;> cases r : y i <;> simp_all
theorem aligned {x y a b : Word ι} (h : crossing x y a b)
    (d : a ≠ b) (e : x ≠ y) :
    rect (shift x a) (shift x b) (shift y a) (shift y b) :=
  ⟨distinctMasks (fun _ _ => rfl) d, distinctCentres a e, distinctMasks h d,
   distinctMasks (fun i hi => h i (Ne.symm hi)) (Ne.symm d),
   distinctCentres b e, distinctMasks (fun _ _ => rfl) d,
   fun i => bitSum _ _ _ _ (h i)⟩
def fits (x a : Word ι) : Prop := ∀ i, a i = true → x i = false
theorem layerRect {x y a b : Word ι}
    (hx : fits x a) (hx' : fits x b) (hy : fits y a) (hy' : fits y b)
    (d : a ≠ b) (e : x ≠ y) :
    rect (shift x a) (shift x b) (shift y a) (shift y b) := by
  refine aligned ?_ d e
  intro i h
  cases u : a i
  · cases v : b i
    · exact False.elim (h (u.trans v.symm))
    · exact (hx' i v).trans (hy' i v).symm
  · exact (hx i u).trans (hy i u).symm
#print axioms aligned
#print axioms layerRect
end Geometry

def choose (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => choose n k * (n-k) / (k+1)

def J := choose 1506 254
def R := choose 1252 15
def A := choose 1506 15
def U := choose 1506 248
def T := choose 1258 21
def B3 := choose 1506 21
def V := choose 1506 269
def K := 63623858878856622996469400466188750293503286462569826982733525142493999076
theorem degrees : J*R = V*choose 269 15 ∧ U*T = V*choose 269 21 := by decide +kernel
#print axioms degrees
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

-- Homogeneous Cauchy-Schwarz. All reciprocals below are cleared
-- by a common square scale. No assumption about positive real roots.
theorem merge {a b c x y z : Nat} (h : c^2 ≤ a*b) (g : z^2 ≤ x*y) :
    (c+z)^2 ≤ (a+x)*(b+y) := by
  have sub : 4*(b*x)*(a*y) ≤ (b*x+a*y)^2 := by
    generalize b*x = u
    generalize a*y = v
    rcases Nat.le_total u v with l | l
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      exact Nat.le.intro (show 4*u*(u+k)+k^2 = (u+(u+k))^2 by grind)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      exact Nat.le.intro (show 4*(v+k)*v+k^2 = (v+k+v)^2 by grind)
  have cross : 2*z*c ≤ b*x+a*y := by
    have k : (2*z*c)^2 ≤ (b*x+a*y)^2 := by
      apply Nat.le_trans _ sub
      rw [Nat.mul_pow, Nat.mul_pow]
      exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ g) h)
        (Nat.le_of_eq (by grind))
    apply Nat.le_of_not_gt
    intro j
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_left j (by decide)) k
  calc
    _ = c^2 + 2*z*c + z^2 := by grind
    _ ≤ a*b + (b*x+a*y) + x*y := Nat.add_le_add (Nat.add_le_add h cross) g
    _ = _ := by grind

theorem sumCS (a b c : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → c i ^ 2 ≤ a i * b i) :
    (total c n)^2 ≤ total a n * total b n := by
  induction n with
  | zero => simp [total]
  | succ n ih => exact merge (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem flat (n s : Nat) : total (fun _ => s) n = n*s := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

-- Each of t red pairs forces its endpoints to see in total at
-- least t-1 blue neighbours. q i = 1 + d(x) + d(y).
theorem parallelCap (q w : Nat → Nat) (t L : Nat)
    (cover : ∀ i, i < t → t ≤ q i)
    (recip : ∀ i, i < t → q i * w i = L^2) : total w t ≤ L^2 := by
  have aux (n : Nat) (hn : n ≤ t) : t * total w n ≤ n * L^2 := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, Nat.mul_add, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (Nat.le_trans
        (Nat.mul_le_mul_right (w n) (cover n hn)) (Nat.le_of_eq (recip n hn)))
  cases t with
  | zero => simp [total]
  | succ t => exact Nat.le_of_mul_le_mul_left (aux _ (Nat.le_refl _)) (by omega)

def line (u : Nat) := 224*u - 248
theorem lineEstimate (u : Nat) : line u ^ 2 ≤ 10000*(u^2*(u-1)) := by
  by_cases h : u ≤ 6
  · have v : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  calc
    _ ≤ (224*u)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ = 224^2*u^2 := Nat.mul_pow _ _ _
    _ ≤ (10000*(u-1))*u^2 := Nat.mul_le_mul_right _ (by change 50176 ≤ 10000*(u-1); omega)
    _ = _ := by grind

-- Ordered distinct pairs in one group of u translated masks.
-- D = u + twice the sum of all blue degrees of the group's vertices.
theorem localCharge (u D L : Nat) (q w : Nat → Nat)
    (sumQ : total q (u*(u-1)) = (u-1)*D)
    (recip : ∀ i, i < u*(u-1) → q i * w i = L^2) :
    (line u * L)^2 ≤ (10000*D) * total w (u*(u-1)) := by
  by_cases j : u ≤ 1
  · have zl : line u = 0 := by unfold line; omega
    simp [zl]
  have v := sumCS q w (fun _ => L) (u*(u-1)) (fun i hi => Nat.le_of_eq (recip i hi).symm)
  rw [flat, sumQ] at v
  have z : (u^2*(u-1))*L^2 ≤ D * total w (u*(u-1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < u-1 by omega)
    exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans v (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (lineEstimate u)) (by
    rw [Nat.mul_assoc 10000 _ (L^2), Nat.mul_assoc 10000 D]
    exact Nat.mul_le_mul_left _ z)

theorem scaledSum (a : Nat → Nat) (n r : Nat) :
    total (fun i => r * a i) n = r * total a n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, Nat.mul_add, ih]

-- Sum over all (trial, centre, label) groups, including empty groups.
theorem charge (u D w : Nat → Nat) (n L : Nat)
    (h : ∀ i, i < n → (line (u i)*L)^2 ≤ 10000*D i*w i) :
    ((224*total u n - 248*n)*L)^2 ≤ (10000*total D n)*total w n := by
  have aux (k : Nat) : 224*total u k ≤ total (fun i => line (u i)) k + 248*k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total, Nat.mul_add, total, Nat.mul_succ]
      unfold line at *
      omega
  have lin : 224*total u n - 248*n ≤ total (fun i => line (u i)) n := by
    have j := aux n
    omega
  have v := sumCS (fun i => 10000*D i) w (fun i => L*line (u i)) n
    (fun i hi => by simpa only [Nat.mul_comm L] using h i hi)
  rw [scaledSum, scaledSum, Nat.mul_comm L] at v
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ lin) _) v

#print axioms charge
#print axioms parallelCap
#print axioms sumCS
#print axioms localCharge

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

#print axioms balance

-- s counts nonconstant pairs normalized at both ends.
-- w and w0 include the zero pair, with only the left end normalized.
-- w0 also fixes the first block to the common zero word.
structure State where
  s : Nat
  w : Nat
  w0 : Nat
def push (p : State) (t u : Nat) (last : Bool) : State :=
  ⟨p.s + u * (if last then p.w0 else p.w),
    (t+u)*p.w + 1 - t, (t+u)*p.w0 + 1 - t⟩
def g := 52
def k := 12 + 2*g
def sizes (j mode : Nat) : Nat × Nat :=
  if j = 4 ∨ j = 6+g ∨ j = 10+2*g ∨ j = k then (4,8)
  else if (4 < j ∧ j ≤ 4+g ∧ mode ≠ 1) ∨
          (8+g < j ∧ j ≤ 8+2*g ∧ mode ≠ 2) then (2,0)
  else (2,2)
def advance (j mode : Nat) (p q : State) : State :=
  let (t,u) := sizes j mode
  push (if t = 4 then p else q) t u (j ≥ k-1)
def first : State := ⟨2,3,1⟩
def second : State := ⟨8,9,1⟩
abbrev Trio := State × State × State
def start (p : State) : Trio := (p,p,p)
def step (j : Nat) (p q : Trio) : Trio :=
  (advance j 0 p.1 q.1, advance j 1 p.2.1 q.2.1, advance j 2 p.2.2 q.2.2)
def budget : Nat → Nat → Nat → Trio → Trio → Nat
 | 0, _, _, _, _ => 0
 | n+1, j, e, p, q =>
   let h := (q.2.1.s + q.2.2.s - q.1.s)/2
   (1+h+e) + budget n (j+1) (2+h+2*e) q (step (j+1) p q)
-- first prefix has h = 1, e = 3.
def W := 10 + 5 + budget (k-2) 2 9 (start first) (start second)
def cost := 2*W + 1000
def E (n : Nat) := 2^n
def top := 2206
def m := 11592
def X := total (choose g) 6
def Nwords := E g
def F := total (fun i => total (fun j => total (fun l =>
    choose g i * choose i l * choose (g-i) (j-l) * E (i+j-2*l)) (j+1)) 6) 6
def witness := 351493978839
def scale := E 96
def num := 36*witness
def den := scale*2*4^5
def H := 52646479370912
def C := 220584384300616
def M := 273275466044589249334650706794690651498218327278311206 + H
def peak := 5253118318314906563827813575338
def extra := (B3*peak)^3
theorem gapOK : X = 2893164 ∧ F = 5273810097681516 ∧ 248*88*m < 224*X ∧
    880000*X*(scale+176*Nwords*witness)*(m*F*scale+witness*Nwords*X^2)
      < (224*X-248*88*m)^2*Nwords*scale^2 := by decide +kernel
theorem budgetOK : W = 91341903664331647995612229806436655550381927132532173 ∧
    cost*V^2 < E top := by decide +kernel
theorem numeric :
    den*(T*U*(J*(3*K*H+A*M)) + J*R*(K*(C*(2*U+extra)))) < K*(J*R*U*T*num) :=
  by decide +kernel
#print axioms gapOK
#print axioms budgetOK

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
    (p : ∀ i, i < n → total (fun c => fall (t i c) 3) U ≤ extra) :
    total (fun i => total (t i) U) n ≤ n*(2*U+extra) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => p i (by omega)))
      (Nat.le_trans (small (t n) U) (Nat.add_le_add_left (p n (by omega)) _))

theorem contradiction (s t : Nat → Nat → Nat) (B : Nat → Nat)
    (positive : ∀ i, i < H → 0 < B i)
    (mass : total B H ≤ M)
    (pack4 : ∀ i, i < H → total (fun c => fall (s i c) 4) J ≤ (A*B i)^4)
    (pack3 : ∀ i, i < C → total (fun c => fall (t i c) 3) U ≤ extra)
    (density : J*R*U*T*num ≤ den * (T*U*total (fun i => total (s i) J) H +
          J*R*total (fun i => total (t i) U) C)) : False := by
  have h := combine s B H K J A (fun i hi =>
    bound (s i) _ (Nat.mul_pos (by decide +kernel : 0 < A) (positive i hi)) (pack4 i hi))
  have hh := Nat.le_trans h (Nat.mul_le_mul_left J (Nat.add_le_add_left (Nat.mul_le_mul_left A mass) _))
  have hc := Nat.add_le_add (Nat.mul_le_mul_left (T*U) hh)
    (Nat.mul_le_mul_left (J*R) (Nat.mul_le_mul_left K (three t C pack3)))
  have hd := Nat.mul_le_mul_left K density
  rw [Nat.mul_left_comm K den, Nat.mul_add K, Nat.mul_left_comm K (T*U),
    Nat.mul_left_comm K (J*R)] at hd
  exact (Nat.not_le_of_lt numeric) (Nat.le_trans hd (Nat.mul_le_mul_left den hc))

theorem from_extraction {N S : Nat}
    (hN : N ≤ 1506+S) (hS : S ≤ E ((2*W+999)*V^2)) :
    N < E (E top) := by
  let t := (2*W+999)*V^2
  have mono {x y : Nat} (h : x ≤ y) : E x ≤ E y := Nat.pow_le_pow_right (by decide) h
  have strict {x y : Nat} (h : x < y) : E x < E y := Nat.pow_lt_pow_right (by decide) h
  have hs : 1506 ≤ E t := Nat.le_trans (by decide +kernel : 1506 ≤ E 11)
    (mono (by decide +kernel : 11 ≤ t))
  have h : 1506+S ≤ E (t+1) := by
    rw [show E (t+1) = E t * 2 from Nat.pow_succ _ _]
    exact Nat.le_trans (Nat.add_le_add hs hS) (Nat.le_of_eq (Nat.mul_two _).symm)
  apply Nat.lt_of_le_of_lt (Nat.le_trans hN h)
  exact strict (Nat.lt_of_le_of_lt (by decide +kernel : t+1 ≤ cost*V^2) budgetOK.2)

#print axioms numeric
#print axioms contradiction
#print axioms from_extraction
end Graham.Parallel
