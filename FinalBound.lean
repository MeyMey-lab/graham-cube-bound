import Init
namespace Graham.Logical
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

def J := choose 1407 265
def R := choose 1142 15
def A := choose 1407 15
def U := choose 1407 259
def T := choose 1148 21
def B3 := choose 1407 21
def V := choose 1407 280
def K := 32911797684933658561706377724820808505518216417111076328713776016926376381
theorem degrees : J*R = V*choose 280 15 ∧ U*T = V*choose 280 21 := by decide +kernel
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

-- Input counts for the distinct projected tables. Their geometry is checked externally.
def g := 52
def projected : List Nat := [1, 5, 5, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 1064826504191712460818250255564841, 1064826504191712460818250255564841, 1064826504191712460818250255564841, 1064826504191712460818250255564841, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 1064826504191726872337057841152042, 315684353663474961331238452243748518301560261836842, 315684353663474961331238452243748518301560261836842, 743173582582764058821093384717749383742037965144074, 743173582582764058821093384717749383742037965144074]
def budget : List Nat → Nat → Nat
  | [], _ => 10
  | h :: hs, e => 1+h+e+budget hs (2+h+2*e)
def W := budget projected 3
theorem inputCheck : projected.length = 115 ∧ 2^232 < V ∧ 2^1007 ≤ V := by decide +kernel
def cost := 2*W + 1000
def E (n : Nat) := 2^n
def top := 2189
def m := 11592
def X := total (choose g) 6
def Nwords := E g
def F := total (fun i => total (fun j => total (fun l =>
    choose g i * choose i l * choose (g-i) (j-l) * E (i+j-2*l)) (j+1)) 6) 6
def witness := 439100593590
def scale := E 96
def num := 36*witness
def den := scale*2*4^5
def H := 18561470109888
def C := 254669393561640
def M := 121520996284735603945406388018969275927795346124616226 + H
def peak := 5869938599463350479633165680760
def extra := (B3*peak)^3
theorem gapOK : X = 2893164 ∧ F = 5273810097681516 ∧ 248*83*m < 224*X ∧
    830000*X*(scale+166*Nwords*witness)*(m*F*scale+witness*Nwords*X^2)
      < (224*X-248*83*m)^2*Nwords*scale^2 := by decide +kernel
theorem budgetOK : W = 7245394367067951431785485260862116283318330435043080 ∧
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
    (hN : N ≤ 1407+S) (hS : S ≤ E ((2*W+999)*V^2)) :
    N < E (E top) := by
  let t := (2*W+999)*V^2
  have mono {x y : Nat} (h : x ≤ y) : E x ≤ E y := Nat.pow_le_pow_right (by decide) h
  have strict {x y : Nat} (h : x < y) : E x < E y := Nat.pow_lt_pow_right (by decide) h
  have hs : 1407 ≤ E t := Nat.le_trans (by decide +kernel : 1407 ≤ E 11)
    (mono (by decide +kernel : 11 ≤ t))
  have h : 1407+S ≤ E (t+1) := by
    rw [show E (t+1) = E t * 2 from Nat.pow_succ _ _]
    exact Nat.le_trans (Nat.add_le_add hs hS) (Nat.le_of_eq (Nat.mul_two _).symm)
  apply Nat.lt_of_le_of_lt (Nat.le_trans hN h)
  exact strict (Nat.lt_of_le_of_lt (by decide +kernel : t+1 ≤ cost*V^2) budgetOK.2)

#print axioms numeric
#print axioms contradiction
#print axioms from_extraction
-- Numerical thresholds for the method, not lower bounds for Graham's number.
theorem methodLimits :
    2^1915 * num^8 < (M*den)^8 ∧ 2^1410 < M^8 := by decide +kernel

-- Pair packing for a more general regular incidence scheme supplies hPair.
-- If the moment comparison is strict, its cost must exceed this threshold.
theorem schemeLimit (j r a v l b m : Nat)
    (hr : 2 ≤ r) (hra : r ≤ a)
    (hp : j * (r*(r-1)) ≤ a*(a-1)*v)
    (hm : (a*m*b)^4 < j * (r*l)^4) :
    (m*b)^4 < v*l^4 := by
  have aux : r*r*(a-1) ≤ a*a*(r-1) := by
    let t := a-r
    have h : r+t = a := by unfold t; omega
    have h0 : r-1+t = a-1 := by omega
    have h1 : r*r*t ≤ (r*t+t*r)*(r-1) := by
      have d := Nat.mul_le_mul_left (r*t) (show r ≤ (r-1)+(r-1) by omega)
      rw [Nat.mul_add] at d
      rw [Nat.add_mul, Nat.mul_comm t r]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) d
    rw [← h0, ← h, Nat.mul_add (r*r)]
    have h2 : r*r+(r*t+t*r) ≤ (r+t)*(r+t) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega

    exact Nat.le_trans (Nat.add_le_add_left h1 _) (by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ h2)
  have h3 : j*r^4 ≤ a^4*v := by
    have d := Nat.mul_le_mul_right (r*r*r) hp
    have f := Nat.mul_le_mul_right (a*v) (Nat.mul_le_mul aux hra)
    rw [show (4:Nat) = 2+2 from rfl, Nat.pow_add, Nat.pow_add, Nat.pow_two, Nat.pow_two]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r-1 by omega)
    calc
      _ = j*(r*(r-1))*(r*r*r) := by ac_rfl
      _ ≤ _ := d
      _ = r*r*(a-1)*r*(a*v) := by ac_rfl
      _ ≤ _ := f
      _ = _ := by ac_rfl
  rw [Nat.mul_assoc a, Nat.mul_pow, Nat.mul_pow r, ← Nat.mul_assoc j] at hm
  have w := Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_right _ h3)
  rw [Nat.mul_assoc (a^4)] at w
  exact Nat.lt_of_mul_lt_mul_left w

#print axioms methodLimits
#print axioms schemeLimit
end Graham.Logical

namespace Graham.Logical
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/- The actual graph problem. The diagonals of the rectangle are ps and qr.
   A common value on the six unordered pairs is required. Loops are immaterial. -/
abbrev Cube (n : Nat) := Word (Fin n)
abbrev Colouring (n : Nat) := Cube n → Cube n → Bool
def Symmetric {n : Nat} (c : Colouring n) := ∀ x y, c x y = c y x
def HasMono {n : Nat} (c : Colouring n) :=
  ∃ p q r s : Cube n, rect p q r s ∧
    c p q = c p r ∧ c p q = c p s ∧ c p q = c q r ∧ c p q = c q s ∧ c p q = c r s
def Forces (n : Nat) := ∀ c : Colouring n, Symmetric c → HasMono c
def LeastForcing (n : Nat) := Forces n ∧ ∀ m, m < n → ¬ Forces m

-- Finite pigeonhole principle. The domain and codomain are initial segments.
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

/-- Each occurrence consists of an ordered tuple of row names, and an
ordered tuple of edge records. The two tuples are each encoded by one
natural number. The last field is the collision prohibition. -/
structure Labels (occurrences names records : Nat) where
  row : Nat → Nat
  record : Nat → Nat
  row_lt : ∀ i, i < occurrences → row i < names
  record_lt : ∀ i, i < occurrences → record i < records
  unique : ∀ i j, i < occurrences → j < occurrences →
    row i = row j → record i = record j → i = j

theorem labelsBound {n a b : Nat} (l : Labels n a b) : n ≤ a*b := by
  apply packing n (a*b) (fun i => l.row i * b + l.record i)
  · intro i h
    calc
      _ < l.row i*b+b := Nat.add_lt_add_left (l.record_lt i h) _
      _ = (l.row i+1)*b := (Nat.succ_mul _ _).symm
      _ ≤ a*b := Nat.mul_le_mul_right _ (l.row_lt i h)
  · intro i j hi hj e
    have aux : ∀ x y, x < n → l.row x < l.row y →
        l.row x*b + l.record x < l.row y*b + l.record y := by
      intro x y hx hxy
      calc
        _ < l.row x*b+b := Nat.add_lt_add_left (l.record_lt x hx) _
        _ = (l.row x+1)*b := (Nat.succ_mul _ _).symm
        _ ≤ l.row y*b := Nat.mul_le_mul_right _ hxy
        _ ≤ _ := Nat.le_add_right _ _
    have eq : l.row i = l.row j := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (aux j i hj h)) e.symm)
      · exact Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (aux i j hi h)) e)
    apply l.unique i j hi hj eq
    rw [eq] at e
    exact Nat.add_left_cancel e

-- The two layer counts are proportional to the numbers of eligible
-- reserve points, with different multiplicities. Clear denominators
-- using the two finite incidence identities checked in degrees above.
theorem densityTransfer (v j r u t a b f g s z p q : Nat)
    (pos : 0 < v)
    (jr : j*r = v*a) (ut : u*t = v*b)
    (sEq : s = a*f) (zEq : z = b*g)
    (h : v*p ≤ q*(f+g)) :
    j*r*u*t*p ≤ q*(t*u*s+j*r*z) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_comm t u, Nat.mul_assoc (j*r) u t, jr, ut, sEq, zEq]
  calc
    _ = (v*a)*(v*b)*(v*p) := by ac_rfl
    _ ≤ (v*a)*(v*b)*(q*(f+g)) := Nat.mul_le_mul_left _ h
    _ = v*(q*(v*b*(a*f)+v*a*(b*g))) := by
      simp only [Nat.mul_add]
      ac_rfl

/-- Explicit output still required from the geometric extraction and
finite obstruction proofs for an avoiding colouring. Each frame's
occurrences are enumerated in centre order followed by ordered
distinct row tuples. Padding with zero-count frames is permitted. -/
structure Inputs (H C M J U A B3 peak V num den f4 f3 : Nat) where
  s : Nat → Nat → Nat
  t : Nat → Nat → Nat
  B : Nat → Nat
  alphabet : Nat → Nat
  eligible4 : Nat
  eligible3 : Nat
  positive : ∀ i, i < H → 0 < B i
  mass : total B H ≤ M
  norm : ∀ i, i < H → (alphabet i)^6 ≤ (B i)^4
  labels4 : ∀ i, i < H →
    Labels (total (fun c => fall (s i c) 4) J) (A^4) ((alphabet i)^6)
  labels3 : ∀ i, i < C →
    Labels (total (fun c => fall (t i c) 3) U) (B3^3) (peak^3)
  incidence4 : total (fun i => total (s i) J) H = f4 * eligible4
  incidence3 : total (fun i => total (t i) U) C = f3 * eligible3
  eligible : V*num ≤ den*(eligible4+eligible3)

abbrev IncidenceData := Inputs H C M J U A B3 peak V num den (choose 280 15) (choose 280 21)

theorem noData (d : IncidenceData) : False := by
  apply contradiction d.s d.t d.B d.positive d.mass
  · intro i hi
    rw [Nat.mul_pow]
    exact Nat.le_trans (labelsBound (d.labels4 i hi)) (Nat.mul_le_mul_left _ (d.norm i hi))
  · intro i hi
    unfold extra
    rw [Nat.mul_pow]
    exact labelsBound (d.labels3 i hi)
  · exact densityTransfer V J R U T _ _ _ _ _ _ num den
      (by decide +kernel) degrees.1 degrees.2 d.incidence4 d.incidence3 d.eligible

-- Well-founded minimization does not enumerate any colourings.
theorem leastBelow (n : Nat) (h : Forces n) :
    ∃ k, LeastForcing k ∧ k ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ Forces m
    · obtain ⟨m, lt, hm⟩ := smaller
      obtain ⟨k, hk, le⟩ := ih m lt hm
      exact ⟨k, hk, Nat.le_trans le (Nat.le_of_lt lt)⟩
    · exact ⟨n, ⟨h, fun m lt hm => smaller ⟨m, lt, hm⟩⟩, Nat.le_refl n⟩

/-- Conditional interface. The handwritten construction must still
supply the data from each hypothetical avoiding colouring in the
specified dimension. No axiom asserting this construction is added. -/
theorem boundFromIncidence {S : Nat}
    (size : S ≤ E ((2*W+999)*V^2))
    (extract : ∀ c : Colouring (1407+S), Symmetric c →
       ¬ HasMono c → Nonempty IncidenceData) :
    ∃ n, LeastForcing n ∧ n < E (E 2189) := by
  have force : Forces (1407+S) := by
    intro c hc
    apply Classical.byContradiction
    intro bad
    obtain ⟨d⟩ := extract c hc bad
    exact noData d
  obtain ⟨n, least, h⟩ := leastBelow _ force
  exact ⟨n, least, from_extraction h size⟩

#print axioms labelsBound
#print axioms densityTransfer
#print axioms noData
#print axioms leastBelow
#print axioms boundFromIncidence
end Graham.Logical
