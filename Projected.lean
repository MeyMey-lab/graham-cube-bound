import Init
namespace Graham.Projected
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
def projected : List Nat := [2,5,14,41,146,565,2240,8939,35734,142913,571628,2286487,9145922,36583661,146334616,585338435,2341353710,9365414809,37461659204,149846636783,599386547098,2397546188357,9590184753392,38360739013531,153442956054086,613771824216305,2455087296865180,9820349187460679,39281396749842674,157125586999370653,628502347997482568,2514009391989930227,10056037567959720862,40224150271838883401,160896601087355533556,643586404349422134175,2574345617397688536650,10297382469590754146549,41189529878363016586144,164758119513452066344523,659032478053808265378038,2636129912215233061512097,10544519648860932246048332,42178078595443728984193271,168712314381774915936773026,674849257527099663747092045,2699397030108398654988368120,10797588120433594619953472419,43190352481734378479813889614,172761409926937513919255558393,691045639707750055677022233508,2764182558831000222708088933967,11056730235324000890832355735802,44226920941296003563329422943141,176907683765184014253317691772496,707630735060736057013270767089915,2830522940242944228053083068359590,9199199555789568741172519972168615,34673906017976066793650267587404712,102606456583806728266924261228034306,102606456583806759395804885612902661,102606456583806883911327383152376080,102606456583807381973417373310269755,102606456583809374221777333941844454,102606456583817343215217176468143249,102606456583849219188976546573338428,102606456583976723084014026994119143,102606456584486738664163948677242002,102606456586526800984763635409733437,102606456594687050267162382339699176,102606456627328047396757370059562131,102606456757892035915137320939013950,102606457280147989988657124456821225,102606459369171806282736338528050324,102606467725267071459053194812966719,102606501149648132164320619952632298,102606634847172374985390320511294613,102607169637269346269669122745943872,102609308797657231406784331684540907,102617865439208771955245167438929046,102652092005414934149088510456481601,102788998270239582924461882526691820,103336623329538178025955370807532695,105527123566732558431929323930896194,114289124515510080055825136424350189,149337128310620166551408386398166168,289529143491060512533741386293430083,850297204212821896463073385874485742,3093369447099867432180401384198708377,12065658418648049575049713377495598916,47954814304840778146526961350683161071,191511437849611692432435953243433409690,765737932028695349576071920814434404165,3062643908745029978150615791098438382064,12250267815610368492448791272234454293659,49000763443071722549641493196778517940038,196002745952917138778412300894954772525553,784010675992298803693495531687659790867612,3136042396149825463353828454858479864235847,12544169276779932101995160147541760157708786,50176676799300358656560486918274881331600541,200706706889382064874821794001207366027167560,802826827249708889747867022332937304809435635,3211307308691016189240047935659857059938507934,12845229234456245387208771588967536080454797129,51380916937517162179083666202198252162519953908,205523667749760829346583244655121116490780581023,822094670998735498016581558466812573803823089482,3288378683994634172696574813713578403055993123317,13153514735978228871416547834700641720064673258656,52614058943912607666296439918648894988099393800011,210456235775650122845816008254441908060238275965430,2142074233114660006267090707330521158546217423543457,7936928225131689563123657776541613795771221195999048,9633244458860424103270574191931625414614985787688777]
def budget : List Nat → Nat → Nat
  | [], _ => 10
  | h :: hs, e => 1+h+e+budget hs (2+h+2*e)
def W := budget projected 3
theorem inputCheck : projected.length = 115 ∧ 2^232 < V ∧ 2^1007 ≤ V := by decide +kernel
def cost := 2*W + 1000
def E (n : Nat) := 2^n
def top := 2192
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
theorem budgetOK : W = 50292220009406140409605134671390057185160022049656207 ∧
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
end Graham.Projected
