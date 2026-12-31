import Std

/-!
# Joining the two restrictions of a binary cube colouring

The index type includes reserve coordinates. A and E may be whole physical
blocks. Every pair in a configuration must agree on A or on E. The theorem
does not impose this condition on other configurations of the cube.
-/
namespace Graham.WingGlue
open Classical
variable {ι I C : Type}
abbrev Word (ι : Type) := ι → Bool
abbrev Paint (ι C : Type) := Word ι → Word ι → C

def Same (S : ι → Prop) (x y : Word ι) : Prop := ∀ i, S i → x i = y i

noncomputable def pin (S : ι → Prop) (u x : Word ι) : Word ι :=
  fun i => if S i then u i else x i

def Flat (S : ι → Prop) (v : I → Word ι) : Prop :=
  ∀ i j, Same S (v i) (v j)

def Allowed (A E : ι → Prop) (v : I → Word ι) : Prop :=
  ∀ i j, Same A (v i) (v j) ∨ Same E (v i) (v j)

theorem same_trans {S : ι → Prop} {x y z : Word ι}
    (h : Same S x y) (k : Same S y z) : Same S x z :=
  fun i hi => (h i hi).trans (k i hi)

theorem same_symm {S : ι → Prop} {x y : Word ι} (h : Same S x y) :
    Same S y x := fun i hi => (h i hi).symm

theorem one_block_constant {A E : ι → Prop} {v : I → Word ι}
    (h : Allowed A E v) : Flat A v ∨ Flat E v := by
  by_cases a : Flat A v
  · exact Or.inl a
  unfold Flat at a
  obtain ⟨i, hi⟩ := not_forall.mp a
  obtain ⟨j, hij⟩ := not_forall.mp hi
  have e := (h i j).resolve_left hij
  have all : ∀ k, Same E (v i) (v k) := by
    intro k
    rcases h i k with s | s
    · exact same_trans e ((h k j).resolve_left
        (fun t => hij (same_trans s t)) |> same_symm)
    · exact s
  exact Or.inr fun k l => same_trans (same_symm (all k)) (all l)

def Shared (A E : ι → Prop) (u : Word ι) (c : Paint ι C) : Prop :=
  ∀ x y, Same A x y → Same E x y →
    c (pin A u x) (pin A u y) = c (pin E u x) (pin E u y)

/-- The leading-block rule and the inner common-suffix rule imply compatibility.
The suffix rule is needed only in the slice where A is already fixed. -/
theorem shared_of_rules {A E : ι → Prop} {u : Word ι} {c : Paint ι C}
    (disjoint : ∀ i, A i → ¬ E i)
    (leading : ∀ x y, Same A x y → c x y = c (pin A u x) (pin A u y))
    (trailing : ∀ x y, Same A x u → Same A y u → Same E x y →
      c x y = c (pin E u x) (pin E u y)) : Shared A E u c := by
  have comm : ∀ x, pin A u (pin E u x) = pin E u (pin A u x) := by
    intro x
    funext i
    by_cases ai : A i
    · simp [pin, ai, disjoint i ai]
    · simp [pin, ai]
  have fixed : ∀ x, Same A (pin A u x) u := by
    intro x i ai
    simp [pin, ai]
  intro x y ha he
  have h₁ : Same E (pin A u x) (pin A u y) := by
    intro i ei
    simp [pin, show ¬ A i from fun ai => disjoint i ai ei, he i ei]
  have h₂ : Same A (pin E u x) (pin E u y) := by
    intro i ai
    simp [pin, disjoint i ai, ha i ai]
  rw [trailing _ _ (fixed x) (fixed y) h₁, leading _ _ h₂, comm x, comm y]

noncomputable def glue (A E : ι → Prop) (u : Word ι) (c : Paint ι C) :
    Paint ι C := fun x y =>
  if Same A x y then c (pin A u x) (pin A u y) else c (pin E u x) (pin E u y)

theorem glue_symmetric (A E : ι → Prop) (u : Word ι) {c : Paint ι C}
    (symm : ∀ x y, c x y = c y x) (x y : Word ι) :
    glue A E u c x y = glue A E u c y x := by
  by_cases ha : Same A x y
  · simp only [glue, if_pos ha, if_pos (same_symm ha)]
    exact symm _ _
  · simp only [glue, if_neg ha, if_neg (show ¬ Same A y x from fun h => ha (same_symm h))]
    exact symm _ _

/-- Every edge of the family, with one and the same choice of pinned block. -/
theorem simultaneous {A E : ι → Prop} {u : Word ι} {c : Paint ι C}
    {v : I → Word ι} (hs : Shared A E u c) (h : Allowed A E v) :
    ∃ S, (S = A ∨ S = E) ∧ Flat S v ∧
      ∀ i j, glue A E u c (v i) (v j) =
        c (pin S u (v i)) (pin S u (v j)) := by
  rcases one_block_constant h with ha | he
  · exact ⟨A, Or.inl rfl, ha, fun i j => if_pos (ha i j)⟩
  · refine ⟨E, Or.inr rfl, he, ?_⟩
    intro i j
    unfold glue
    split
    · exact hs _ _ ‹_› (he i j)
    · rfl

def Rect (v : Fin 4 → Word ι) : Prop :=
  Function.Injective v ∧ ∀ i, (v 0 i).toNat + (v 3 i).toNat =
    (v 1 i).toNat + (v 2 i).toNat

theorem pin_rect {v : Fin 4 → Word ι} {S : ι → Prop} (u : Word ι)
    (hr : Rect v) (hf : Flat S v) : Rect (fun j => pin S u (v j)) := by
  constructor
  · intro j k hjk
    apply hr.1
    funext i
    by_cases hi : S i
    · exact hf j k i hi
    · simpa [pin, hi] using congrFun hjk i
  · intro i
    by_cases hi : S i
    · simp [pin, hi]
    · simpa [pin, hi] using hr.2 i

def Mono (c : Paint ι C) (v : Fin 4 → Word ι) : Prop :=
  ∃ b, ∀ i j, i ≠ j → c (v i) (v j) = b

theorem avoid_glued {A E : ι → Prop} {u : Word ι} {c : Paint ι C}
    (hs : Shared A E u c)
    (avoid : ∀ w, Rect w → ¬ Mono c w) {v : Fin 4 → Word ι}
    (hr : Rect v) (h : Allowed A E v) : ¬ Mono (glue A E u c) v := by
  obtain ⟨S, _, hf, edges⟩ := simultaneous hs h
  rintro ⟨b, hb⟩
  exact avoid _ (pin_rect u hr hf)
    ⟨b, fun i j hij => (edges i j).symm.trans (hb i j hij)⟩

#print axioms one_block_constant
#print axioms shared_of_rules
#print axioms glue_symmetric
#print axioms simultaneous
#print axioms pin_rect
#print axioms avoid_glued
end Graham.WingGlue
