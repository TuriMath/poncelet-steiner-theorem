import Mathlib

/-!
# Poncelet–Steiner theorem — statement B (Gauss, blind to A)

Source (Wikipedia, "Poncelet–Steiner theorem", lead; Steiner 1833; Eves 1963, p. 205):
> This result states that whatever can be constructed by straightedge and compass together
> can be constructed by straightedge alone, provided that a single circle and its centre are
> given.

Phrasing chosen here: fully elementary coordinates. The plane is `ℝ × ℝ`, distances are
the explicit squared Euclidean distance `sqd`, lines are given by a cross-product equation,
circles by (centre, squared radius). The constructible set is the *intersection of all
closed sets* (not an inductive predicate).

## Mapping, source → Lean
* "the plane" → points `ℝ × ℝ`; Euclidean distance via `sqd p q = (p.1-q.1)^2 + (p.2-q.2)^2`.
* "given points" → an arbitrary `S : Set (ℝ × ℝ)` (no finiteness, no general position).
* "a single circle and its centre are given" → centre `O`, radius `r` with `0 < r`;
  `O` is a given point (`O ∈ T` in `Closed`), and `Γ = (O, r^2)` is always drawable.
* "straightedge" → line through two distinct obtained points `a ≠ b` (`OnLine a b`).
* "compass" (collapsing) → circle with obtained centre `c` through obtained `p ≠ c`,
  i.e. `(c, sqd c p)`; allowed only when `compass = true` (`CircleOK`).
* "constructed" → new points are intersections of: two distinct drawn lines
  (`line_line`), a drawn line and a drawn circle (`line_circle`), two distinct drawn
  circles (`circle_circle`); `Closed compass S O r T` says `T` is closed under these.
* "whatever can be constructed by …" → `Constructible compass S O r` = the points lying in
  every closed set (the smallest closed set).
* "by straightedge and compass together" → `compass = true`;
  "by straightedge alone (+ the circle)" → `compass = false`.
* "whatever … can be constructed … can be constructed …" → the two sets are equal
  (the inclusion `false ⊆ true` is the trivial half; see the sanity section).
-/

namespace TuriMath.PonceletSteinerTheorem.B

/-- Squared Euclidean distance in the plane `ℝ × ℝ`. -/
def sqd (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `x` lies on the line through `a` and `b` (meaningful when `a ≠ b`):
the cross product of `b - a` and `x - a` vanishes. -/
def OnLine (a b x : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) = 0

/-- The circle with centre `c` and squared radius `ρ` may be used given the obtained
points `T`: it is the given circle `Γ = (O, r^2)`, or (only if the compass is allowed) it
is drawn with an obtained centre `c` through an obtained point `p ≠ c`. -/
def CircleOK (compass : Bool) (O : ℝ × ℝ) (r : ℝ) (T : Set (ℝ × ℝ)) (c : ℝ × ℝ) (ρ : ℝ) :
    Prop :=
  (c = O ∧ ρ = r ^ 2) ∨ (compass = true ∧ c ∈ T ∧ ∃ p ∈ T, p ≠ c ∧ ρ = sqd c p)

/-- `T` contains the given data and is closed under taking intersection points of
drawn lines and usable circles. -/
structure Closed (compass : Bool) (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ)
    (T : Set (ℝ × ℝ)) : Prop where
  given : S ⊆ T
  centre : O ∈ T
  /-- two distinct drawn lines `ab`, `cd` (distinct: `c`, `d` not both on `ab`). -/
  line_line : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → c ≠ d →
    ¬ (OnLine a b c ∧ OnLine a b d) → ∀ x, OnLine a b x → OnLine c d x → x ∈ T
  /-- a drawn line `ab` and a usable circle `(c, ρ)`. -/
  line_circle : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ c ρ, CircleOK compass O r T c ρ →
    ∀ x, OnLine a b x → sqd c x = ρ → x ∈ T
  /-- two distinct usable circles (positive-radius circles are equal iff centre and
  radius agree). -/
  circle_circle : ∀ c₁ ρ₁, CircleOK compass O r T c₁ ρ₁ → ∀ c₂ ρ₂, CircleOK compass O r T c₂ ρ₂ →
    (c₁, ρ₁) ≠ (c₂, ρ₂) → ∀ x, sqd c₁ x = ρ₁ → sqd c₂ x = ρ₂ → x ∈ T

/-- Points constructible from `S` and the circle `(O, r)`: those in every closed set. -/
def Constructible (compass : Bool) (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | ∀ T, Closed compass S O r T → x ∈ T}

/-- **Poncelet–Steiner.** Given any set of points `S` and a circle with centre `O` and
radius `r > 0`, the points constructible with straightedge and compass are exactly the
points constructible with straightedge alone (plus the given circle). -/
def Statement : Prop :=
  ∀ (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ), 0 < r →
    Constructible true S O r = Constructible false S O r

/-! ## Sanity section -/

/-- The hypotheses can all hold at once, and closed sets exist (`Set.univ`). -/
example : ∃ (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ), 0 < r ∧
    Closed true S O r Set.univ ∧ Closed false S O r Set.univ :=
  ⟨∅, (0, 0), 1, one_pos,
    ⟨by simp, trivial, by simp, by simp, by simp⟩, ⟨by simp, trivial, by simp, by simp, by simp⟩⟩

/-- The trivial half: a compass-closed set is straightedge-closed, so straightedge-only
points are straightedge-and-compass points. -/
example (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ) :
    Constructible false S O r ⊆ Constructible true S O r := by
  intro x hx T hT
  have mono : ∀ c ρ, CircleOK false O r T c ρ → CircleOK true O r T c ρ := by
    intro c ρ h
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · exact absurd h (by decide)
  exact hx T ⟨hT.given, hT.centre, hT.line_line,
    fun a ha b hb hab c ρ h => hT.line_circle a ha b hb hab c ρ (mono c ρ h),
    fun c₁ ρ₁ h₁ c₂ ρ₂ h₂ => hT.circle_circle c₁ ρ₁ (mono _ _ h₁) c₂ ρ₂ (mono _ _ h₂)⟩

/-! ### Concrete checks -/

/-- Unit circle at the origin, `S = {(1,0)}`: the line through `O` and `(1,0)` (the x-axis)
meets `Γ` at `(-1,0)`, so `(-1,0)` is constructible with straightedge alone. -/
example : ((-1 : ℝ), (0 : ℝ)) ∈ Constructible false {(1, 0)} (0, 0) 1 := by
  intro T hT
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ T := hT.given rfl
  refine hT.line_circle (0, 0) hT.centre (1, 0) h1 (by simp) (0, 0) (1 ^ 2) (Or.inl ⟨rfl, rfl⟩)
    _ ?_ ?_ <;> simp [OnLine, sqd]

/-- Circle of radius 5 at the origin, `S = {(6,0), (6,5)}`: the compass circle centred
`(6,0)` through `(6,5)` (radius 5) meets `Γ` at `(3,4)`: 3² + 4² = 25 and 3² + 4² = 25
(as `(3-6)² + 4² = 25`). So `(3,4)` is a straightedge-and-compass point. -/
example : ((3 : ℝ), (4 : ℝ)) ∈ Constructible true {(6, 0), (6, 5)} (0, 0) 5 := by
  intro T hT
  have h60 : ((6 : ℝ), (0 : ℝ)) ∈ T := hT.given (by simp)
  have h65 : ((6 : ℝ), (5 : ℝ)) ∈ T := hT.given (by simp)
  refine hT.circle_circle (0, 0) (5 ^ 2) (Or.inl ⟨rfl, rfl⟩) (6, 0) 25
    (Or.inr ⟨rfl, h60, (6, 5), h65, by simp, by norm_num [sqd]⟩) ?_ _ ?_ ?_
  · simp
  · norm_num [sqd]
  · norm_num [sqd]

/-- With no given points besides `O`, no line can be drawn and only one circle is
usable, so with straightedge alone nothing new arises: `{O}` is closed, and `(1,0)` is
not constructible. -/
example : ((1 : ℝ), (0 : ℝ)) ∉ Constructible false ∅ (0, 0) 1 := by
  intro h
  have hc : Closed false ∅ (0, 0) 1 {(0, 0)} := by
    refine ⟨by simp, rfl, ?_, ?_, ?_⟩
    · intro a ha b hb _ _ _ _ hab; simp_all
    · intro a ha b hb hab; simp_all
    · intro c₁ ρ₁ h₁ c₂ ρ₂ h₂ hne
      simp only [CircleOK, Bool.false_eq_true, false_and, or_false] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
      exact absurd rfl hne
  have := h _ hc
  simp at this

end TuriMath.PonceletSteinerTheorem.B
