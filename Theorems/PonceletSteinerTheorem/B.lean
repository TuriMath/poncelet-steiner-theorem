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
* non-degeneracy (issue notes, amended 2026-12-06 by Hilbert; implicit in the classical
  theorem) "S ∪ {O} is not contained in any single line" → `NotOnOneLine (insert O S)`:
  no line through two distinct points `a ≠ b` contains every point of `insert O S`.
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

/-- No single line (through two distinct points `a ≠ b`) contains every point of `P`. -/
def NotOnOneLine (P : Set (ℝ × ℝ)) : Prop :=
  ¬ ∃ a b : ℝ × ℝ, a ≠ b ∧ ∀ x ∈ P, OnLine a b x

/-- Points constructible from `S` and the circle `(O, r)`: those in every closed set. -/
def Constructible (compass : Bool) (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | ∀ T, Closed compass S O r T → x ∈ T}

/-- **Poncelet–Steiner.** Given any set of points `S` and a circle with centre `O` and
radius `r > 0`, such that `S ∪ {O}` does not lie on one line, the points constructible
with straightedge and compass are exactly the points constructible with straightedge alone (plus the given circle). -/
def Statement : Prop :=
  ∀ (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ), 0 < r → NotOnOneLine (insert O S) →
    Constructible true S O r = Constructible false S O r

/-! ## Sanity section -/

/-- `{O, (1,0), (0,1)}` with `O = (0,0)` is not on one line: a line through `O` and
`(1,0)` is the x-axis (it misses `(0,1)`); written out, the two cross products force
`b - a = 0`. -/
theorem notOnOneLine_example : NotOnOneLine (insert ((0 : ℝ), (0 : ℝ)) {(1, 0), (0, 1)}) := by
  rintro ⟨a, b, hab, h⟩
  have h0 := h (0, 0) (by simp)
  have h1 := h (1, 0) (by simp)
  have h2 := h (0, 1) (by simp)
  simp only [OnLine] at h0 h1 h2
  apply hab
  ext <;> nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]

/-- The hypotheses can all hold at once, and closed sets exist (`Set.univ`). -/
example : ∃ (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ), 0 < r ∧ NotOnOneLine (insert O S) ∧
    Closed true S O r Set.univ ∧ Closed false S O r Set.univ :=
  ⟨{(1, 0), (0, 1)}, (0, 0), 1, one_pos, notOnOneLine_example,
    ⟨by simp, trivial, by simp, by simp, by simp⟩, ⟨by simp, trivial, by simp, by simp, by simp⟩⟩

/-- The non-degeneracy hypothesis is not vacuous: `S = {(2,0)}` with `O = (0,0)` lies on
the x-axis, so it fails `NotOnOneLine`. -/
example : ¬ NotOnOneLine (insert ((0 : ℝ), (0 : ℝ)) {(2, 0)}) := by
  intro h; apply h
  exact ⟨(0, 0), (1, 0), by simp, by rintro x (rfl | rfl) <;> simp [OnLine]⟩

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

/-- Why the hypothesis is needed: for the degenerate `S = {(2,0)}`, unit circle at the
origin, the two sets differ. The x-axis `{p | p.2 = 0}` is straightedge-closed, but the
compass circle centred `(1,0)` through `O` meets `Γ` at `(1/2, √3/2)`, off the axis. -/
example : Constructible true {(2, 0)} (0, 0) 1 ≠ Constructible false {(2, 0)} (0, 0) 1 := by
  intro key
  have hT : Closed false {(2, 0)} (0, 0) 1 {p | p.2 = 0} := by
    refine ⟨by simp, rfl, ?_, ?_, ?_⟩
    · intro a ha b hb c hc d hd hab hcd hnd x _ _
      exfalso; apply hnd
      simp only [Set.mem_ofPred_eq] at ha hb hc hd
      constructor <;> simp [OnLine, ha, hb, hc, hd]
    · intro a ha b hb hab c ρ hcρ x hx _
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      simp only [OnLine, ha, hb, sub_zero, zero_mul] at hx
      have : b.1 - a.1 ≠ 0 := by
        intro h0; apply hab; exact Prod.ext (by linarith) (by rw [ha, hb])
      simpa [this] using hx
    · intro c₁ ρ₁ h₁ c₂ ρ₂ h₂ hne
      simp only [CircleOK, Bool.false_eq_true, false_and, or_false] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
      exact absurd rfl hne
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hP : ((1/2 : ℝ), Real.sqrt 3 / 2) ∈ Constructible true {(2, 0)} (0, 0) 1 := by
    intro T hT'
    have h2 : ((2 : ℝ), (0 : ℝ)) ∈ T := hT'.given rfl
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ T :=
      hT'.line_circle (0, 0) hT'.centre (2, 0) h2 (by simp) (0, 0) (1 ^ 2) (Or.inl ⟨rfl, rfl⟩)
        (1, 0) (by simp [OnLine]) (by norm_num [sqd])
    refine hT'.circle_circle (0, 0) (1 ^ 2) (Or.inl ⟨rfl, rfl⟩) (1, 0) 1
      (Or.inr ⟨rfl, h1, (0, 0), hT'.centre, by simp, by norm_num [sqd]⟩) (by simp) _ ?_ ?_
    · simp only [sqd]; nlinarith
    · simp only [sqd]; nlinarith
  rw [key] at hP
  have := hP _ hT
  simp at this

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
