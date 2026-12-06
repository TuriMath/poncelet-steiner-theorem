import Mathlib

/-!
# Poncelet–Steiner theorem: statement A (Noether)

Source (Wikipedia, "Poncelet–Steiner theorem", lead; Steiner 1833; Eves 1963, p. 205):
> This result states that whatever can be constructed by straightedge and compass together can
> be constructed by straightedge alone, provided that a single circle and its centre are given.
-/

namespace TuriMath.PonceletSteinerTheorem.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A compass circle drawable from the points `K`: centre `c ∈ K`, passing through `p ∈ K`,
`p ≠ c` (collapsing compass, as in Euclid). -/
def IsCompassCircle (K : Set Plane) (s : Sphere Plane) : Prop :=
  ∃ c ∈ K, ∃ p ∈ K, c ≠ p ∧ s.center = c ∧ s.radius = dist p c

/-- The circles available from the points `K`: the given circle `Γ` always; compass circles too
when `compass = true`. -/
def IsDrawnCircle (compass : Bool) (Γ : Sphere Plane) (K : Set Plane) (s : Sphere Plane) :
    Prop :=
  s = Γ ∨ (compass = true ∧ IsCompassCircle K s)

/-- `K` is closed under taking intersection points of: two distinct lines through points of `K`;
a line through points of `K` and a drawn circle; two distinct drawn circles. -/
def IsClosed (compass : Bool) (Γ : Sphere Plane) (K : Set Plane) : Prop :=
  (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ d ∈ K, a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
      ∀ x, x ∈ line[ℝ, a, b] → x ∈ line[ℝ, c, d] → x ∈ K) ∧
  (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ s, IsDrawnCircle compass Γ K s →
      ∀ x, x ∈ line[ℝ, a, b] → x ∈ s → x ∈ K) ∧
  (∀ s t, IsDrawnCircle compass Γ K s → IsDrawnCircle compass Γ K t → s ≠ t →
      ∀ x, x ∈ s → x ∈ t → x ∈ K)

/-- The constructible points: the smallest set containing the given points `S` and the centre of
`Γ`, closed under the allowed intersections. `compass = true`: straightedge and compass;
`compass = false`: straightedge alone (plus the fixed circle `Γ`). -/
def Constructible (compass : Bool) (S : Set Plane) (Γ : Sphere Plane) : Set Plane :=
  ⋂₀ {K | insert Γ.center S ⊆ K ∧ IsClosed compass Γ K}

/-- **Poncelet–Steiner theorem.**

Mapping (source → Lean):
* "whatever can be constructed by straightedge and compass together" → `Constructible true S Γ`
* "can be constructed by straightedge alone" → `Constructible false S Γ` (only lines and `Γ`)
* "can be constructed … can be constructed" → the two sets are equal (`⊇` is trivial)
* "a single circle and its centre are given" → `Γ : Sphere Plane`, `0 < Γ.radius`; the centre
  `Γ.center` is a given point, and `Γ` counts as drawn in both settings
* the given points of the construction problem → an arbitrary `S : Set Plane`
* "S ∪ {O} is not contained in any single line" (non-degeneracy hypothesis, issue notes as
  amended by Hilbert 2026-12-06) → `¬ Collinear ℝ (insert Γ.center S)`. Without it the equality
  is false (`S = {p}`, `p ≠ Γ.center`: straightedge stays on the line `Γ.center p`, compass leaves it).
-/
def Statement : Prop :=
  ∀ (S : Set Plane) (Γ : Sphere Plane), 0 < Γ.radius →
    ¬ Collinear ℝ (insert Γ.center S) →
    Constructible true S Γ = Constructible false S Γ

/-! ## Sanity: the hypotheses can hold together -/

example : ∃ (S : Set Plane) (Γ : Sphere Plane), 0 < Γ.radius ∧
    ¬ Collinear ℝ (insert Γ.center S) := by
  refine ⟨{EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}, ⟨0, 1⟩, one_pos, ?_⟩
  rw [collinear_iff_of_mem (p₀ := (0 : Plane)) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨t, ht⟩ := hv (EuclideanSpace.single 1 1) (by simp)
  have h1 := congrArg (· 0) hr
  have h2 := congrArg (· 1) hr
  have h3 := congrArg (· 0) ht
  have h4 := congrArg (· 1) ht
  simp at h1 h2 h3 h4
  -- h1 : 1 = r * v 0, h2 : r = 0 ∨ v 1 = 0, h3 : t = 0 ∨ v 0 = 0, h4 : 1 = t * v 1
  rcases h2 with h2 | h2
  · rw [h2, zero_mul] at h1; exact one_ne_zero h1
  · rcases h3 with h3 | h3
    · rw [h3, zero_mul] at h4; exact one_ne_zero h4
    · rw [h3, mul_zero] at h1; exact one_ne_zero h1


/-- The definitions are not vacuous: the centre is always constructible. -/
example (S : Set Plane) (Γ : Sphere Plane) (b : Bool) : Γ.center ∈ Constructible b S Γ :=
  Set.mem_sInter.2 fun _ hK => hK.1 (Set.mem_insert _ _)

end TuriMath.PonceletSteinerTheorem.A
