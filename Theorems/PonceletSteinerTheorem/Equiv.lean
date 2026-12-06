import Theorems.PonceletSteinerTheorem.A
import Theorems.PonceletSteinerTheorem.B

/-!
# Poncelet–Steiner theorem: A ↔ B (Euler)

Both statements are matched through the linear isomorphism `e : ℝ × ℝ ≃ₗ[ℝ] Plane`,
`(x, y) ↦ !₂[x, y]`. Under `e`:
* squared distance `sqd` ↔ `dist ^ 2`,
* `OnLine a b` ↔ membership in `line[ℝ, e a, e b]`,
* B's circles `(c, ρ)` ↔ A's spheres `⟨e c, √ρ⟩` (all drawn radii are `≥ 0`),
* `NotOnOneLine` ↔ `¬ Collinear`,
* a set `K` is A-closed iff `e ⁻¹' K` is B-closed, so the constructible sets correspond.
Neither statement is proved here; each direction uses the other as its hypothesis.
-/

namespace TuriMath.PonceletSteinerTheorem

open EuclideanGeometry

/-- Coordinates: `ℝ × ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e : (ℝ × ℝ) ≃ₗ[ℝ] A.Plane where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun x := (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp

@[simp] lemma e_apply_zero (p : ℝ × ℝ) : e p 0 = p.1 := rfl
@[simp] lemma e_apply_one (p : ℝ × ℝ) : e p 1 = p.2 := rfl

lemma dist_e_sq (p q : ℝ × ℝ) : dist (e p) (e q) ^ 2 = B.sqd q p := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [e_apply_zero, e_apply_one, Real.dist_eq, sq_abs, B.sqd]
  ring

lemma onLine_iff {a b : ℝ × ℝ} (hab : a ≠ b) (x : ℝ × ℝ) :
    B.OnLine a b x ↔ ∃ t : ℝ, a + t • (b - a) = x := by
  unfold B.OnLine
  constructor
  · intro h
    by_cases h1 : b.1 - a.1 = 0
    · have h2 : b.2 - a.2 ≠ 0 := by
        intro h2; apply hab; ext <;> linarith
      refine ⟨(x.2 - a.2) / (b.2 - a.2), ?_⟩
      have : x.1 - a.1 = 0 := by
        have := h; rw [h1] at this
        rcases mul_eq_zero.1 (by linarith : (b.2 - a.2) * (x.1 - a.1) = 0) with h | h
        · exact absurd h h2
        · exact h
      ext <;> simp <;> field_simp <;> linarith
    · refine ⟨(x.1 - a.1) / (b.1 - a.1), ?_⟩
      ext <;> simp <;> field_simp
      · ring
      · linarith
  · rintro ⟨t, rfl⟩; simp; ring

lemma mem_line_e (a b x : ℝ × ℝ) :
    e x ∈ line[ℝ, e a, e b] ↔ ∃ t : ℝ, a + t • (b - a) = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun t => ?_
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← map_sub, ← map_smul, ← map_add,
    add_comm, e.injective.eq_iff]

lemma mem_line_e_iff {a b : ℝ × ℝ} (hab : a ≠ b) (x : ℝ × ℝ) :
    e x ∈ line[ℝ, e a, e b] ↔ B.OnLine a b x := by
  rw [mem_line_e, onLine_iff hab]

lemma line_eq_iff {a b c d : ℝ × ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    line[ℝ, e a, e b] = line[ℝ, e c, e d] ↔ B.OnLine a b c ∧ B.OnLine a b d := by
  rw [← mem_line_e_iff hab, ← mem_line_e_iff hab]
  constructor
  · intro h
    rw [h]
    exact ⟨left_mem_affineSpan_pair _ _ _, right_mem_affineSpan_pair _ _ _⟩
  · rintro ⟨hc, hd⟩
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hc hd
      (e.injective.ne hcd)).symm

lemma mem_sphere_e {s : Sphere A.Plane} (hs : 0 ≤ s.radius) (x : ℝ × ℝ) :
    e x ∈ s ↔ B.sqd (e.symm s.center) x = s.radius ^ 2 := by
  rw [EuclideanGeometry.mem_sphere, ← dist_e_sq, LinearEquiv.apply_symm_apply]
  constructor
  · intro h; rw [h]
  · intro h
    exact (pow_left_inj₀ dist_nonneg hs two_ne_zero).1 h

lemma sphere_eq_iff {s t : Sphere A.Plane} (hs : 0 ≤ s.radius) (ht : 0 ≤ t.radius) :
    s = t ↔ (e.symm s.center, s.radius ^ 2) = (e.symm t.center, t.radius ^ 2) := by
  constructor
  · rintro rfl; rfl
  · intro h
    simp only [Prod.mk.injEq, e.symm.injective.eq_iff] at h
    exact Sphere.ext h.1 ((pow_left_inj₀ hs ht two_ne_zero).1 h.2)

lemma sqd_comm (p q : ℝ × ℝ) : B.sqd p q = B.sqd q p := by unfold B.sqd; ring

section transfer

variable (comp : Bool) (S : Set (ℝ × ℝ)) (O : ℝ × ℝ) (r : ℝ)

/-- A drawn circle in A gives a usable circle in B. -/
lemma circle_A_to_B (hr : 0 ≤ r) (K : Set A.Plane) (s : Sphere A.Plane)
    (hs : A.IsDrawnCircle comp ⟨e O, r⟩ K s) :
    B.CircleOK comp O r (e ⁻¹' K) (e.symm s.center) (s.radius ^ 2) ∧ 0 ≤ s.radius := by
  rcases hs with rfl | ⟨hc, c, hcK, p, hpK, hcp, hsc, hsr⟩
  · exact ⟨Or.inl ⟨by simp, rfl⟩, hr⟩
  · refine ⟨Or.inr ⟨hc, ?_, e.symm p, ?_, ?_, ?_⟩, ?_⟩
    · simpa [hsc] using hcK
    · simpa using hpK
    · rw [hsc]; exact fun h => hcp (e.symm.injective h).symm
    · rw [hsr, hsc, sqd_comm, ← dist_e_sq]; simp [dist_comm]
    · rw [hsr]; exact dist_nonneg

/-- A usable circle in B gives a drawn circle in A. -/
lemma circle_B_to_A (hr : 0 ≤ r) (K : Set A.Plane) (c : ℝ × ℝ) (ρ : ℝ)
    (h : B.CircleOK comp O r (e ⁻¹' K) c ρ) :
    ∃ s : Sphere A.Plane, A.IsDrawnCircle comp ⟨e O, r⟩ K s ∧ s.center = e c ∧
      s.radius ^ 2 = ρ ∧ 0 ≤ s.radius := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hc, hcK, p, hpK, hpc, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl, rfl, hr⟩
  · refine ⟨⟨e c, dist (e p) (e c)⟩, Or.inr ⟨hc, e c, hcK, e p, hpK,
      fun h => hpc (e.injective h).symm, rfl, rfl⟩, rfl, ?_, dist_nonneg⟩
    rw [dist_e_sq]

/-- `K` is A-closed (and contains the given points) iff `e ⁻¹' K` is B-closed. -/
lemma closed_iff (hr : 0 ≤ r) (K : Set A.Plane) :
    (insert (⟨e O, r⟩ : Sphere A.Plane).center (e '' S) ⊆ K ∧
      A.IsClosed comp ⟨e O, r⟩ K) ↔ B.Closed comp S O r (e ⁻¹' K) := by
  constructor
  · rintro ⟨hsub, hLL, hLC, hCC⟩
    refine ⟨fun p hp => hsub (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩),
      hsub (Set.mem_insert _ _), ?_, ?_, ?_⟩
    · intro a ha b hb c hc d hd hab hcd hnot x hx1 hx2
      refine hLL _ ha _ hb _ hc _ hd (e.injective.ne hab) (e.injective.ne hcd) ?_ _
        ((mem_line_e_iff hab x).2 hx1) ((mem_line_e_iff hcd x).2 hx2)
      rwa [Ne, line_eq_iff hab hcd]
    · intro a ha b hb hab c ρ hcirc x hx hcx
      obtain ⟨s, hs, hsc, hsr, hs0⟩ := circle_B_to_A comp O r hr K c ρ hcirc
      refine hLC _ ha _ hb (e.injective.ne hab) s hs _ ((mem_line_e_iff hab x).2 hx) ?_
      rw [mem_sphere_e hs0, hsc, hsr, LinearEquiv.symm_apply_apply]; exact hcx
    · intro c₁ ρ₁ h₁ c₂ ρ₂ h₂ hne x hx1 hx2
      obtain ⟨s, hs, hsc, hsr, hs0⟩ := circle_B_to_A comp O r hr K c₁ ρ₁ h₁
      obtain ⟨t, ht, htc, htr, ht0⟩ := circle_B_to_A comp O r hr K c₂ ρ₂ h₂
      refine hCC s t hs ht ?_ _ ?_ ?_
      · rw [Ne, sphere_eq_iff hs0 ht0, hsc, hsr, htc, htr]
        simpa using hne
      · rw [mem_sphere_e hs0, hsc, hsr, LinearEquiv.symm_apply_apply]; exact hx1
      · rw [mem_sphere_e ht0, htc, htr, LinearEquiv.symm_apply_apply]; exact hx2
  · intro hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro y (rfl | ⟨p, hp, rfl⟩)
      · exact hT.centre
      · exact hT.given hp
    · intro A' hA B' hB C' hC D' hD hAB hCD hne X hX1 hX2
      obtain ⟨a, rfl⟩ := e.surjective A'
      obtain ⟨b, rfl⟩ := e.surjective B'
      obtain ⟨c, rfl⟩ := e.surjective C'
      obtain ⟨d, rfl⟩ := e.surjective D'
      obtain ⟨x, rfl⟩ := e.surjective X
      have hab : a ≠ b := fun h => hAB (by rw [h])
      have hcd : c ≠ d := fun h => hCD (by rw [h])
      refine hT.line_line a hA b hB c hC d hD hab hcd ?_ x
        ((mem_line_e_iff hab x).1 hX1) ((mem_line_e_iff hcd x).1 hX2)
      rwa [← line_eq_iff hab hcd]
    · intro A' hA B' hB hAB s hs X hX hXs
      obtain ⟨a, rfl⟩ := e.surjective A'
      obtain ⟨b, rfl⟩ := e.surjective B'
      obtain ⟨x, rfl⟩ := e.surjective X
      have hab : a ≠ b := fun h => hAB (by rw [h])
      obtain ⟨hc, hs0⟩ := circle_A_to_B comp O r hr K s hs
      exact hT.line_circle a hA b hB hab _ _ hc x ((mem_line_e_iff hab x).1 hX)
        ((mem_sphere_e hs0 x).1 hXs)
    · intro s t hs ht hne X hXs hXt
      obtain ⟨x, rfl⟩ := e.surjective X
      obtain ⟨hcs, hs0⟩ := circle_A_to_B comp O r hr K s hs
      obtain ⟨hct, ht0⟩ := circle_A_to_B comp O r hr K t ht
      exact hT.circle_circle _ _ hcs _ _ hct (by rwa [Ne, ← sphere_eq_iff hs0 ht0]) x
        ((mem_sphere_e hs0 x).1 hXs) ((mem_sphere_e ht0 x).1 hXt)

lemma constructible_eq (hr : 0 ≤ r) :
    B.Constructible comp S O r = e ⁻¹' A.Constructible comp (e '' S) ⟨e O, r⟩ := by
  ext x
  simp only [B.Constructible, Set.mem_ofPred_eq, Set.mem_preimage, A.Constructible,
    Set.mem_sInter]
  constructor
  · intro h K hK
    exact h _ ((closed_iff comp S O r hr K).1 hK)
  · intro h T hT
    have hK := (closed_iff comp S O r hr (e '' T)).2
      (by rwa [Set.preimage_image_eq _ e.injective])
    obtain ⟨y, hy, hyx⟩ := h _ hK
    rwa [← e.injective hyx]

end transfer

lemma collinear_iff (P : Set (ℝ × ℝ)) : Collinear ℝ (e '' P) ↔ ¬ B.NotOnOneLine P := by
  rw [collinear_iff_exists_forall_eq_smul_vadd, B.NotOnOneLine, not_not]
  constructor
  · rintro ⟨p₀, v, hv⟩
    obtain ⟨q, rfl⟩ := e.surjective p₀
    obtain ⟨w, rfl⟩ := e.surjective v
    have hP : ∀ p ∈ P, ∃ t : ℝ, q + t • w = p := by
      intro p hp
      obtain ⟨t, ht⟩ := hv (e p) ⟨p, hp, rfl⟩
      refine ⟨t, e.injective ?_⟩
      rw [ht, vadd_eq_add, map_add, map_smul, add_comm]
    by_cases hw : w = 0
    · refine ⟨q, q + (1, 0), by simp, fun x hx => ?_⟩
      obtain ⟨t, rfl⟩ := hP x hx
      simp [hw, B.OnLine]
    · refine ⟨q, q + w, by simpa using hw, fun x hx => ?_⟩
      rw [onLine_iff (by simpa using hw)]
      obtain ⟨t, rfl⟩ := hP x hx
      exact ⟨t, by simp⟩
  · rintro ⟨a, b, hab, h⟩
    refine ⟨e a, e (b - a), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, rfl⟩ := (onLine_iff hab p).1 (h p hp)
    exact ⟨t, by rw [vadd_eq_add, map_add, map_smul, add_comm]⟩

/-- **A ↔ B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA S O r hr hn
    have hcol : ¬ Collinear ℝ (insert (⟨e O, r⟩ : Sphere A.Plane).center (e '' S)) := by
      rw [show (⟨e O, r⟩ : Sphere A.Plane).center = e O from rfl, ← Set.image_insert_eq,
        collinear_iff, not_not]
      exact hn
    rw [constructible_eq true S O r hr.le, constructible_eq false S O r hr.le,
      hA (e '' S) ⟨e O, r⟩ hr hcol]
  · intro hB S Γ hr hcol
    obtain ⟨c, r⟩ := Γ
    obtain ⟨O, rfl⟩ := e.surjective c
    obtain ⟨S', rfl⟩ : ∃ S', S = e '' S' :=
      ⟨e ⁻¹' S, (Set.image_preimage_eq S e.surjective).symm⟩
    have hn : B.NotOnOneLine (insert O S') := by
      rw [← not_not (a := B.NotOnOneLine _), ← collinear_iff, Set.image_insert_eq]
      exact hcol
    have h := hB S' O r hr hn
    rw [constructible_eq true S' O r hr.le, constructible_eq false S' O r hr.le] at h
    rw [← Set.image_preimage_eq (A.Constructible true _ _) e.surjective,
      ← Set.image_preimage_eq (A.Constructible false _ _) e.surjective, h]

end TuriMath.PonceletSteinerTheorem
