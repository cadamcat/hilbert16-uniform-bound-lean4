import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransport
import Hilbert16.AdditiveA.Pending.DirectionBounds
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborCombine
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.NeighborPath
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SegmentNorm
import Hilbert16.AdditiveA.Pending.SegmentRe
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveA.Pending.TransformQuadratic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Comparison of the lateral entries of two neighboring outer anchors

For outer anchors `R ≤ R'` the two graphs solve the same equation on the
polygon of `R`. Their difference is transported from the vertex side of the
graph, where both are merely bounded, along the real axis and around the inner
obstacle; relative to the exponential of a primitive of the diagonal
coefficient it changes only by powers of `R`, while that exponential decays at
rate `3/4` along the real legs. The fiber changes are compared along the
linearized characteristics, which decay in the opposite direction: at the far
end their nonlinear parts are quadratic in the characteristic, and the
characteristics of the two anchors differ by the integral of the slope
difference, which is controlled by the graph difference.
Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The state Lipschitz constant of the field. -/
def neighborC (S : AdditiveASpec) : ℝ := 2 * S.field.bound / S.stateRadius

/-- The Lipschitz constant of the state slope on the quarter state disk. -/
def neighborCs (S : AdditiveASpec) : ℝ := 16 * S.field.bound / S.stateRadius ^ 2

/-- The polynomial loss along the comparison path. -/
def neighborLoss (S : AdditiveASpec) (R : ℝ) : ℝ :=
  (8 * R) ^ (2 * neighborC S) * Real.exp (8 * neighborC S)

theorem neighborC_nonneg (S : AdditiveASpec) : 0 ≤ neighborC S := by
  unfold neighborC
  exact div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
    S.stateRadius_positive.le

theorem neighborCs_nonneg (S : AdditiveASpec) : 0 ≤ neighborCs S := by
  unfold neighborCs
  exact div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) (sq_nonneg _)

theorem neighborLipschitz_eq (S : AdditiveASpec) :
    neighborLipschitz (additiveARoomData S) = neighborC S := by
  unfold neighborLipschitz neighborC additiveARoomData
  simp only
  rw [max_eq_left (div_nonneg S.field.bound_positive.le S.stateRadius_positive.le)]
  ring

theorem one_le_neighborLoss (S : AdditiveASpec) {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ neighborLoss S R := by
  unfold neighborLoss
  have h1 : 1 ≤ (8 * R) ^ (2 * neighborC S) :=
    Real.one_le_rpow (by linarith) (by have := neighborC_nonneg S; positivity)
  have h2 : 1 ≤ Real.exp (8 * neighborC S) :=
    Real.one_le_exp (by have := neighborC_nonneg S; positivity)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Two outer anchors `R ≤ R'`: the graphs and the fiber changes at the radial
points `q ≤ w ≤ R`, on the profile box of `R'`, differ by at most a fixed power
of `R` times `exp (-(21/4) R)`. Source: `06-additive.tex:696–726`. -/
theorem neighbor_fixed_inner {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' w : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hRR : R ≤ R') (hw : w ∈ Icc q R) {z : ℂ} (hz : z ∈ L.geometry.innerRoom upper q R)
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R') :
    ‖L.graph upper q R (z, (w : ℂ), a) - L.graph upper q R' (z, (w : ℂ), a)‖ ≤
        L.stateRadius / 8 * neighborLoss S R * Real.exp (-(21 / 4) * R) ∧
    ∀ u : ℂ, ‖u‖ ≤ neighborFiberFraction (additiveARoomData S) * L.stateRadius →
      ‖L.transform upper q R (z, (w : ℂ), a) u -
          L.transform upper q R' (z, (w : ℂ), a) u‖ ≤
        (L.stateRadius + 11 * L.stateRadius ^ 2 * neighborCs S) * neighborLoss S R ^ 4 * R *
          Real.exp (-(21 / 4) * R) := by
  classical
  set G := L.geometry with hG
  set r := L.stateRadius with hr
  set C := neighborC S with hC
  set Cs := neighborCs S with hCs
  set Γ := neighborLoss S R with hΓ
  have hr0 : 0 < r := L.stateRadius_positive
  have hrS : r < S.stateRadius / 4 := L.stateRadius_small
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hCs0 : 0 ≤ Cs := neighborCs_nonneg S
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR' : 4 * q < R' := by linarith
  have hΓ1 : 1 ≤ Γ := one_le_neighborLoss S hR1
  obtain ⟨hreal, hshort⟩ := neighbor_path_geometry G upper hq1 hR
  obtain ⟨-, -, -, h0U, hmono⟩ := polygon_facts G upper hq0 hR
  set U := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper with hU
  have hUR' : U ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := hmono R' hRR
  have hdomR : U ⊆ G.domain upper q R := fun ζ h =>
    Set.mem_union_left _ (Set.mem_union_left _ h)
  have hdomR' : U ⊆ G.domain upper q R' := fun ζ h =>
    Set.mem_union_left _ (Set.mem_union_left _ (hUR' h))
  have hqU : ((q : ℝ) : ℂ) ∈ U := (hreal q le_rfl (by linarith)).1
  have hqn : ‖((q : ℝ) : ℂ)‖ = q := by simp [abs_of_pos hq0]
  have hinner : z ∈ G.innerRoom upper q R := hz
  have hinner' : z ∈ G.innerRoom upper q R' := ⟨hUR' hz.1, hz.2.1, hz.2.2⟩
  obtain ⟨hboxsub, -⟩ := neighbor_box_facts S L.profileRadius_positive
    L.parameterRadius_positive hR1 hRR
  have haR := hboxsub ha
  set P : ℂ → AdditiveLateralPoint S := fun ζ => (z, ζ, a) with hPdef
  have hP : ∀ ζ ∈ U,
      P ζ ∈ additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q R :=
    fun ζ h => ⟨hinner, hdomR h, haR⟩
  have hP' : ∀ ζ ∈ U,
      P ζ ∈ additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q R' :=
    fun ζ h => ⟨hinner', hdomR' h, ha⟩
  have hPan : AnalyticOnNhd ℂ P U :=
    analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const)
  have hagree := fun ζ (h : ζ ∈ U) =>
    lateral_profiles_agree G S upper hq hR hRR (x := P ζ) hz.1 h
  have hfield := fun ζ (h : ζ ∈ U) => neighbor_field_estimates L hq hR (hP ζ h)
  have hslip := fun ζ (h : ζ ∈ U) => neighbor_slope_lipschitz L hq hR (hP ζ h)
  have hζ0 : ∀ ζ ∈ U, ζ ≠ 0 := fun ζ h h' => h0U (h' ▸ h)
  -- the diagonal coefficient and its primitive
  set Z : ℂ → ℂ := fun ζ =>
    lateralSlowProfiles G S.slow upper q R (P ζ) (Fin.last S.slow.count) with hZdef
  have hZ : ∀ ζ ∈ U, ‖Z ζ‖ ≤ 1 / 4 := fun ζ h => (hfield ζ h).1
  obtain ⟨-, -, hprofan⟩ := slope_entry_analytic L (upper := upper) hq hR
  set μ' : ℂ → ℂ := fun ζ => (S.sign : ℂ) * (1 + Z ζ) with hμ'
  have hZan : AnalyticOnNhd ℂ μ' U := by
    have := (hprofan (Fin.last _)).comp hPan (fun ζ h => hP ζ h)
    exact analyticOnNhd_const.mul (analyticOnNhd_const.add this)
  obtain ⟨μ, hμ⟩ := exists_polygon_primitive G upper hq0 hR hZan
  -- the two graphs and their difference
  set v₁ : ℂ → ℂ := fun ζ => L.graph upper q R (P ζ) with hv₁def
  set v₂ : ℂ → ℂ := fun ζ => L.graph upper q R' (P ζ) with hv₂def
  set E : ℂ → ℂ → ℂ := fun ζ y => additiveAEquation G S upper q R (P ζ) y with hEdef
  have hv₁ : ∀ ζ ∈ U, HasDerivAt v₁ (E ζ (v₁ ζ)) ζ :=
    fun ζ h => L.graph_equation upper q R (P ζ) hq hR (hP ζ h)
  have hv₂ : ∀ ζ ∈ U, HasDerivAt v₂ (E ζ (v₂ ζ)) ζ := by
    intro ζ h
    have h2 := L.graph_equation upper q R' (P ζ) hq hR' (hP' ζ h)
    simp only [hEdef]
    rw [(hagree ζ h).2.2.1]
    exact h2
  have hv₁s : ∀ ζ ∈ U, ‖v₁ ζ‖ ≤ r / 16 :=
    fun ζ h => L.graph_small upper q R (P ζ) hq hR (hP ζ h)
  have hv₂s : ∀ ζ ∈ U, ‖v₂ ζ‖ ≤ r / 16 :=
    fun ζ h => L.graph_small upper q R' (P ζ) hq hR' (hP' ζ h)
  have hE : ∀ ζ ∈ U, ∀ y₁ y₂ : ℂ, ‖y₁‖ ≤ S.stateRadius / 2 → ‖y₂‖ ≤ S.stateRadius / 2 →
      ‖E ζ y₁ - E ζ y₂ - μ' ζ * (y₁ - y₂)‖ ≤ C / ‖ζ‖ * ‖y₁ - y₂‖ := by
    intro ζ h y₁ y₂ h₁ h₂
    have hz := hζ0 ζ h
    have hlip := (hfield ζ h).2.1 y₁ y₂ h₁ h₂
    have heq : E ζ y₁ - E ζ y₂ - μ' ζ * (y₁ - y₂) =
        (additiveAFieldValue G S upper q R (P ζ) y₁ -
          additiveAFieldValue G S upper q R (P ζ) y₂) / ζ := by
      simp only [hEdef, hμ', hZdef, additiveAEquation, hPdef]
      field_simp
      ring
    rw [heq, norm_div]
    have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
    rw [div_le_iff₀ hn]
    calc _ ≤ 2 * S.field.bound / S.stateRadius * ‖y₁ - y₂‖ := hlip
      _ = C / ‖ζ‖ * ‖y₁ - y₂‖ * ‖ζ‖ := by rw [hC, neighborC]; field_simp
  have hhalf : r / 16 ≤ S.stateRadius / 2 := by linarith
  set δ : ℂ → ℂ := fun ζ => v₁ ζ - v₂ ζ with hδdef
  have hδd : ∀ ζ ∈ U, HasDerivAt δ (E ζ (v₁ ζ) - E ζ (v₂ ζ)) ζ :=
    fun ζ h => (hv₁ ζ h).sub (hv₂ ζ h)
  have hδle : ∀ ζ ∈ U, ‖(E ζ (v₁ ζ) - E ζ (v₂ ζ)) - μ' ζ * δ ζ‖ ≤ C / ‖ζ‖ * ‖δ ζ‖ :=
    fun ζ h => hE ζ h _ _ ((hv₁s ζ h).trans hhalf) ((hv₂s ζ h).trans hhalf)
  have hδ0 : ∀ ζ ∈ U, ‖δ ζ‖ ≤ r / 8 := by
    intro ζ h
    calc ‖δ ζ‖ ≤ ‖v₁ ζ‖ + ‖v₂ ζ‖ := norm_sub_le _ _
      _ ≤ r / 8 := by linarith [hv₁s ζ h, hv₂s ζ h]
  -- the linear slopes and their primitives
  obtain ⟨-, hlin₁an, -⟩ := slope_entry_analytic L (upper := upper) hq hR
  obtain ⟨-, hlin₂an, -⟩ := slope_entry_analytic L (upper := upper) hq hR'
  set lam₁ : ℂ → ℂ := fun ζ => additiveALinearSlope G S upper q R (P ζ) (v₁ ζ) with hlam₁def
  set lam₂ : ℂ → ℂ := fun ζ => additiveALinearSlope G S upper q R' (P ζ) (v₂ ζ) with hlam₂def
  obtain ⟨Λ₁, hΛ₁⟩ := exists_polygon_primitive G upper hq0 hR (f := lam₁)
    (hlin₁an.comp hPan (fun ζ h => hP ζ h))
  obtain ⟨Λ₂, hΛ₂⟩ := exists_polygon_primitive G upper hq0 hR (f := lam₂)
    (hlin₂an.comp hPan (fun ζ h => hP' ζ h))
  set sl : ℂ → ℂ → ℂ := fun ζ y => additiveAStateSlope G S upper q R (P ζ) y with hsldef
  have hlam₁ : ∀ ζ ∈ U, lam₁ ζ - μ' ζ = sl ζ (v₁ ζ) / ζ := by
    intro ζ h
    simp only [hlam₁def, hμ', hZdef, hsldef, additiveALinearSlope, hPdef]
    ring
  have hlam₂ : ∀ ζ ∈ U, lam₂ ζ - μ' ζ = sl ζ (v₂ ζ) / ζ := by
    intro ζ h
    simp only [hlam₂def]
    rw [← (hagree ζ h).2.2.2.2]
    simp only [hμ', hZdef, hsldef, additiveALinearSlope, hPdef]
    ring
  have hslb : ∀ ζ ∈ U, ∀ y : ℂ, ‖y‖ ≤ r / 16 → ‖sl ζ y / ζ‖ ≤ C / ‖ζ‖ := by
    intro ζ h y hy
    rw [norm_div]
    have hb := (hfield ζ h).2.2 y (by linarith)
    exact div_le_div_of_nonneg_right (by simpa [hsldef, hC, neighborC] using hb) (norm_nonneg _)
  set θ := neighborFiberFraction (additiveARoomData S) with hθdef
  set Mc := neighborCharacteristicBound (additiveARoomData S) with hMcdef
  have hMc1 : 1 ≤ Mc := by
    have h1 := (neighborRatioBound_spec (neighborLipschitz (additiveARoomData S))
      (by rw [neighborLipschitz_eq]; exact hC0)).1
    have h2 : 1 ≤ Real.exp (8 * neighborLipschitz (additiveARoomData S)) :=
      Real.one_le_exp (by rw [neighborLipschitz_eq]; positivity)
    simp only [hMcdef, neighborCharacteristicBound]
    nlinarith
  have hθMc : θ * Mc = 1 / 4 := by
    simp only [hθdef, neighborFiberFraction, ← hMcdef]; field_simp
  have hθ0 : 0 < θ := by simp only [hθdef, neighborFiberFraction, ← hMcdef]; positivity
  have hθ1 : θ ≤ 1 := by nlinarith
  -- generic assembly along a comparison path `P₀ → w → F`
  have key : ∀ (FP : Set ℂ) (P₀ F : ℂ), FP ⊆ U → (w : ℂ) ∈ FP → F ∈ FP → P₀ ∈ U →
      PathTransport μ μ' C U P₀ (w : ℂ) Γ →
      (μ (w : ℂ) - μ P₀).re ≤ -(21 / 4) * R → (μ F - μ (w : ℂ)).re ≤ -(21 / 4) * R →
      (∀ ζ ∈ FP, (μ ζ - μ (w : ℂ)).re ≤ 0) → (∀ ζ ∈ FP, q / 2 ≤ ‖ζ‖) →
      (∀ V : Set ℂ, V ⊆ U → FP ⊆ V → PathTransport μ μ' C V (w : ℂ) F Γ) →
      (∀ ζ ∈ FP, PathTransport μ μ' C U (w : ℂ) ζ Γ) →
      (∀ f f' : ℂ → ℂ, (∀ ζ ∈ U, HasDerivAt f (f' ζ) ζ) →
        (∀ ζ ∈ U, ‖f' ζ - μ' ζ * f ζ‖ ≤ C / ‖ζ‖ * ‖f ζ‖) → ∀ ζ ∈ FP, ‖f ζ‖ ≤ ‖f (w : ℂ)‖ * Mc) →
      (∀ H H' : ℂ → ℂ, (∀ ζ ∈ U, HasDerivAt H (H' ζ) ζ) → ∀ M : ℝ, 0 ≤ M →
        (∀ ζ ∈ FP, ‖H' ζ‖ ≤ M) → ‖H F - H (w : ℂ)‖ ≤ M * (11 * R)) →
      ‖δ (w : ℂ)‖ ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) ∧
      ∀ u : ℂ, ‖u‖ ≤ θ * r →
        ‖L.transform upper q R (P (w : ℂ)) u - L.transform upper q R' (P (w : ℂ)) u‖ ≤
          (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
    intro FP P₀ F hFPU hwFP hFFP hP₀U hP₀w hρw hρF hFPre hFPnorm hPTV hPTζ hchar hHsum
    have hδP₀ := hδ0 P₀ hP₀U
    have hΓ0 : 0 ≤ Γ := by linarith
    have hgw : ‖δ (w : ℂ)‖ ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) := by
      have h := (hP₀w.2 δ _ hδd hδle).1
      calc ‖δ (w : ℂ)‖ ≤ ‖δ P₀‖ * Real.exp ((μ (w : ℂ) - μ P₀).re) * Γ := h
        _ ≤ r / 8 * Real.exp (-(21 / 4) * R) * Γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hδP₀ (Real.exp_le_exp.mpr hρw)
            (Real.exp_pos _).le (by linarith)) hΓ0
        _ = _ := by ring
    refine ⟨hgw, fun u hu => ?_⟩
    have hu0 : ‖u‖ ≤ r := hu.trans (by nlinarith)
    set c₁ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₁ ζ - Λ₁ (w : ℂ)) with hc₁def
    set c₂ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₂ ζ - Λ₂ (w : ℂ)) with hc₂def
    have hc₁d : ∀ ζ ∈ U, HasDerivAt c₁ (lam₁ ζ * c₁ ζ) ζ := by
      intro ζ h
      have := (((hΛ₁ ζ h).sub_const (Λ₁ (w : ℂ))).cexp).const_mul u
      exact this.congr_deriv (by simp only [hc₁def]; ring)
    have hc₂d : ∀ ζ ∈ U, HasDerivAt c₂ (lam₂ ζ * c₂ ζ) ζ := by
      intro ζ h
      have := (((hΛ₂ ζ h).sub_const (Λ₂ (w : ℂ))).cexp).const_mul u
      exact this.congr_deriv (by simp only [hc₂def]; ring)
    have hc₁le : ∀ ζ ∈ U, ‖lam₁ ζ * c₁ ζ - μ' ζ * c₁ ζ‖ ≤ C / ‖ζ‖ * ‖c₁ ζ‖ := by
      intro ζ h
      rw [← sub_mul, hlam₁ ζ h, norm_mul]
      exact mul_le_mul_of_nonneg_right (hslb ζ h _ (hv₁s ζ h)) (norm_nonneg _)
    have hc₂le : ∀ ζ ∈ U, ‖lam₂ ζ * c₂ ζ - μ' ζ * c₂ ζ‖ ≤ C / ‖ζ‖ * ‖c₂ ζ‖ := by
      intro ζ h
      rw [← sub_mul, hlam₂ ζ h, norm_mul]
      exact mul_le_mul_of_nonneg_right (hslb ζ h _ (hv₂s ζ h)) (norm_nonneg _)
    have hcw₁ : c₁ (w : ℂ) = u := by simp [hc₁def]
    have hcw₂ : c₂ (w : ℂ) = u := by simp [hc₂def]
    have hcq : ‖u‖ * Mc ≤ r / 4 := by
      calc ‖u‖ * Mc ≤ θ * r * Mc := mul_le_mul_of_nonneg_right hu (by linarith)
        _ = r / 4 := by rw [mul_right_comm, hθMc]; ring
    have hcFP₁ : ∀ ζ ∈ FP, ‖c₁ ζ‖ ≤ r / 4 := fun ζ h => by
      have := hchar c₁ _ hc₁d hc₁le ζ h
      rw [hcw₁] at this
      linarith
    have hcFP₂ : ∀ ζ ∈ FP, ‖c₂ ζ‖ ≤ r / 4 := fun ζ h => by
      have := hchar c₂ _ hc₂d hc₂le ζ h
      rw [hcw₂] at this
      linarith
    set V : Set ℂ := {ζ | ζ ∈ U ∧ ‖c₁ ζ‖ < r ∧ ‖c₂ ζ‖ < r} with hVdef
    have hFPV : FP ⊆ V := fun ζ h =>
      ⟨hFPU h, by linarith [hcFP₁ ζ h], by linarith [hcFP₂ ζ h]⟩
    have hVU : V ⊆ U := fun ζ h => h.1
    set Y₁ : ℂ → ℂ := fun ζ => L.transform upper q R (P ζ) (c₁ ζ) with hY₁def
    set Y₂ : ℂ → ℂ := fun ζ => L.transform upper q R' (P ζ) (c₂ ζ) with hY₂def
    have hY₁d : ∀ ζ ∈ V, HasDerivAt Y₁ (E ζ (Y₁ ζ)) ζ := by
      intro ζ h
      have hcur := transform_curve_hasDerivAt L hq hR (z := z) (a := a) (hP ζ h.1)
        h.2.1 (hc₁d ζ h.1)
      have hlin := L.linearization upper q R (P ζ) (c₁ ζ) hq hR (hP ζ h.1) h.2.1
      refine hcur.congr_deriv ?_
      simp only [hEdef, hY₁def]
      rw [← hlin]
      simp only [hlam₁def, hv₁def, hPdef]
      ring
    have hY₂d : ∀ ζ ∈ V, HasDerivAt Y₂ (E ζ (Y₂ ζ)) ζ := by
      intro ζ h
      have hcur := transform_curve_hasDerivAt L hq hR' (z := z) (a := a) (hP' ζ h.1)
        h.2.2 (hc₂d ζ h.1)
      have hlin := L.linearization upper q R' (P ζ) (c₂ ζ) hq hR' (hP' ζ h.1) h.2.2
      refine hcur.congr_deriv ?_
      simp only [hEdef, hY₂def]
      rw [(hagree ζ h.1).2.2.1, ← hlin]
      simp only [hlam₂def, hv₂def, hPdef]
      ring
    have hquad₁ : ∀ ζ ∈ V, ‖Y₁ ζ - v₁ ζ - c₁ ζ‖ ≤ ‖c₁ ζ‖ ^ 2 / (4 * r) :=
      fun ζ h => transform_quadratic L hq hR (hP ζ h.1) h.2.1
    have hquad₂ : ∀ ζ ∈ V, ‖Y₂ ζ - v₂ ζ - c₂ ζ‖ ≤ ‖c₂ ζ‖ ^ 2 / (4 * r) :=
      fun ζ h => transform_quadratic L hq hR' (hP' ζ h.1) h.2.2
    have hsq : ∀ t : ℝ, 0 ≤ t → t < r → t ^ 2 / (4 * r) ≤ r / 4 := by
      intro t ht htr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hYs : ∀ ζ ∈ V, ‖Y₁ ζ‖ ≤ S.stateRadius / 2 ∧ ‖Y₂ ζ‖ ≤ S.stateRadius / 2 := by
      intro ζ h
      have e1 : Y₁ ζ = v₁ ζ + c₁ ζ + (Y₁ ζ - v₁ ζ - c₁ ζ) := by ring
      have e2 : Y₂ ζ = v₂ ζ + c₂ ζ + (Y₂ ζ - v₂ ζ - c₂ ζ) := by ring
      have q1 := hsq _ (norm_nonneg _) h.2.1
      have q2 := hsq _ (norm_nonneg _) h.2.2
      constructor
      · rw [e1]
        calc _ ≤ ‖v₁ ζ‖ + ‖c₁ ζ‖ + ‖Y₁ ζ - v₁ ζ - c₁ ζ‖ := norm_add₃_le
          _ ≤ S.stateRadius / 2 := by
            linarith [hv₁s ζ h.1, hquad₁ ζ h, h.2.1]
      · rw [e2]
        calc _ ≤ ‖v₂ ζ‖ + ‖c₂ ζ‖ + ‖Y₂ ζ - v₂ ζ - c₂ ζ‖ := norm_add₃_le
          _ ≤ S.stateRadius / 2 := by
            linarith [hv₂s ζ h.1, hquad₂ ζ h, h.2.2]
    set d : ℂ → ℂ := fun ζ => Y₁ ζ - Y₂ ζ with hddef
    have hdd : ∀ ζ ∈ V, HasDerivAt d (E ζ (Y₁ ζ) - E ζ (Y₂ ζ)) ζ :=
      fun ζ h => (hY₁d ζ h).sub (hY₂d ζ h)
    have hdle : ∀ ζ ∈ V, ‖(E ζ (Y₁ ζ) - E ζ (Y₂ ζ)) - μ' ζ * d ζ‖ ≤ C / ‖ζ‖ * ‖d ζ‖ :=
      fun ζ h => hE ζ h.1 _ _ (hYs ζ h).1 (hYs ζ h).2
    have hdw := ((hPTV V hVU hFPV).2 d _ hdd hdle).2
    have hFV := hFPV hFFP
    have hcF₁ : ‖c₁ F‖ ≤ ‖u‖ * Γ * Real.exp ((μ F - μ (w : ℂ)).re) := by
      have h := ((hPTζ F hFFP).2 c₁ _ hc₁d hc₁le).1
      rw [hcw₁] at h
      linarith
    have hcF₂ : ‖c₂ F‖ ≤ ‖u‖ * Γ * Real.exp ((μ F - μ (w : ℂ)).re) := by
      have h := ((hPTζ F hFFP).2 c₂ _ hc₂d hc₂le).1
      rw [hcw₂] at h
      linarith
    have hP₀F := (hP₀w.trans (hPTζ F hFFP)).2 δ _ hδd hδle
    have hδF : ‖δ F‖ ≤ r / 8 * Γ ^ 2 *
        Real.exp ((μ F - μ (w : ℂ)).re + (μ (w : ℂ) - μ P₀).re) := by
      have e : (μ F - μ P₀).re = (μ F - μ (w : ℂ)).re + (μ (w : ℂ) - μ P₀).re := by
        simp only [Complex.sub_re]; ring
      calc ‖δ F‖ ≤ ‖δ P₀‖ * Real.exp ((μ F - μ P₀).re) * (Γ * Γ) := hP₀F.1
        _ ≤ r / 8 * Real.exp ((μ F - μ P₀).re) * (Γ * Γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδP₀ (Real.exp_pos _).le)
            (mul_nonneg hΓ0 hΓ0)
        _ = _ := by rw [e]; ring
    set δm : ℝ := r / 8 * Γ ^ 2 * Real.exp (-(21 / 4) * R) with hδm
    have hδFP : ∀ ζ ∈ FP, ‖δ ζ‖ ≤ δm := by
      intro ζ h
      have h2 := ((hP₀w.trans (hPTζ ζ h)).2 δ _ hδd hδle).1
      have e : (μ ζ - μ P₀).re = (μ ζ - μ (w : ℂ)).re + (μ (w : ℂ) - μ P₀).re := by
        simp only [Complex.sub_re]; ring
      have hle : (μ ζ - μ P₀).re ≤ -(21 / 4) * R := by rw [e]; linarith [hFPre ζ h]
      calc ‖δ ζ‖ ≤ ‖δ P₀‖ * Real.exp ((μ ζ - μ P₀).re) * (Γ * Γ) := h2
        _ ≤ r / 8 * Real.exp (-(21 / 4) * R) * (Γ * Γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hδP₀ (Real.exp_le_exp.mpr hle)
            (Real.exp_pos _).le (by linarith)) (mul_nonneg hΓ0 hΓ0)
        _ = δm := by rw [hδm]; ring
    have hδm0 : 0 ≤ δm := by rw [hδm]; positivity
    set H : ℂ → ℂ := fun ζ => (Λ₁ ζ - Λ₂ ζ) - (Λ₁ (w : ℂ) - Λ₂ (w : ℂ)) with hHdef
    have hHd : ∀ ζ ∈ U, HasDerivAt H (lam₁ ζ - lam₂ ζ) ζ :=
      fun ζ h => ((hΛ₁ ζ h).sub (hΛ₂ ζ h)).sub_const _
    have hH' : ∀ ζ ∈ FP, ‖lam₁ ζ - lam₂ ζ‖ ≤ 2 * Cs * δm := by
      intro ζ h
      have hU' := hFPU h
      have hz := hζ0 ζ hU'
      have e : lam₁ ζ - lam₂ ζ = (sl ζ (v₁ ζ) - sl ζ (v₂ ζ)) / ζ := by
        have h1 := hlam₁ ζ hU'
        have h2 := hlam₂ ζ hU'
        rw [sub_div]
        linear_combination h1 - h2
      have hn := hFPnorm ζ h
      have hn0 : 0 < ‖ζ‖ := by linarith
      rw [e, norm_div, div_le_iff₀ hn0]
      have hl := hslip ζ hU' (v₁ ζ) (v₂ ζ) (by linarith [hv₁s ζ hU']) (by linarith [hv₂s ζ hU'])
      have hd := hδFP ζ h
      calc ‖sl ζ (v₁ ζ) - sl ζ (v₂ ζ)‖ ≤ Cs * ‖δ ζ‖ := hl
        _ ≤ Cs * δm := mul_le_mul_of_nonneg_left hd hCs0
        _ ≤ 2 * Cs * δm * ‖ζ‖ := by nlinarith [mul_nonneg hCs0 hδm0]
    have hHF : ‖H F‖ ≤ 22 * Cs * δm * R := by
      have h := hHsum H _ hHd (2 * Cs * δm) (by positivity) hH'
      have hw0 : H (w : ℂ) = 0 := by simp [hHdef]
      rw [hw0, sub_zero] at h
      linarith
    have hc12 : ‖c₁ F - c₂ F‖ ≤ 2 * (‖c₁ F‖ + ‖c₂ F‖) * ‖H F‖ := by
      have e : c₁ F = c₂ F * Complex.exp (H F) := by
        simp only [hc₁def, hc₂def, hHdef, mul_assoc, ← Complex.exp_add]
        congr 2; ring
      by_cases hH1 : ‖H F‖ ≤ 1
      · have h1 := Complex.norm_exp_sub_one_le hH1
        have e2 : c₁ F - c₂ F = c₂ F * (Complex.exp (H F) - 1) := by rw [e]; ring
        rw [e2, norm_mul]
        nlinarith [norm_nonneg (c₁ F), norm_nonneg (c₂ F), norm_nonneg (H F)]
      · push_neg at hH1
        calc ‖c₁ F - c₂ F‖ ≤ ‖c₁ F‖ + ‖c₂ F‖ := norm_sub_le _ _
          _ ≤ 2 * (‖c₁ F‖ + ‖c₂ F‖) * ‖H F‖ := by
            nlinarith [norm_nonneg (c₁ F), norm_nonneg (c₂ F)]
    have hdF : ‖d F‖ ≤ ‖δ F‖ + 2 * (‖c₁ F‖ + ‖c₂ F‖) * ‖H F‖ +
        (‖c₁ F‖ ^ 2 + ‖c₂ F‖ ^ 2) / (4 * r) := by
      have e : d F = δ F + (c₁ F - c₂ F) + (Y₁ F - v₁ F - c₁ F) - (Y₂ F - v₂ F - c₂ F) := by
        simp only [hddef, hδdef]; ring
      rw [e]
      have h1 := hquad₁ F hFV
      have h2 := hquad₂ F hFV
      calc _ ≤ ‖δ F + (c₁ F - c₂ F) + (Y₁ F - v₁ F - c₁ F)‖ + ‖Y₂ F - v₂ F - c₂ F‖ :=
            norm_sub_le _ _
        _ ≤ ‖δ F‖ + ‖c₁ F - c₂ F‖ + ‖Y₁ F - v₁ F - c₁ F‖ + ‖Y₂ F - v₂ F - c₂ F‖ := by
            linarith [norm_add₃_le (a := δ F) (b := c₁ F - c₂ F) (c := Y₁ F - v₁ F - c₁ F)]
        _ ≤ _ := by rw [add_div]; linarith
    have hfin := neighbor_combine hr0 (norm_nonneg u) hu0 hΓ1 hCs0 hR1 hρF hρw (norm_nonneg _)
      hcF₁ (norm_nonneg _) hcF₂ hδF (norm_nonneg _) (by rw [← hδm]; exact hHF) hdF hdw
    have hdw' : d (w : ℂ) = L.transform upper q R (P (w : ℂ)) u -
        L.transform upper q R' (P (w : ℂ)) u := by
      simp only [hddef, hY₁def, hY₂def, hcw₁, hcw₂]
    rw [← hdw']
    exact hfin
  -- common facts along the comparison path
  have hwq : q ≤ w := hw.1
  have hwR : w ≤ R := hw.2
  have hq8 : q ≤ 8 * R := by linarith
  have hrealU : ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R → (τ : ℂ) ∈ U := fun τ h1 h2 => (hreal τ h1 h2).1
  have hnegU : ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R → -(τ : ℂ) ∈ U := fun τ h1 h2 => (hreal τ h1 h2).2
  have hμV : ∀ V ⊆ U, ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ := fun V hV ζ h => hμ ζ (hV h)
  set ι : ℂ := lateralApex upper * (q : ℂ) with hιdef
  have hιn : ‖ι‖ = q := by
    have : ‖lateralApex upper‖ = 1 := by cases upper <;> simp [lateralApex]
    rw [hιdef, norm_mul, this, hqn, one_mul]
  have hL1p : ∀ s ∈ Icc (0 : ℝ) 1, (q : ℂ) + (s : ℂ) * (ι - q) ∈ U ∧
      q / 2 ≤ ‖(q : ℂ) + (s : ℂ) * (ι - q)‖ := by
    intro s hs
    have h := hshort 1 (Or.inl rfl) s hs
    simp only [Complex.ofReal_one, one_mul] at h
    exact ⟨h.1, h.2.1⟩
  have hL2p : ∀ s ∈ Icc (0 : ℝ) 1, ι + (s : ℂ) * ((q : ℂ) - ι) ∈ U ∧
      q / 2 ≤ ‖ι + (s : ℂ) * ((q : ℂ) - ι)‖ := by
    intro s hs
    have h := hshort 1 (Or.inl rfl) s hs
    simp only [Complex.ofReal_one, one_mul] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hL1m : ∀ s ∈ Icc (0 : ℝ) 1, -(q : ℂ) + (s : ℂ) * (ι + q) ∈ U ∧
      q / 2 ≤ ‖-(q : ℂ) + (s : ℂ) * (ι + q)‖ := by
    intro s hs
    have h := hshort (-1) (Or.inr rfl) s hs
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add] at h
    exact ⟨h.1, h.2.1⟩
  have hL2m : ∀ s ∈ Icc (0 : ℝ) 1, ι + (s : ℂ) * (-(q : ℂ) - ι) ∈ U ∧
      q / 2 ≤ ‖ι + (s : ℂ) * (-(q : ℂ) - ι)‖ := by
    intro s hs
    have h := hshort (-1) (Or.inr rfl) s hs
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  -- transport along short legs, with the loss `exp (4 C)`
  have ptshort : ∀ V ⊆ U, ∀ A B : ℂ, ‖B - A‖ ≤ 2 * q →
      (∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ V) →
      (∀ s ∈ Icc (0 : ℝ) 1, q / 2 ≤ ‖A + (s : ℂ) * (B - A)‖) →
      ∀ s₀ ∈ Icc (0 : ℝ) 1,
        PathTransport μ μ' C V A (A + (s₀ : ℂ) * (B - A)) (Real.exp (4 * C)) := by
    intro V hV A B hAB hpts hlow s₀ hs₀
    refine (pathTransport_short hC0 (hμV V hV) (by linarith) hpts hlow hs₀).mono ?_
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hAB1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ‖ι - (ε : ℂ) * q‖ ≤ 2 * q := by
    intro ε hε
    calc ‖ι - (ε : ℂ) * q‖ ≤ ‖ι‖ + ‖(ε : ℂ) * q‖ := norm_sub_le _ _
      _ = 2 * q := by
        rw [hιn, norm_mul, hqn]
        rcases hε with rfl | rfl <;> simp <;> ring
  -- radial transport between moduli in `[q, 8 R]`
  have hratio : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ 8 * R → (y / x) ^ C ≤ (8 * R) ^ C := by
    intro x y hx hxy hy
    apply Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) _ hC0
    calc y / x ≤ y := div_le_self (by linarith) hx
      _ ≤ 8 * R := hy
  have hΓeq : Γ = (8 * R) ^ C * (8 * R) ^ C * Real.exp (4 * C) * Real.exp (4 * C) := by
    rw [hΓ, neighborLoss, ← hC, show 2 * C = C + C by ring,
      Real.rpow_add (by linarith : (0 : ℝ) < 8 * R), show 8 * C = 4 * C + 4 * C by ring,
      Real.exp_add]
    ring
  have h8RC : 1 ≤ (8 * R) ^ C := Real.one_le_rpow (by linarith) hC0
  have he4 : 1 ≤ Real.exp (4 * C) := Real.one_le_exp (by linarith)
  have hXΓ : (8 * R) ^ C ≤ Γ := by
    rw [hΓeq]
    calc (8 * R) ^ C ≤ (8 * R) ^ C * ((8 * R) ^ C * Real.exp (4 * C) * Real.exp (4 * C)) :=
          le_mul_of_one_le_right (by linarith)
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h8RC he4) he4)
      _ = _ := by ring
  -- the real part of the primitive along the real legs
  have repos : ∀ x y : ℝ, q ≤ x → x ≤ 8 * R → q ≤ y → y ≤ 8 * R → S.sign * (y - x) ≤ 0 →
      (μ (y : ℂ) - μ (x : ℂ)).re ≤ -(3 / 4) * |y - x| := by
    intro x y hx1 hx2 hy1 hy2 hd
    refine re_primitive_real (Z := Z) S.sign_choice (fun τ h1 h2 => hμ _ (hrealU τ ?_ ?_))
      (fun τ h1 h2 => hZ _ (hrealU τ ?_ ?_)) hd
    all_goals first
      | exact le_trans (le_min hx1 hy1) h1
      | exact le_trans h2 (max_le hx2 hy2)
  have reneg : ∀ x y : ℝ, q ≤ x → x ≤ 8 * R → q ≤ y → y ≤ 8 * R → S.sign * (x - y) ≤ 0 →
      (μ (-(y : ℂ)) - μ (-(x : ℂ))).re ≤ -(3 / 4) * |y - x| := by
    intro x y hx1 hx2 hy1 hy2 hd
    refine re_primitive_negative (Z := Z) S.sign_choice
      (fun τ h1 h2 => hμ _ (hnegU τ ?_ ?_)) (fun τ h1 h2 => hZ _ (hnegU τ ?_ ?_)) hd
    all_goals first
      | exact le_trans (le_min hx1 hy1) h1
      | exact le_trans h2 (max_le hx2 hy2)
  -- the real part of the primitive along the short legs
  have reshort : ∀ A B K : ℂ, B - A = (q : ℂ) * K →
      (∀ Z' : ℂ, ‖Z'‖ ≤ 1 / 4 → ((S.sign : ℂ) * (1 + Z') * K).re ≤ 0) →
      (∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ U) →
      ∀ s₀ ∈ Icc (0 : ℝ) 1, (μ (A + (s₀ : ℂ) * (B - A)) - μ A).re ≤ 0 := by
    intro A B K hK hdir hpts s₀ hs₀
    have hsub : ∀ s ∈ Icc (0 : ℝ) 1,
        A + (s : ℂ) * (A + (s₀ : ℂ) * (B - A) - A) = A + ((s * s₀ : ℝ) : ℂ) * (B - A) := by
      intro s _; push_cast; ring
    have hss : ∀ s ∈ Icc (0 : ℝ) 1, s * s₀ ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨mul_nonneg hs.1 hs₀.1, by nlinarith [hs.1, hs.2, hs₀.1, hs₀.2]⟩
    refine re_sub_le_of_segment (μ' := μ') (fun s hs => ?_) (fun s hs => ?_)
    · rw [hsub s hs]; exact hμ _ (hpts _ (hss s hs))
    · rw [hsub s hs]
      have hU' := hpts _ (hss s hs)
      have e : μ' (A + ((s * s₀ : ℝ) : ℂ) * (B - A)) * (A + (s₀ : ℂ) * (B - A) - A) =
          ((s₀ * q : ℝ) : ℂ) * ((S.sign : ℂ) * (1 + Z (A + ((s * s₀ : ℝ) : ℂ) * (B - A))) * K) := by
        simp only [hμ']; rw [show A + (s₀ : ℂ) * (B - A) - A = (s₀ : ℂ) * (B - A) by ring, hK]
        push_cast; ring
      rw [e, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs₀.1 hq0.le) (hdir _ (hZ _ hU'))
  have hdirs := fun (Z' : ℂ) (h : ‖Z'‖ ≤ 1 / 4) => lateral_direction_bounds S.sign_choice h upper
  have hend : ∀ A B : ℂ, A + ((1 : ℝ) : ℂ) * (B - A) = B := fun A B => by push_cast; ring
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hMr := neighborRatioBound_spec C hC0
  have hMcC : Mc = neighborRatioBound C ^ 2 * Real.exp (8 * C) := by
    rw [hMcdef, neighborCharacteristicBound, neighborLipschitz_eq]
  have hnormτ : ∀ τ : ℝ, 0 < τ → ‖(τ : ℂ)‖ = τ := fun τ hτ => by simp [abs_of_pos hτ]
  have hnormτ' : ∀ τ : ℝ, 0 < τ → ‖-(τ : ℂ)‖ = τ := fun τ hτ => by simp [abs_of_pos hτ]
  have h21 : -(3 / 4) * (8 * R - q) ≤ -(21 / 4) * R := by linarith
  have hMcr : neighborRatioBound C ≤ Mc := by
    rw [hMcC]
    have h1' := hMr.1
    have h2' : 1 ≤ Real.exp (8 * C) := Real.one_le_exp (by linarith)
    nlinarith
  have hpair : ∀ x y : ℝ, 1 ≤ x → x ≤ y → ∀ ρ : ℝ, ρ ≤ -(3 / 4) * (y - x) →
      Real.exp ρ * (y / x) ^ C ≤ neighborRatioBound C := by
    intro x y hx hxy ρ hρ
    calc _ ≤ Real.exp (-(3 / 4) * (y - x)) * (neighborRatioBound C *
          Real.exp (3 / 4 * (y - x))) :=
        mul_le_mul (Real.exp_le_exp.mpr hρ) (hMr.2 x y hx hxy)
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) (Real.exp_pos _).le
      _ = neighborRatioBound C := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
  have hΓ4 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a ≤ (8 * R) ^ C →
      b ≤ Real.exp (4 * C) → c ≤ Real.exp (4 * C) → d ≤ (8 * R) ^ C → a * b * c * d ≤ Γ := by
    intro a b c d ha hb hc hd h1 h2 h3 h4
    rw [hΓeq]
    calc a * b * c * d ≤ (8 * R) ^ C * Real.exp (4 * C) * Real.exp (4 * C) * (8 * R) ^ C := by
          gcongr
      _ = _ := by ring
  rcases S.sign_choice with hσ | hσ
  · -- damping sign `-1`: the graph is transported from the left, the fiber to the right
    set FP : Set ℂ := {ζ | ∃ τ : ℝ, w ≤ τ ∧ τ ≤ 8 * R ∧ ζ = τ} with hFPdef
    have hFPU : FP ⊆ U := by
      rintro ζ ⟨τ, h1, h2, rfl⟩; exact hrealU τ (hwq.trans h1) h2
    have hwFP : ((w : ℝ) : ℂ) ∈ FP := ⟨w, le_rfl, by linarith, rfl⟩
    have hFFP : ((8 * R : ℝ) : ℂ) ∈ FP := ⟨8 * R, by linarith, le_rfl, rfl⟩
    have hP₀U : -((8 * R : ℝ) : ℂ) ∈ U := hnegU _ hq8 le_rfl
    -- the graph path `-8R → -q → ι → q → w`
    have pt1 : PathTransport μ μ' C U (-((8 * R : ℝ) : ℂ)) (-((q : ℝ) : ℂ)) ((8 * R) ^ C) := by
      refine (pathTransport_neg hC0 (hμV U le_rfl) (a := 8 * R) (b := q) (by linarith) hq0
        (fun τ h1 h2 => hnegU τ ?_ ?_)).mono ?_
      · rwa [min_eq_right hq8] at h1
      · rwa [max_eq_left hq8] at h2
      · rw [min_eq_right hq8, max_eq_left hq8]; exact hratio q (8 * R) hq1.le hq8 le_rfl
    have pt2 : PathTransport μ μ' C U (-((q : ℝ) : ℂ)) ι (Real.exp (4 * C)) := by
      have h := ptshort U le_rfl (-((q : ℝ) : ℂ)) ι
        (by have := hAB1 (-1) (Or.inr rfl); simpa using this)
        (fun s hs => by rw [sub_neg_eq_add]; exact (hL1m s hs).1)
        (fun s hs => by rw [sub_neg_eq_add]; exact (hL1m s hs).2) 1 h01
      rwa [hend] at h
    have pt3 : PathTransport μ μ' C U ι ((q : ℝ) : ℂ) (Real.exp (4 * C)) := by
      have h := ptshort U le_rfl ι ((q : ℝ) : ℂ)
        (by rw [norm_sub_rev]; have := hAB1 1 (Or.inl rfl); simpa using this)
        (fun s hs => (hL2p s hs).1) (fun s hs => (hL2p s hs).2) 1 h01
      rwa [hend] at h
    have pt4 : PathTransport μ μ' C U ((q : ℝ) : ℂ) ((w : ℝ) : ℂ) ((8 * R) ^ C) := by
      refine (pathTransport_pos hC0 (hμV U le_rfl) (a := q) (b := w) hq0 (by linarith)
        (fun τ h1 h2 => hrealU τ ?_ ?_)).mono ?_
      · rwa [min_eq_left hwq] at h1
      · rw [max_eq_right hwq] at h2; linarith
      · rw [min_eq_left hwq, max_eq_right hwq]; exact hratio q w hq1.le hwq (by linarith)
    have hP₀w : PathTransport μ μ' C U (-((8 * R : ℝ) : ℂ)) ((w : ℝ) : ℂ) Γ := by
      refine ((pt1.trans pt2).trans pt3 |>.trans pt4).mono (le_of_eq ?_)
      rw [hΓeq]; ring
    have r1 := reneg (8 * R) q hq8 le_rfl le_rfl hq8 (by rw [hσ]; linarith)
    have r2 := reshort (-((q : ℝ) : ℂ)) ι (lateralApex upper - (S.sign : ℂ))
      (by rw [hσ, hιdef]; push_cast; ring) (fun Z' h => (hdirs Z' h).2.1)
      (fun s hs => by rw [sub_neg_eq_add]; exact (hL1m s hs).1) 1 h01
    have r3 := reshort ι ((q : ℝ) : ℂ) (-(S.sign : ℂ) - lateralApex upper)
      (by rw [hσ, hιdef]; push_cast; ring) (fun Z' h => (hdirs Z' h).2.2)
      (fun s hs => (hL2p s hs).1) 1 h01
    have r4 := repos q w le_rfl hq8 hwq (by linarith) (by rw [hσ]; linarith)
    rw [hend] at r2 r3
    have hρw : (μ ((w : ℝ) : ℂ) - μ (-((8 * R : ℝ) : ℂ))).re ≤ -(21 / 4) * R := by
      have e : (μ ((w : ℝ) : ℂ) - μ (-((8 * R : ℝ) : ℂ))).re =
          (μ (-((q : ℝ) : ℂ)) - μ (-((8 * R : ℝ) : ℂ))).re + (μ ι - μ (-((q : ℝ) : ℂ))).re +
            (μ ((q : ℝ) : ℂ) - μ ι).re + (μ ((w : ℝ) : ℂ) - μ ((q : ℝ) : ℂ)).re := by
        simp only [Complex.sub_re]; ring
      rw [e, abs_of_nonpos (by linarith : q - 8 * R ≤ 0)] at *
      rw [abs_of_nonneg (by linarith : 0 ≤ w - q)] at r4
      linarith
    have r5 := repos w (8 * R) hwq (by linarith) hq8 le_rfl (by rw [hσ]; linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 8 * R - w)] at r5
    have hρF : (μ ((8 * R : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re ≤ -(21 / 4) * R := by linarith
    have hFPre : ∀ ζ ∈ FP, (μ ζ - μ ((w : ℝ) : ℂ)).re ≤ 0 := by
      rintro ζ ⟨τ, h1, h2, rfl⟩
      have := repos w τ hwq (by linarith) (hwq.trans h1) h2 (by rw [hσ]; linarith)
      linarith [abs_nonneg (τ - w)]
    have hFPnorm : ∀ ζ ∈ FP, q / 2 ≤ ‖ζ‖ := by
      rintro ζ ⟨τ, h1, h2, rfl⟩
      rw [hnormτ τ (by linarith)]; linarith
    have ptw : ∀ V ⊆ U, FP ⊆ V → ∀ τ : ℝ, w ≤ τ → τ ≤ 8 * R →
        PathTransport μ μ' C V ((w : ℝ) : ℂ) ((τ : ℝ) : ℂ) ((τ / w) ^ C) := by
      intro V hV hFPV τ h1 h2
      have h := pathTransport_pos hC0 (hμV V hV) (a := w) (b := τ) (by linarith) (by linarith)
        (fun t t1 t2 => hFPV ⟨t, by rwa [min_eq_left h1] at t1,
          by rw [max_eq_right h1] at t2; linarith, rfl⟩)
      rwa [min_eq_left h1, max_eq_right h1] at h
    refine key FP (-((8 * R : ℝ) : ℂ)) ((8 * R : ℝ) : ℂ) hFPU hwFP hFFP hP₀U hP₀w hρw hρF
      hFPre hFPnorm ?_ ?_ ?_ ?_
    · intro V hV hFPV
      refine (ptw V hV hFPV (8 * R) (by linarith) le_rfl).mono ?_
      exact (hratio w (8 * R) (by linarith) (by linarith) le_rfl).trans hXΓ
    · rintro ζ ⟨τ, h1, h2, rfl⟩
      refine (ptw U le_rfl hFPU τ h1 h2).mono ?_
      exact (hratio w τ (by linarith) h1 h2).trans hXΓ
    · intro f f' hf hle
      rintro ζ ⟨τ, h1, h2, rfl⟩
      have h := ((ptw U le_rfl hFPU τ h1 h2).2 f f' hf hle).1
      have hre := repos w τ hwq (by linarith) (hwq.trans h1) h2 (by rw [hσ]; linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ τ - w)] at hre
      have hrat := hMr.2 w τ (by linarith) h1
      have hprod : Real.exp ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re) * (τ / w) ^ C ≤
          neighborRatioBound C := by
        calc _ ≤ Real.exp (-(3 / 4) * (τ - w)) * (neighborRatioBound C *
              Real.exp (3 / 4 * (τ - w))) :=
            mul_le_mul (Real.exp_le_exp.mpr hre) hrat
              (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) (Real.exp_pos _).le
          _ = neighborRatioBound C := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
      have hMcr : neighborRatioBound C ≤ Mc := by
        rw [hMcC]
        have h1' := hMr.1
        have h2' : 1 ≤ Real.exp (8 * C) := Real.one_le_exp (by linarith)
        nlinarith
      calc ‖f ((τ : ℝ) : ℂ)‖ ≤ ‖f ((w : ℝ) : ℂ)‖ *
            Real.exp ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re) * (τ / w) ^ C := h
        _ = ‖f ((w : ℝ) : ℂ)‖ *
            (Real.exp ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re) * (τ / w) ^ C) := by ring
        _ ≤ ‖f ((w : ℝ) : ℂ)‖ * Mc :=
            mul_le_mul_of_nonneg_left (hprod.trans hMcr) (norm_nonneg _)
    · intro H H' hH M hM hHM
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((w : ℝ) : ℂ) + (s : ℂ) * (((8 * R : ℝ) : ℂ) - w) =
          ((w + s * (8 * R - w) : ℝ) : ℂ) := fun s _ => by push_cast; ring
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((w + s * (8 * R - w) : ℝ) : ℂ) ∈ FP := fun s hs =>
        ⟨_, by nlinarith [hs.1], by nlinarith [hs.2], rfl⟩
      have h := norm_sub_le_of_segment (H := H) (H' := H') (M := M)
        (fun s hs => by rw [hseg s hs]; exact hH _ (hFPU (hmem s hs)))
        (fun s hs => by rw [hseg s hs]; exact hHM _ (hmem s hs))
      have hn : ‖((8 * R : ℝ) : ℂ) - ((w : ℝ) : ℂ)‖ ≤ 11 * R := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith
      calc _ ≤ M * ‖((8 * R : ℝ) : ℂ) - ((w : ℝ) : ℂ)‖ := h
        _ ≤ M * (11 * R) := mul_le_mul_of_nonneg_left hn hM
  · -- damping sign `1`: the graph is transported from the right, the fiber around the obstacle
    set FP : Set ℂ := {ζ | (∃ τ : ℝ, q ≤ τ ∧ τ ≤ w ∧ ζ = τ) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, ζ = (q : ℂ) + (s : ℂ) * (ι - q)) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, ζ = ι + (s : ℂ) * (-(q : ℂ) - ι)) ∨
      (∃ τ : ℝ, q ≤ τ ∧ τ ≤ 8 * R ∧ ζ = -(τ : ℂ))} with hFPdef
    have hFPU : FP ⊆ U := by
      rintro ζ (⟨τ, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨τ, h1, h2, rfl⟩)
      · exact hrealU τ h1 (by linarith)
      · exact (hL1p s hs).1
      · exact (hL2m s hs).1
      · exact hnegU τ h1 h2
    have hFP1 : ∀ τ : ℝ, q ≤ τ → τ ≤ w → ((τ : ℝ) : ℂ) ∈ FP := fun τ h1 h2 =>
      Or.inl ⟨τ, h1, h2, rfl⟩
    have hFP2 : ∀ s ∈ Icc (0 : ℝ) 1, (q : ℂ) + (s : ℂ) * (ι - q) ∈ FP := fun s hs =>
      Or.inr (Or.inl ⟨s, hs, rfl⟩)
    have hFP3 : ∀ s ∈ Icc (0 : ℝ) 1, ι + (s : ℂ) * (-(q : ℂ) - ι) ∈ FP := fun s hs =>
      Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
    have hFP4 : ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R → -((τ : ℝ) : ℂ) ∈ FP := fun τ h1 h2 =>
      Or.inr (Or.inr (Or.inr ⟨τ, h1, h2, rfl⟩))
    have hwFP : ((w : ℝ) : ℂ) ∈ FP := hFP1 w hwq le_rfl
    have hFFP : -((8 * R : ℝ) : ℂ) ∈ FP := hFP4 _ hq8 le_rfl
    have hP₀U : ((8 * R : ℝ) : ℂ) ∈ U := hrealU _ hq8 le_rfl
    have hP₀w : PathTransport μ μ' C U ((8 * R : ℝ) : ℂ) ((w : ℝ) : ℂ) Γ := by
      have hw8 : w ≤ 8 * R := by linarith
      refine (pathTransport_pos hC0 (hμV U le_rfl) (a := 8 * R) (b := w) (by linarith)
        (by linarith) (fun τ h1 h2 => hrealU τ ?_ ?_)).mono ?_
      · rw [min_eq_right hw8] at h1; linarith
      · rwa [max_eq_left hw8] at h2
      · rw [min_eq_right hw8, max_eq_left hw8]
        exact (hratio w (8 * R) (by linarith) hw8 le_rfl).trans hXΓ
    have r0 := repos (8 * R) w hq8 le_rfl hwq (by linarith) (by rw [hσ]; linarith)
    rw [abs_of_nonpos (by linarith : w - 8 * R ≤ 0)] at r0
    have hρw : (μ ((w : ℝ) : ℂ) - μ ((8 * R : ℝ) : ℂ)).re ≤ -(21 / 4) * R := by linarith
    -- transports along the fiber path
    have T1 : ∀ V ⊆ U, FP ⊆ V → ∀ τ : ℝ, q ≤ τ → τ ≤ w →
        PathTransport μ μ' C V ((w : ℝ) : ℂ) ((τ : ℝ) : ℂ) ((w / τ) ^ C) := by
      intro V hV hFPV τ h1 h2
      have h := pathTransport_pos hC0 (hμV V hV) (a := w) (b := τ) (by linarith) (by linarith)
        (fun t t1 t2 => hFPV (hFP1 t (by rw [min_eq_right h2] at t1; linarith)
          (by rwa [max_eq_left h2] at t2)))
      rwa [min_eq_right h2, max_eq_left h2] at h
    have T2 : ∀ V ⊆ U, FP ⊆ V → ∀ s ∈ Icc (0 : ℝ) 1,
        PathTransport μ μ' C V (q : ℂ) ((q : ℂ) + (s : ℂ) * (ι - q)) (Real.exp (4 * C)) :=
      fun V hV hFPV s hs => ptshort V hV (q : ℂ) ι
        (by have := hAB1 1 (Or.inl rfl); simpa using this)
        (fun s hs => hFPV (hFP2 s hs)) (fun s hs => (hL1p s hs).2) s hs
    have T3 : ∀ V ⊆ U, FP ⊆ V → ∀ s ∈ Icc (0 : ℝ) 1,
        PathTransport μ μ' C V ι (ι + (s : ℂ) * (-(q : ℂ) - ι)) (Real.exp (4 * C)) :=
      fun V hV hFPV s hs => ptshort V hV ι (-(q : ℂ))
        (by rw [norm_sub_rev]; have := hAB1 (-1) (Or.inr rfl); simpa using this)
        (fun s hs => hFPV (hFP3 s hs)) (fun s hs => (hL2m s hs).2) s hs
    have T4 : ∀ V ⊆ U, FP ⊆ V → ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R →
        PathTransport μ μ' C V (-((q : ℝ) : ℂ)) (-((τ : ℝ) : ℂ)) ((τ / q) ^ C) := by
      intro V hV hFPV τ h1 h2
      have h := pathTransport_neg hC0 (hμV V hV) (a := q) (b := τ) hq0 (by linarith)
        (fun t t1 t2 => hFPV (hFP4 t (by rwa [min_eq_left h1] at t1)
          (by rw [max_eq_right h1] at t2; linarith)))
      rwa [min_eq_left h1, max_eq_right h1] at h
    have T2e : ∀ V ⊆ U, FP ⊆ V → PathTransport μ μ' C V (q : ℂ) ι (Real.exp (4 * C)) := by
      intro V hV hFPV; have h := T2 V hV hFPV 1 h01; rwa [hend] at h
    have T3e : ∀ V ⊆ U, FP ⊆ V → PathTransport μ μ' C V ι (-(q : ℂ)) (Real.exp (4 * C)) := by
      intro V hV hFPV; have h := T3 V hV hFPV 1 h01; rwa [hend] at h
    have hwqC : 0 ≤ (w / q) ^ C := Real.rpow_nonneg (div_nonneg (by linarith) hq0.le) _
    have hwqX : (w / q) ^ C ≤ (8 * R) ^ C := hratio q w hq1.le hwq (by linarith)
    have he0 : 0 ≤ Real.exp (4 * C) := (Real.exp_pos _).le
    -- the real parts along the fiber path
    have re1 := repos w q hwq (by linarith) le_rfl hq8 (by rw [hσ]; linarith)
    rw [abs_of_nonpos (by linarith : q - w ≤ 0)] at re1
    have re2 := reshort (q : ℂ) ι (lateralApex upper - (S.sign : ℂ))
      (by rw [hσ, hιdef]; push_cast; ring) (fun Z' h => (hdirs Z' h).2.1)
      (fun s hs => (hL1p s hs).1)
    have re3 := reshort ι (-(q : ℂ)) (-(S.sign : ℂ) - lateralApex upper)
      (by rw [hσ, hιdef]; push_cast; ring) (fun Z' h => (hdirs Z' h).2.2)
      (fun s hs => (hL2m s hs).1)
    have re2e := re2 1 h01
    have re3e := re3 1 h01
    rw [hend] at re2e re3e
    have re4 : ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R →
        (μ (-((τ : ℝ) : ℂ)) - μ (-((q : ℝ) : ℂ))).re ≤ -(3 / 4) * (τ - q) := by
      intro τ h1 h2
      have := reneg q τ le_rfl hq8 h1 h2 (by rw [hσ]; linarith)
      rwa [abs_of_nonneg (by linarith : 0 ≤ τ - q)] at this
    have hsplit : ∀ a b c : ℂ, (μ c - μ a).re = (μ b - μ a).re + (μ c - μ b).re := by
      intro a b c; simp only [Complex.sub_re]; ring
    have hρF : (μ (-((8 * R : ℝ) : ℂ)) - μ ((w : ℝ) : ℂ)).re ≤ -(21 / 4) * R := by
      rw [hsplit _ (q : ℂ), hsplit (q : ℂ) ι, hsplit ι (-(q : ℂ))]
      have := re4 (8 * R) hq8 le_rfl
      linarith
    have hFPre : ∀ ζ ∈ FP, (μ ζ - μ ((w : ℝ) : ℂ)).re ≤ 0 := by
      rintro ζ (⟨τ, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨τ, h1, h2, rfl⟩)
      · have := repos w τ hwq (by linarith) h1 (by linarith) (by rw [hσ]; linarith)
        linarith [abs_nonneg (τ - w)]
      · rw [hsplit _ (q : ℂ)]; linarith [re2 s hs]
      · rw [hsplit _ (q : ℂ), hsplit (q : ℂ) ι]; linarith [re3 s hs]
      · rw [hsplit _ (q : ℂ), hsplit (q : ℂ) ι, hsplit ι (-(q : ℂ))]
        linarith [re4 τ h1 h2]
    have hFPnorm : ∀ ζ ∈ FP, q / 2 ≤ ‖ζ‖ := by
      rintro ζ (⟨τ, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨τ, h1, h2, rfl⟩)
      · rw [hnormτ τ (by linarith)]; linarith
      · exact (hL1p s hs).2
      · exact (hL2m s hs).2
      · rw [hnormτ' τ (by linarith)]; linarith
    refine key FP ((8 * R : ℝ) : ℂ) (-((8 * R : ℝ) : ℂ)) hFPU hwFP hFFP hP₀U hP₀w hρw hρF
      hFPre hFPnorm ?_ ?_ ?_ ?_
    · intro V hV hFPV
      refine (((T1 V hV hFPV q le_rfl hwq).trans (T2e V hV hFPV)).trans (T3e V hV hFPV)
        |>.trans (T4 V hV hFPV (8 * R) hq8 le_rfl)).mono ?_
      exact hΓ4 _ _ _ _ hwqC he0 he0 (Real.rpow_nonneg (div_nonneg (by linarith) hq0.le) _)
        hwqX le_rfl le_rfl (hratio q (8 * R) hq1.le hq8 le_rfl)
    · rintro ζ (⟨τ, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨τ, h1, h2, rfl⟩)
      · refine (T1 U le_rfl hFPU τ h1 h2).mono ?_
        exact (hratio τ w (by linarith) h2 (by linarith)).trans hXΓ
      · refine ((T1 U le_rfl hFPU q le_rfl hwq).trans (T2 U le_rfl hFPU s hs)).mono ?_
        have := hΓ4 _ _ 1 1 hwqC he0 zero_le_one zero_le_one hwqX le_rfl he4 h8RC
        simpa using this
      · refine (((T1 U le_rfl hFPU q le_rfl hwq).trans (T2e U le_rfl hFPU)).trans
          (T3 U le_rfl hFPU s hs)).mono ?_
        have := hΓ4 _ _ _ 1 hwqC he0 he0 zero_le_one hwqX le_rfl le_rfl h8RC
        simpa using this
      · refine (((T1 U le_rfl hFPU q le_rfl hwq).trans (T2e U le_rfl hFPU)).trans
          (T3e U le_rfl hFPU) |>.trans (T4 U le_rfl hFPU τ h1 h2)).mono ?_
        exact hΓ4 _ _ _ _ hwqC he0 he0 (Real.rpow_nonneg (div_nonneg (by linarith) hq0.le) _)
          hwqX le_rfl le_rfl (hratio q τ hq1.le h1 h2)
    · intro f f' hf hle
      set m := ‖f ((w : ℝ) : ℂ)‖ with hm
      have hm0 : 0 ≤ m := norm_nonneg _
      have hMr1 := hMr.1
      have he4' : Real.exp (4 * C) * Real.exp (4 * C) = Real.exp (8 * C) := by
        rw [← Real.exp_add]; ring_nf
      have b1 : ∀ τ : ℝ, q ≤ τ → τ ≤ w → ‖f ((τ : ℝ) : ℂ)‖ ≤ m * neighborRatioBound C := by
        intro τ h1 h2
        have h := ((T1 U le_rfl hFPU τ h1 h2).2 f f' hf hle).1
        have hre := repos w τ hwq (by linarith) h1 (by linarith) (by rw [hσ]; linarith)
        rw [abs_of_nonpos (by linarith : τ - w ≤ 0)] at hre
        have hp := hpair τ w (by linarith) h2 ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re)
          (by linarith)
        calc _ ≤ m * Real.exp ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re) * (w / τ) ^ C := h
          _ = m * (Real.exp ((μ ((τ : ℝ) : ℂ) - μ ((w : ℝ) : ℂ)).re) * (w / τ) ^ C) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp hm0
      have bq := b1 q le_rfl hwq
      have b2 : ∀ s ∈ Icc (0 : ℝ) 1, ‖f ((q : ℂ) + (s : ℂ) * (ι - q))‖ ≤
          m * neighborRatioBound C * Real.exp (4 * C) := by
        intro s hs
        have h := ((T2 U le_rfl hFPU s hs).2 f f' hf hle).1
        have h3 := Real.exp_le_one_iff.mpr (re2 s hs)
        calc _ ≤ ‖f (q : ℂ)‖ * Real.exp ((μ ((q : ℂ) + (s : ℂ) * (ι - q)) - μ (q : ℂ)).re) *
              Real.exp (4 * C) := h
          _ ≤ m * neighborRatioBound C * 1 * Real.exp (4 * C) := by gcongr
          _ = _ := by ring
      have bι : ‖f ι‖ ≤ m * neighborRatioBound C * Real.exp (4 * C) := by
        have := b2 1 h01; rwa [hend] at this
      have b3 : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (ι + (s : ℂ) * (-(q : ℂ) - ι))‖ ≤
          m * neighborRatioBound C * Real.exp (8 * C) := by
        intro s hs
        have h := ((T3 U le_rfl hFPU s hs).2 f f' hf hle).1
        have h3 := Real.exp_le_one_iff.mpr (re3 s hs)
        calc _ ≤ ‖f ι‖ * Real.exp ((μ (ι + (s : ℂ) * (-(q : ℂ) - ι)) - μ ι).re) *
              Real.exp (4 * C) := h
          _ ≤ m * neighborRatioBound C * Real.exp (4 * C) * 1 * Real.exp (4 * C) := by gcongr
          _ = _ := by rw [← he4']; ring
      have bmq : ‖f (-(q : ℂ))‖ ≤ m * neighborRatioBound C * Real.exp (8 * C) := by
        have := b3 1 h01; rwa [hend] at this
      have b4 : ∀ τ : ℝ, q ≤ τ → τ ≤ 8 * R →
          ‖f (-((τ : ℝ) : ℂ))‖ ≤ m * neighborRatioBound C * Real.exp (8 * C) *
            neighborRatioBound C := by
        intro τ h1 h2
        have h := ((T4 U le_rfl hFPU τ h1 h2).2 f f' hf hle).1
        have hp := hpair q τ hq1.le h1 _ (re4 τ h1 h2)
        calc _ ≤ ‖f (-((q : ℝ) : ℂ))‖ * Real.exp ((μ (-((τ : ℝ) : ℂ)) -
              μ (-((q : ℝ) : ℂ))).re) * (τ / q) ^ C := h
          _ = ‖f (-((q : ℝ) : ℂ))‖ * (Real.exp ((μ (-((τ : ℝ) : ℂ)) -
              μ (-((q : ℝ) : ℂ))).re) * (τ / q) ^ C) := by ring
          _ ≤ _ := mul_le_mul bmq hp
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg (by linarith) hq0.le) _))
              (mul_nonneg (mul_nonneg hm0 (by linarith [hMr.1])) (Real.exp_pos _).le)
      have hMc' : Mc = neighborRatioBound C * Real.exp (8 * C) * neighborRatioBound C := by
        rw [hMcC]; ring
      have he8 : 1 ≤ Real.exp (8 * C) := Real.one_le_exp (by linarith)
      have hR1' : neighborRatioBound C ≤ Mc := hMcr
      have hR2 : neighborRatioBound C * Real.exp (4 * C) ≤ Mc := by
        rw [hMc']
        have : Real.exp (4 * C) ≤ Real.exp (8 * C) := Real.exp_le_exp.mpr (by linarith)
        nlinarith
      have hR3 : neighborRatioBound C * Real.exp (8 * C) ≤ Mc := by
        rw [hMc']; nlinarith
      rintro ζ (⟨τ, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨τ, h1, h2, rfl⟩)
      · exact (b1 τ h1 h2).trans (mul_le_mul_of_nonneg_left hR1' hm0)
      · calc _ ≤ _ := b2 s hs
          _ = m * (neighborRatioBound C * Real.exp (4 * C)) := by ring
          _ ≤ m * Mc := mul_le_mul_of_nonneg_left hR2 hm0
      · calc _ ≤ _ := b3 s hs
          _ = m * (neighborRatioBound C * Real.exp (8 * C)) := by ring
          _ ≤ m * Mc := mul_le_mul_of_nonneg_left hR3 hm0
      · calc _ ≤ _ := b4 τ h1 h2
          _ = m * Mc := by rw [hMc']; ring
    · intro H H' hH M hM hHM
      have seg := fun (A B : ℂ) (hpts : ∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ FP) =>
        norm_sub_le_of_segment (H := H) (H' := H') (M := M) (A := A) (B := B)
          (fun s hs => hH _ (hFPU (hpts s hs))) (fun s hs => hHM _ (hpts s hs))
      have s1 := seg ((w : ℝ) : ℂ) ((q : ℝ) : ℂ) (fun s hs => by
        have e : ((w : ℝ) : ℂ) + (s : ℂ) * (((q : ℝ) : ℂ) - w) = ((w + s * (q - w) : ℝ) : ℂ) := by
          push_cast; ring
        rw [e]; exact hFP1 _ (by nlinarith [hs.2]) (by nlinarith [hs.1]))
      have s2 := seg (q : ℂ) ι (fun s hs => hFP2 s hs)
      have s3 := seg ι (-(q : ℂ)) (fun s hs => hFP3 s hs)
      have s4 := seg (-((q : ℝ) : ℂ)) (-((8 * R : ℝ) : ℂ)) (fun s hs => by
        have e : -((q : ℝ) : ℂ) + (s : ℂ) * (-((8 * R : ℝ) : ℂ) - -((q : ℝ) : ℂ)) =
            -((q + s * (8 * R - q) : ℝ) : ℂ) := by push_cast; ring
        rw [e]; exact hFP4 _ (by nlinarith [hs.1]) (by nlinarith [hs.2]))
      have n1 : ‖((q : ℝ) : ℂ) - ((w : ℝ) : ℂ)‖ ≤ R := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        linarith
      have n2 : ‖ι - (q : ℂ)‖ ≤ 2 * q := by have := hAB1 1 (Or.inl rfl); simpa using this
      have n3 : ‖-(q : ℂ) - ι‖ ≤ 2 * q := by
        rw [norm_sub_rev]; have := hAB1 (-1) (Or.inr rfl); simpa using this
      have n4 : ‖-((8 * R : ℝ) : ℂ) - -((q : ℝ) : ℂ)‖ ≤ 8 * R := by
        rw [show -((8 * R : ℝ) : ℂ) - -((q : ℝ) : ℂ) = ((q - 8 * R : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have e : H (-((8 * R : ℝ) : ℂ)) - H ((w : ℝ) : ℂ) =
          (H ((q : ℝ) : ℂ) - H ((w : ℝ) : ℂ)) + (H ι - H (q : ℂ)) + (H (-(q : ℂ)) - H ι) +
            (H (-((8 * R : ℝ) : ℂ)) - H (-((q : ℝ) : ℂ))) := by ring
      rw [e]
      calc _ ≤ ‖H ((q : ℝ) : ℂ) - H ((w : ℝ) : ℂ)‖ + ‖H ι - H (q : ℂ)‖ +
            ‖H (-(q : ℂ)) - H ι‖ + ‖H (-((8 * R : ℝ) : ℂ)) - H (-((q : ℝ) : ℂ))‖ := by
            have t1 := norm_add_le (H ((q : ℝ) : ℂ) - H ((w : ℝ) : ℂ) + (H ι - H (q : ℂ)) +
              (H (-(q : ℂ)) - H ι)) (H (-((8 * R : ℝ) : ℂ)) - H (-((q : ℝ) : ℂ)))
            have t2 := norm_add₃_le (a := H ((q : ℝ) : ℂ) - H ((w : ℝ) : ℂ))
              (b := H ι - H (q : ℂ)) (c := H (-(q : ℂ)) - H ι)
            linarith
        _ ≤ M * R + M * (2 * q) + M * (2 * q) + M * (8 * R) := by
            gcongr
            · exact s1.trans (mul_le_mul_of_nonneg_left n1 hM)
            · exact s2.trans (mul_le_mul_of_nonneg_left n2 hM)
            · exact s3.trans (mul_le_mul_of_nonneg_left n3 hM)
            · exact s4.trans (mul_le_mul_of_nonneg_left n4 hM)
        _ ≤ M * (11 * R) := by nlinarith

/-- The comparison of neighboring anchors at the inner clock `q`. -/
theorem neighbor_fixed {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' w : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hRR : R ≤ R') (hw : w ∈ Icc q R) {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R') :
    ‖L.graph upper q R ((q : ℂ), (w : ℂ), a) - L.graph upper q R' ((q : ℂ), (w : ℂ), a)‖ ≤
        L.stateRadius / 8 * neighborLoss S R * Real.exp (-(21 / 4) * R) ∧
    ∀ u : ℂ, ‖u‖ ≤ neighborFiberFraction (additiveARoomData S) * L.stateRadius →
      ‖L.transform upper q R ((q : ℂ), (w : ℂ), a) u -
          L.transform upper q R' ((q : ℂ), (w : ℂ), a) u‖ ≤
        (L.stateRadius + 11 * L.stateRadius ^ 2 * neighborCs S) * neighborLoss S R ^ 4 * R *
          Real.exp (-(21 / 4) * R) := by
  have hq1 : 1 < q := lt_trans L.geometry.threshold_large hq
  have hq0 : 0 < q := by linarith
  obtain ⟨hreal, -⟩ := neighbor_path_geometry L.geometry upper hq1 hR
  have hqU := (hreal q le_rfl (by linarith)).1
  have hqn : ‖((q : ℝ) : ℂ)‖ = q := by simp [abs_of_pos hq0]
  exact neighbor_fixed_inner L hq hR hRR hw (z := (q : ℂ))
    ⟨hqU, by rw [hqn]; linarith, by rw [hqn]; linarith⟩ ha

end Hilbert16.AdditiveA
