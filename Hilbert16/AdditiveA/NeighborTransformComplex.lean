import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Hilbert16.AdditiveA.NeighborComplex
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransport
import Hilbert16.AdditiveA.Pending.AbsorbExp
import Hilbert16.AdditiveA.Pending.CurveTransport
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.NeighborPath
import Hilbert16.AdditiveA.Pending.PolygonArc
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SegmentNorm
import Hilbert16.AdditiveA.Pending.SegmentRe
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveA.Pending.TransformLipschitz
import Hilbert16.AdditiveA.Pending.TransformQuadratic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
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
# Fiber changes of neighboring anchors at complex lateral points

Along the same paths as for the graphs (the arc of the circle through `w` when
`|w| ≥ 2 q`, and the detour through the apex of the inner obstacle otherwise),
the linearized characteristics `c_i (ζ) = u exp (Λ_i ζ - Λ_i w)` of the two
anchors stay in the fiber disk when `|u|` is below `e ^ (-Ξ)` times the fiber
fraction; the solutions `T_i (ζ, c_i ζ)` of the lateral equation are compared at
the positive real base point by the comparison of neighboring anchors, and the
characteristics there differ by the integral of the slope difference, which is
controlled by the graph difference at complex points.
Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 16000000 in
/-- The fiber changes of neighboring anchors at a complex point `w` of the
polygon with `8 |w| ≤ R` and `8 q ≤ R`, on the fiber disk of radius the fiber
fraction times `exp (-Ξ)`, `Ξ = 5 |w| + 7 q + 8 C + 12 C / o`.
Source: `06-additive.tex:696–726`. -/
theorem neighbor_transform_complex {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (upper : Bool) (q R R' : ℝ) (z w₀ u : ℂ)
      (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q → 4 * q < R → R ≤ R' → z ∈ L.geometry.innerRoom upper q R →
      w₀ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R upper → 8 * ‖w₀‖ ≤ R → 8 * q ≤ R →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
        L.parameterRadius R' →
      ‖u‖ ≤ neighborFiberFraction (additiveARoomData S) * L.stateRadius *
        Real.exp (-(5 * ‖w₀‖ + 7 * q + 8 * neighborC S + 12 * neighborC S / L.geometry.obstacle)) →
      ‖L.transform upper q R (z, w₀, a) u - L.transform upper q R' (z, w₀, a) u‖ ≤
        K * neighborLoss S R ^ 4 * R * Real.exp (-(21 / 4) * R) *
          Real.exp (4 * (5 * ‖w₀‖ + 7 * q + 8 * neighborC S + 12 * neighborC S /
            L.geometry.obstacle)) := by
  classical
  set G := L.geometry with hG
  set r := L.stateRadius with hr
  set C := neighborC S with hC
  set Cs := neighborCs S with hCs
  set o := G.obstacle with ho_def
  set θ := neighborFiberFraction (additiveARoomData S) with hθdef
  set Mc := neighborCharacteristicBound (additiveARoomData S) with hMcdef
  have hr0 : 0 < r := L.stateRadius_positive
  have hrS : r < S.stateRadius / 4 := L.stateRadius_small
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hCs0 : 0 ≤ Cs := neighborCs_nonneg S
  have ho : 0 < o := G.obstacle_positive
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
  have hθ4 : θ ≤ 1 / 4 := by nlinarith
  refine ⟨(r + 11 * r ^ 2 * Cs) + θ * r ^ 2 * Cs * (4 + 6 / o), by positivity, ?_⟩
  intro upper q R R' z w₀ u a hq hR hRR hz hw₀ hw8 hq8 ha hu
  set Ξ₀ : ℝ := 5 * ‖w₀‖ + 7 * q + 4 * C + 6 * C / o with hΞ₀
  set Ξ : ℝ := 5 * ‖w₀‖ + 7 * q + 8 * C + 12 * C / o with hΞ
  set Γ := neighborLoss S R with hΓ
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR' : 4 * q < R' := by linarith
  have hΓ1 : 1 ≤ Γ := one_le_neighborLoss S hR1
  have hCo : 0 ≤ C / o := div_nonneg hC0 ho.le
  have hΞ₀0 : 0 ≤ Ξ₀ := by positivity
  have hΞ₀Ξ : Ξ₀ ≤ Ξ := by
    have : 6 * C / o ≤ 12 * C / o := by
      rw [div_le_div_iff_of_pos_right ho]; linarith
    linarith
  obtain ⟨hreal, hshort⟩ := neighbor_path_geometry G upper hq1 hR
  obtain ⟨-, -, hstar, -, hmono⟩ := polygon_facts G upper hq0 hR
  obtain ⟨hlow, harc⟩ := polygon_arc_facts G upper hq1 hR
  set U := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper with hU
  have hUR' : U ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := hmono R' hRR
  have hdomR : U ⊆ G.domain upper q R := fun ζ h =>
    Set.mem_union_left _ (Set.mem_union_left _ h)
  have hdomR' : U ⊆ G.domain upper q R' := fun ζ h =>
    Set.mem_union_left _ (Set.mem_union_left _ (hUR' h))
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
  have h0U : ∀ ζ ∈ U, ζ ≠ 0 := fun ζ h h' => by
    have := hlow ζ h; rw [h', norm_zero] at this
    have : 0 < G.obstacle * q / 2 := by positivity
    linarith
  have hnU : ∀ ζ ∈ U, 0 < ‖ζ‖ := fun ζ h => norm_pos_iff.mpr (h0U ζ h)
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
  have hμ'n : ∀ ζ ∈ U, ‖μ' ζ‖ ≤ 5 / 4 := by
    intro ζ h
    have hσ : ‖(S.sign : ℂ)‖ = 1 := by rcases S.sign_choice with h | h <;> simp [h]
    simp only [hμ', norm_mul, hσ, one_mul]
    have := norm_add_le (1 : ℂ) (Z ζ)
    rw [norm_one] at this
    linarith [hZ ζ h]
  -- the two graphs
  set v₁ : ℂ → ℂ := fun ζ => L.graph upper q R (P ζ) with hv₁def
  set v₂ : ℂ → ℂ := fun ζ => L.graph upper q R' (P ζ) with hv₂def
  set E : ℂ → ℂ → ℂ := fun ζ y => additiveAEquation G S upper q R (P ζ) y with hEdef
  have hv₁s : ∀ ζ ∈ U, ‖v₁ ζ‖ ≤ r / 16 :=
    fun ζ h => L.graph_small upper q R (P ζ) hq hR (hP ζ h)
  have hv₂s : ∀ ζ ∈ U, ‖v₂ ζ‖ ≤ r / 16 :=
    fun ζ h => L.graph_small upper q R' (P ζ) hq hR' (hP' ζ h)
  have hE : ∀ ζ ∈ U, ∀ y₁ y₂ : ℂ, ‖y₁‖ ≤ S.stateRadius / 2 → ‖y₂‖ ≤ S.stateRadius / 2 →
      ‖E ζ y₁ - E ζ y₂ - μ' ζ * (y₁ - y₂)‖ ≤ C / ‖ζ‖ * ‖y₁ - y₂‖ := by
    intro ζ h y₁ y₂ h₁ h₂
    have hz0 := h0U ζ h
    have hlip := (hfield ζ h).2.1 y₁ y₂ h₁ h₂
    have heq : E ζ y₁ - E ζ y₂ - μ' ζ * (y₁ - y₂) =
        (additiveAFieldValue G S upper q R (P ζ) y₁ -
          additiveAFieldValue G S upper q R (P ζ) y₂) / ζ := by
      simp only [hEdef, hμ', hZdef, additiveAEquation, hPdef]
      field_simp
      ring
    rw [heq, norm_div]
    rw [div_le_iff₀ (hnU ζ h)]
    calc _ ≤ 2 * S.field.bound / S.stateRadius * ‖y₁ - y₂‖ := hlip
      _ = C / ‖ζ‖ * ‖y₁ - y₂‖ * ‖ζ‖ := by
          rw [hC, neighborC]; field_simp [(hnU ζ h).ne']
  set δ : ℂ → ℂ := fun ζ => v₁ ζ - v₂ ζ with hδdef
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
  have hlamn : ∀ ζ ∈ U, ‖lam₁ ζ‖ ≤ 5 / 4 + C / ‖ζ‖ ∧ ‖lam₂ ζ‖ ≤ 5 / 4 + C / ‖ζ‖ := by
    intro ζ h
    have e1 : lam₁ ζ = μ' ζ + sl ζ (v₁ ζ) / ζ := by rw [← hlam₁ ζ h]; ring
    have e2 : lam₂ ζ = μ' ζ + sl ζ (v₂ ζ) / ζ := by rw [← hlam₂ ζ h]; ring
    constructor
    · rw [e1]
      exact (norm_add_le _ _).trans (add_le_add (hμ'n ζ h) (hslb ζ h _ (hv₁s ζ h)))
    · rw [e2]
      exact (norm_add_le _ _).trans (add_le_add (hμ'n ζ h) (hslb ζ h _ (hv₂s ζ h)))
  have hdiffn : ∀ ζ ∈ U, ‖lam₁ ζ - lam₂ ζ‖ ≤ Cs * ‖δ ζ‖ / ‖ζ‖ := by
    intro ζ h
    have e : lam₁ ζ - lam₂ ζ = (sl ζ (v₁ ζ) - sl ζ (v₂ ζ)) / ζ := by
      have h1 := hlam₁ ζ h
      have h2 := hlam₂ ζ h
      rw [sub_div]
      linear_combination h1 - h2
    rw [e, norm_div]
    have hl := hslip ζ h (v₁ ζ) (v₂ ζ) (by linarith [hv₁s ζ h]) (by linarith [hv₂s ζ h])
    exact div_le_div_of_nonneg_right hl (norm_nonneg _)
  -- the graph difference at points of modulus at most `|w₀| + 2 q`
  set δm : ℝ := r / 8 * Γ * Real.exp (-(21 / 4) * R) *
    Real.exp (5 * (‖w₀‖ + 2 * q) + 7 * q + 4 * C + 6 * C / o) with hδm
  have hδm0 : 0 ≤ δm := by rw [hδm]; positivity
  have hδb : ∀ ζ ∈ U, ‖ζ‖ ≤ ‖w₀‖ + 2 * q → ‖δ ζ‖ ≤ δm := by
    intro ζ h hζ
    have h1 := neighbor_graph_complex L hq hR hRR hz h (by linarith) ha
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    linarith
  -- the generic assembly along a path `Pt` from the real base point `b` to `w₀`
  have key : ∀ (Pt : Set ℂ) (b ℓ κ : ℝ), Pt ⊆ U → ((b : ℝ) : ℂ) ∈ Pt → w₀ ∈ Pt → q ≤ b → b ≤ R →
      0 ≤ ℓ → 0 ≤ κ → (∀ ζ ∈ Pt, ‖ζ‖ ≤ ‖w₀‖ + 2 * q) →
      (∀ H H' : ℂ → ℂ, (∀ ζ ∈ U, HasDerivAt H (H' ζ) ζ) → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
        (∀ ζ ∈ Pt, ‖H' ζ‖ ≤ A + B / ‖ζ‖) → ∀ ζ ∈ Pt, ‖H ζ - H w₀‖ ≤ A * ℓ + B * κ) →
      5 / 4 * ℓ + C * κ ≤ Ξ₀ → κ ≤ 4 + 6 / o →
      (∀ V : Set ℂ, V ⊆ U → Pt ⊆ V → ∀ f f' : ℂ → ℂ, (∀ ζ ∈ V, HasDerivAt f (f' ζ) ζ) →
        (∀ ζ ∈ V, ‖f' ζ - μ' ζ * f ζ‖ ≤ C / ‖ζ‖ * ‖f ζ‖) →
        ‖f w₀‖ ≤ ‖f ((b : ℝ) : ℂ)‖ * Real.exp Ξ₀) →
      ‖L.transform upper q R (z, w₀, a) u - L.transform upper q R' (z, w₀, a) u‖ ≤
        ((r + 11 * r ^ 2 * Cs) + θ * r ^ 2 * Cs * (4 + 6 / o)) * Γ ^ 4 * R *
          Real.exp (-(21 / 4) * R) * Real.exp (4 * Ξ) := by
    intro Pt b ℓ κ hPtU hbPt hwPt hqb hbR hℓ hκ hPtn hpath hℓκ hκo htr
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
    have huΞ : ‖u‖ * Real.exp Ξ₀ ≤ θ * r * Real.exp (Ξ₀ - Ξ) := by
      calc ‖u‖ * Real.exp Ξ₀ ≤ θ * r * Real.exp (-Ξ) * Real.exp Ξ₀ :=
            mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
        _ = θ * r * Real.exp (Ξ₀ - Ξ) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hexp1 : Real.exp (Ξ₀ - Ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have huθ : ‖u‖ * Real.exp Ξ₀ ≤ θ * r :=
      huΞ.trans (by
        have : 0 ≤ θ * r := by positivity
        nlinarith)
    set c₁ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₁ ζ - Λ₁ w₀) with hc₁def
    set c₂ : ℂ → ℂ := fun ζ => u * Complex.exp (Λ₂ ζ - Λ₂ w₀) with hc₂def
    have hc₁d : ∀ ζ ∈ U, HasDerivAt c₁ (lam₁ ζ * c₁ ζ) ζ := by
      intro ζ h
      have := (((hΛ₁ ζ h).sub_const (Λ₁ w₀)).cexp).const_mul u
      exact this.congr_deriv (by simp only [hc₁def]; ring)
    have hc₂d : ∀ ζ ∈ U, HasDerivAt c₂ (lam₂ ζ * c₂ ζ) ζ := by
      intro ζ h
      have := (((hΛ₂ ζ h).sub_const (Λ₂ w₀)).cexp).const_mul u
      exact this.congr_deriv (by simp only [hc₂def]; ring)
    have hΛb₁ : ∀ ζ ∈ Pt, ‖Λ₁ ζ - Λ₁ w₀‖ ≤ Ξ₀ := fun ζ h =>
      (hpath Λ₁ lam₁ hΛ₁ (5 / 4) C (by norm_num) hC0 (fun ζ' h' => (hlamn ζ' (hPtU h')).1) ζ h).trans
        (by linarith)
    have hΛb₂ : ∀ ζ ∈ Pt, ‖Λ₂ ζ - Λ₂ w₀‖ ≤ Ξ₀ := fun ζ h =>
      (hpath Λ₂ lam₂ hΛ₂ (5 / 4) C (by norm_num) hC0 (fun ζ' h' => (hlamn ζ' (hPtU h')).2) ζ h).trans
        (by linarith)
    have hcexp : ∀ X : ℂ, ‖X‖ ≤ Ξ₀ → ‖u * Complex.exp X‖ ≤ ‖u‖ * Real.exp Ξ₀ := by
      intro X hX
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ hu0
      exact (Complex.norm_exp_le_exp_norm X).trans (Real.exp_le_exp.mpr hX)
    have hcPt₁ : ∀ ζ ∈ Pt, ‖c₁ ζ‖ ≤ θ * r := fun ζ h => (hcexp _ (hΛb₁ ζ h)).trans huθ
    have hcPt₂ : ∀ ζ ∈ Pt, ‖c₂ ζ‖ ≤ θ * r := fun ζ h => (hcexp _ (hΛb₂ ζ h)).trans huθ
    have hθr : θ * r ≤ r / 4 := by nlinarith
    set V : Set ℂ := {ζ | ζ ∈ U ∧ ‖c₁ ζ‖ < r ∧ ‖c₂ ζ‖ < r} with hVdef
    have hPtV : Pt ⊆ V := fun ζ h =>
      ⟨hPtU h, by linarith [hcPt₁ ζ h], by linarith [hcPt₂ ζ h]⟩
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
    have hdw := htr V hVU hPtV d _ hdd hdle
    have hcw₁ : c₁ w₀ = u := by simp [hc₁def]
    have hcw₂ : c₂ w₀ = u := by simp [hc₂def]
    have hdw' : d w₀ = L.transform upper q R (z, w₀, a) u -
        L.transform upper q R' (z, w₀, a) u := by
      simp only [hddef, hY₁def, hY₂def, hcw₁, hcw₂, hPdef]
    -- the base point
    set bc : ℂ := ((b : ℝ) : ℂ) with hbc
    have hbU := hPtU hbPt
    have hcb₁ := hcPt₁ bc hbPt
    have hcb₂ := hcPt₂ bc hbPt
    have hNT := (neighbor_fixed_inner L hq hR hRR (w := b) ⟨hqb, hbR⟩ hz ha).2 (c₁ bc) hcb₁
    have hlipT := transform_lipschitz L hq hR' (hP' bc hbU) (u₁ := c₁ bc) (u₂ := c₂ bc)
      (by linarith) (by linarith)
    -- the characteristics at the base point
    set Hb : ℂ := (Λ₁ bc - Λ₁ w₀) - (Λ₂ bc - Λ₂ w₀) with hHbdef
    have hHb : ‖Hb‖ ≤ Cs * δm * κ := by
      have h := hpath (fun ζ => Λ₁ ζ - Λ₂ ζ) (fun ζ => lam₁ ζ - lam₂ ζ)
        (fun ζ h => (hΛ₁ ζ h).sub (hΛ₂ ζ h)) 0 (Cs * δm) le_rfl (by positivity)
        (fun ζ h => by
          rw [zero_add]
          calc ‖lam₁ ζ - lam₂ ζ‖ ≤ Cs * ‖δ ζ‖ / ‖ζ‖ := hdiffn ζ (hPtU h)
            _ ≤ Cs * δm / ‖ζ‖ := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hδb ζ (hPtU h) (hPtn ζ h)) hCs0) (norm_nonneg _))
        bc hbPt
      have e : Λ₁ bc - Λ₂ bc - (Λ₁ w₀ - Λ₂ w₀) = Hb := by rw [hHbdef]; ring
      rw [e] at h
      linarith
    have hc12 : ‖c₁ bc - c₂ bc‖ ≤ 2 * (‖c₁ bc‖ + ‖c₂ bc‖) * ‖Hb‖ := by
      have e : c₁ bc = c₂ bc * Complex.exp Hb := by
        simp only [hc₁def, hc₂def, hHbdef, mul_assoc, ← Complex.exp_add]
        congr 2; ring
      by_cases hH1 : ‖Hb‖ ≤ 1
      · have h1 := Complex.norm_exp_sub_one_le hH1
        have e2 : c₁ bc - c₂ bc = c₂ bc * (Complex.exp Hb - 1) := by rw [e]; ring
        rw [e2, norm_mul]
        nlinarith [norm_nonneg (c₁ bc), norm_nonneg (c₂ bc), norm_nonneg Hb]
      · push_neg at hH1
        calc ‖c₁ bc - c₂ bc‖ ≤ ‖c₁ bc‖ + ‖c₂ bc‖ := norm_sub_le _ _
          _ ≤ 2 * (‖c₁ bc‖ + ‖c₂ bc‖) * ‖Hb‖ := by
            nlinarith [norm_nonneg (c₁ bc), norm_nonneg (c₂ bc)]
    have hcb₁' : ‖c₁ bc‖ ≤ θ * r * Real.exp (Ξ₀ - Ξ) := (hcexp _ (hΛb₁ bc hbPt)).trans huΞ
    have hcb₂' : ‖c₂ bc‖ ≤ θ * r * Real.exp (Ξ₀ - Ξ) := (hcexp _ (hΛb₂ bc hbPt)).trans huΞ
    have hdb : ‖d bc‖ ≤ (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) +
        8 * (θ * r * Real.exp (Ξ₀ - Ξ)) * (Cs * δm * κ) := by
      have e : d bc = (L.transform upper q R (P bc) (c₁ bc) -
          L.transform upper q R' (P bc) (c₁ bc)) +
          (L.transform upper q R' (P bc) (c₁ bc) - L.transform upper q R' (P bc) (c₂ bc)) := by
        simp only [hddef, hY₁def, hY₂def]; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add hNT ?_)
      have hHb0 : 0 ≤ ‖Hb‖ := norm_nonneg _
      calc _ ≤ 2 * ‖c₁ bc - c₂ bc‖ := hlipT
        _ ≤ 2 * (2 * (‖c₁ bc‖ + ‖c₂ bc‖) * ‖Hb‖) := by linarith
        _ ≤ 2 * (2 * (θ * r * Real.exp (Ξ₀ - Ξ) + θ * r * Real.exp (Ξ₀ - Ξ)) *
              (Cs * δm * κ)) := by
            gcongr
        _ = _ := by ring
    -- conclusion
    rw [← hdw']
    have hfinal := hdw.trans (mul_le_mul_of_nonneg_right hdb (Real.exp_pos _).le)
    refine hfinal.trans ?_
    have hΓ4 : Γ ≤ Γ ^ 4 := by
      calc Γ = Γ * 1 := (mul_one _).symm
        _ ≤ Γ * Γ ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hΓ1) (by linarith)
        _ = Γ ^ 4 := by ring
    have hE0 : 0 ≤ Real.exp (-(21 / 4) * R) := (Real.exp_pos _).le
    -- first part
    have hA : (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) * Real.exp Ξ₀ ≤
        (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) * Real.exp (4 * Ξ) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    -- second part
    have hB : 8 * (θ * r * Real.exp (Ξ₀ - Ξ)) * (Cs * δm * κ) * Real.exp Ξ₀ ≤
        θ * r ^ 2 * Cs * (4 + 6 / o) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) *
          Real.exp (4 * Ξ) := by
      have hexp : Real.exp (Ξ₀ - Ξ) * Real.exp (5 * (‖w₀‖ + 2 * q) + 7 * q + 4 * C + 6 * C / o) *
          Real.exp Ξ₀ ≤ Real.exp (4 * Ξ) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ ‖w₀‖ := norm_nonneg _
        simp only [hΞ₀, hΞ]
        linarith [hCo, mul_div_assoc (6 : ℝ) C o, mul_div_assoc (12 : ℝ) C o, hq0, hC0]
      have hκ' : κ ≤ 4 + 6 / o := hκo
      have hRΓ : Γ ≤ Γ ^ 4 * R := by nlinarith [hΓ4]
      calc 8 * (θ * r * Real.exp (Ξ₀ - Ξ)) * (Cs * δm * κ) * Real.exp Ξ₀
          = θ * r ^ 2 * Cs * κ * Γ * Real.exp (-(21 / 4) * R) *
              (Real.exp (Ξ₀ - Ξ) *
                Real.exp (5 * (‖w₀‖ + 2 * q) + 7 * q + 4 * C + 6 * C / o) * Real.exp Ξ₀) := by
            rw [hδm]; ring
        _ ≤ θ * r ^ 2 * Cs * (4 + 6 / o) * (Γ ^ 4 * R) * Real.exp (-(21 / 4) * R) *
              Real.exp (4 * Ξ) := by
            gcongr
        _ = _ := by ring
    calc ((r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) +
          8 * (θ * r * Real.exp (Ξ₀ - Ξ)) * (Cs * δm * κ)) * Real.exp Ξ₀
        = (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) * Real.exp Ξ₀ +
          8 * (θ * r * Real.exp (Ξ₀ - Ξ)) * (Cs * δm * κ) * Real.exp Ξ₀ := by ring
      _ ≤ _ := by
          have := add_le_add hA hB
          refine this.trans (le_of_eq ?_)
          ring
  -- the two paths
  have hw₀U : w₀ ∈ U := hw₀
  by_cases h2q : 2 * q ≤ ‖w₀‖
  · -- along the arc of the circle through `w₀`
    obtain ⟨φ, hφ, hw₀eq, harcU⟩ := harc w₀ hw₀ h2q (by linarith)
    set ρ := ‖w₀‖ with hρdef
    have hρ0 : 0 < ρ := by linarith
    set γ : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp (((t * φ : ℝ) : ℂ) * Complex.I) with hγdef
    have hγd : ∀ t : ℝ, HasDerivAt γ (γ t * ((φ : ℂ) * Complex.I)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => ((t * φ : ℝ) : ℂ) * Complex.I) ((φ : ℂ) * Complex.I) t := by
        have := (((hasDerivAt_id t).mul_const φ).ofReal_comp).mul_const Complex.I
        simpa using this
      have h2 := (h1.cexp).const_mul (ρ : ℂ)
      simp only [hγdef]
      convert h2 using 1
      ring
    have hγn : ∀ t : ℝ, ‖γ t‖ = ρ := by
      intro t
      simp only [hγdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ0]
    have hγ'n : ∀ t : ℝ, ‖γ t * ((φ : ℂ) * Complex.I)‖ = ρ * |φ| := by
      intro t
      rw [norm_mul, hγn, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hγ0 : γ 0 = ((ρ : ℝ) : ℂ) := by simp [hγdef]
    have hγ1 : γ 1 = w₀ := by
      simp only [hγdef, one_mul]
      exact hw₀eq.symm
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := harcU
    set Pt : Set ℂ := γ '' Icc (0 : ℝ) 1 with hPtdef
    have hPtU : Pt ⊆ U := by rintro ζ ⟨t, ht, rfl⟩; exact hγU t ht
    have hbPt : ((ρ : ℝ) : ℂ) ∈ Pt := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
    have hwPt : w₀ ∈ Pt := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
    refine key Pt ρ (4 * ρ) 4 hPtU hbPt hwPt (by linarith) (by linarith) (by positivity) (by norm_num)
      ?_ ?_ ?_ ?_ ?_
    · rintro ζ ⟨t, -, rfl⟩; rw [hγn]; linarith
    · intro H H' hH A B hA hB hHb ζ hζ
      obtain ⟨t₀, ht₀, rfl⟩ := hζ
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => H (γ t))
        (f' := fun t => H' (γ t) * (γ t * ((φ : ℂ) * Complex.I))) (C := (A + B / ρ) * (ρ * 4))
        (a := t₀) (b := 1)
        (fun t ht => ((hH (γ t) (hγU t ⟨ht₀.1.trans ht.1, ht.2⟩)).comp t (hγd t)).hasDerivWithinAt)
        (fun t ht => by
          have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans ht.1, ht.2.le⟩
          rw [norm_mul, hγ'n]
          have h1 := hHb (γ t) ⟨t, htI, rfl⟩
          rw [hγn] at h1
          have h2 : ρ * |φ| ≤ ρ * 4 := mul_le_mul_of_nonneg_left hφ hρ0.le
          have h3 : 0 ≤ A + B / ρ := by positivity
          exact mul_le_mul h1 h2 (by positivity) h3) 1 ⟨ht₀.2, le_rfl⟩
      rw [hγ1] at hseg
      rw [norm_sub_rev]
      calc ‖H w₀ - H (γ t₀)‖ ≤ (A + B / ρ) * (ρ * 4) * (1 - t₀) := hseg
        _ ≤ (A + B / ρ) * (ρ * 4) * 1 := by
            refine mul_le_mul_of_nonneg_left (by linarith [ht₀.1]) (by positivity)
        _ = A * (4 * ρ) + B * 4 := by field_simp
    · simp only [hΞ₀]
      have : 0 ≤ 6 * C / o := by positivity
      linarith
    · have : 0 ≤ 6 / o := by positivity
      linarith
    · intro V hV hPtV f f' hf hle
      have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht => hPtV ⟨t, ht, rfl⟩
      have hct := curve_transport (f := f) (f' := f') (μ := μ) (μ' := μ') (γ := γ)
        (γ' := fun t => γ t * ((φ : ℂ) * Complex.I)) (C := C) (κ := |φ|) hC0 (abs_nonneg _)
        (fun t _ => hγd t) (fun t ht => h0U _ (hγU t ht))
        (fun t _ => by rw [hγ'n, hγn, mul_comm])
        (fun t ht => hf _ (hγV t ht)) (fun t ht => hμ _ (hγU t ht)) (fun t ht => hle _ (hγV t ht))
      have hMre : (μ (γ 1) - μ (γ 0)).re ≤ 5 * ρ := by
        have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => μ (γ t))
          (f' := fun t => μ' (γ t) * (γ t * ((φ : ℂ) * Complex.I))) (C := 5 / 4 * (ρ * 4))
          (a := 0) (b := 1)
          (fun t ht => ((hμ (γ t) (hγU t ht)).comp t (hγd t)).hasDerivWithinAt)
          (fun t ht => by
            rw [norm_mul (μ' (γ t)), hγ'n]
            have := hμ'n (γ t) (hγU t (Ico_subset_Icc_self ht))
            have : ρ * |φ| ≤ ρ * 4 := mul_le_mul_of_nonneg_left hφ hρ0.le
            have h0 : 0 ≤ ρ * |φ| := by positivity
            nlinarith [norm_nonneg (μ' (γ t))]) 1 ⟨zero_le_one, le_rfl⟩
        calc (μ (γ 1) - μ (γ 0)).re ≤ ‖μ (γ 1) - μ (γ 0)‖ := Complex.re_le_norm _
          _ ≤ 5 / 4 * (ρ * 4) * (1 - 0) := hseg
          _ = 5 * ρ := by ring
      have h1 := hct.1
      rw [hγ1, hγ0] at h1
      rw [hγ1, hγ0] at hMre
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
      simp only [hΞ₀]
      have : C * |φ| ≤ 4 * C := by nlinarith
      have : 0 ≤ 6 * C / o := by positivity
      linarith
  · -- through the apex of the obstacle
    push_neg at h2q
    set ι : ℂ := lateralApex upper * (q : ℂ) with hιdef
    have hιn : ‖ι‖ = q := by
      have : ‖lateralApex upper‖ = 1 := by
        unfold lateralApex; split_ifs <;> simp
      rw [hιdef, norm_mul, this, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    have hqn : ‖((q : ℝ) : ℂ)‖ = q := by simp [abs_of_pos hq0]
    have hleg1 : ∀ s ∈ Icc (0 : ℝ) 1, (q : ℂ) + (s : ℂ) * (ι - q) ∈ U ∧
        q / 2 ≤ ‖(q : ℂ) + (s : ℂ) * (ι - q)‖ := by
      intro s hs
      obtain ⟨h1, h2, -⟩ := hshort 1 (Or.inl rfl) s hs
      simp only [Complex.ofReal_one, one_mul] at h1 h2
      exact ⟨h1, h2⟩
    have hleg2 : ∀ s ∈ Icc (0 : ℝ) 1, ι + (s : ℂ) * (w₀ - ι) ∈ U ∧
        o * q / 2 ≤ ‖ι + (s : ℂ) * (w₀ - ι)‖ := by
      intro s hs
      have h := hstar w₀ hw₀ s hs
      exact ⟨h, hlow _ h⟩
    have hd1 : ‖ι - (q : ℂ)‖ ≤ 2 * q := by
      have := norm_sub_le ι (q : ℂ)
      rw [hιn, hqn] at this
      linarith
    have hd2 : ‖w₀ - ι‖ ≤ 3 * q := by
      have := norm_sub_le w₀ ι
      rw [hιn] at this
      linarith
    -- norms along the legs
    have hn1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖(q : ℂ) + (s : ℂ) * (ι - q)‖ ≤ q := by
      intro s hs
      have e : (q : ℂ) + (s : ℂ) * (ι - q) = ((1 - s : ℝ) : ℂ) * (q : ℂ) + (s : ℂ) * ι := by
        push_cast; ring
      have h1 : ‖((1 - s : ℝ) : ℂ) * (q : ℂ)‖ = (1 - s) * q := by
        rw [norm_mul, hqn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have h2 : ‖(s : ℂ) * ι‖ = s * q := by
        rw [norm_mul, hιn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      rw [e]
      calc _ ≤ ‖((1 - s : ℝ) : ℂ) * (q : ℂ)‖ + ‖(s : ℂ) * ι‖ := norm_add_le _ _
        _ = (1 - s) * q + s * q := by rw [h1, h2]
        _ = q := by ring
    have hn2 : ∀ s ∈ Icc (0 : ℝ) 1, ‖ι + (s : ℂ) * (w₀ - ι)‖ ≤ ‖w₀‖ + q := by
      intro s hs
      have e : ι + (s : ℂ) * (w₀ - ι) = ((1 - s : ℝ) : ℂ) * ι + (s : ℂ) * w₀ := by
        push_cast; ring
      have h1 : ‖((1 - s : ℝ) : ℂ) * ι‖ = (1 - s) * q := by
        rw [norm_mul, hιn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have h2 : ‖(s : ℂ) * w₀‖ = s * ‖w₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      rw [e]
      calc _ ≤ ‖((1 - s : ℝ) : ℂ) * ι‖ + ‖(s : ℂ) * w₀‖ := norm_add_le _ _
        _ = (1 - s) * q + s * ‖w₀‖ := by rw [h1, h2]
        _ ≤ ‖w₀‖ + q := by nlinarith [hs.1, hs.2, norm_nonneg w₀]
    set Pt : Set ℂ := {ζ | (∃ s ∈ Icc (0 : ℝ) 1, ζ = (q : ℂ) + (s : ℂ) * (ι - q)) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, ζ = ι + (s : ℂ) * (w₀ - ι))} with hPtdef
    have hPtU : Pt ⊆ U := by
      rintro ζ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact (hleg1 s hs).1
      · exact (hleg2 s hs).1
    have hbPt : ((q : ℝ) : ℂ) ∈ Pt := Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hιPt : ι ∈ Pt := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hwPt : w₀ ∈ Pt := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    -- sub-segments of the legs
    have hsub : ∀ (A B : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        (A + (s : ℂ) * (B - A)) + (t : ℂ) * (B - (A + (s : ℂ) * (B - A))) =
          A + ((s + t * (1 - s) : ℝ) : ℂ) * (B - A) ∧ s + t * (1 - s) ∈ Icc (0 : ℝ) 1 := by
      intro A B s hs t ht
      refine ⟨by push_cast; ring, ?_, ?_⟩
      · nlinarith [hs.1, hs.2, ht.1, ht.2]
      · nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hsegleg : ∀ (A B : ℂ) (m : ℝ), 0 < m →
        (∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ U ∧ m ≤ ‖A + (s : ℂ) * (B - A)‖) →
        (∀ s ∈ Icc (0 : ℝ) 1, A + (s : ℂ) * (B - A) ∈ Pt) →
        ∀ H H' : ℂ → ℂ, (∀ ζ ∈ U, HasDerivAt H (H' ζ) ζ) → ∀ A' B' : ℝ, 0 ≤ A' → 0 ≤ B' →
        (∀ ζ ∈ Pt, ‖H' ζ‖ ≤ A' + B' / ‖ζ‖) → ∀ s ∈ Icc (0 : ℝ) 1,
        ‖H B - H (A + (s : ℂ) * (B - A))‖ ≤ (A' + B' / m) * ‖B - A‖ := by
      intro A B m hm hleg hlegPt H H' hH A' B' hA' hB' hHb s hs
      set ζs := A + (s : ℂ) * (B - A) with hζs
      have h := norm_sub_le_of_segment (H := H) (H' := H') (A := ζs) (B := B)
        (M := A' + B' / m)
        (fun t ht => by
          rw [(hsub A B s hs t ht).1]; exact hH _ (hleg _ (hsub A B s hs t ht).2).1)
        (fun t ht => by
          rw [(hsub A B s hs t ht).1]
          have hm' := (hleg _ (hsub A B s hs t ht).2).2
          refine (hHb _ (hlegPt _ (hsub A B s hs t ht).2)).trans (add_le_add le_rfl ?_)
          exact div_le_div_of_nonneg_left hB' hm hm')
      have hlen : ‖B - ζs‖ ≤ ‖B - A‖ := by
        have e : B - ζs = ((1 - s : ℝ) : ℂ) * (B - A) := by rw [hζs]; push_cast; ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
        nlinarith [hs.1, norm_nonneg (B - A)]
      refine h.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hleg1' : ∀ s ∈ Icc (0 : ℝ) 1, (q : ℂ) + (s : ℂ) * (ι - q) ∈ U ∧
        q / 2 ≤ ‖(q : ℂ) + (s : ℂ) * (ι - q)‖ := hleg1
    have hleg2' : ∀ s ∈ Icc (0 : ℝ) 1, ι + (s : ℂ) * (w₀ - ι) ∈ U ∧
        o * q / 2 ≤ ‖ι + (s : ℂ) * (w₀ - ι)‖ := hleg2
    refine key Pt q (5 * q) (4 + 6 / o) hPtU hbPt hwPt le_rfl (by linarith) (by positivity)
      (by positivity) ?_ ?_ ?_ le_rfl ?_
    · rintro ζ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · linarith [hn1 s hs, norm_nonneg w₀]
      · linarith [hn2 s hs]
    · intro H H' hH A B hA hB hHb ζ hζ
      have hL2 := hsegleg ι w₀ (o * q / 2) (by positivity) hleg2'
        (fun s hs => Or.inr ⟨s, hs, rfl⟩) H H' hH A B hA hB hHb
      have hL1 := hsegleg (q : ℂ) ι (q / 2) (by positivity) hleg1'
        (fun s hs => Or.inl ⟨s, hs, rfl⟩) H H' hH A B hA hB hHb
      have hB1 : (A + B / (o * q / 2)) * ‖w₀ - ι‖ ≤ A * (3 * q) + B * (6 / o) := by
        have : (A + B / (o * q / 2)) * (3 * q) = A * (3 * q) + B * (6 / o) := by
          field_simp; ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      have hB2 : (A + B / (q / 2)) * ‖ι - (q : ℂ)‖ ≤ A * (2 * q) + B * 4 := by
        have : (A + B / (q / 2)) * (2 * q) = A * (2 * q) + B * 4 := by
          field_simp; ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      have h6 : 0 ≤ B * (6 / o) := by positivity
      rcases hζ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · have h1 := hL1 s hs
        have h2 := hL2 0 ⟨le_rfl, zero_le_one⟩
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
        calc ‖H ((q : ℂ) + (s : ℂ) * (ι - q)) - H w₀‖
            ≤ ‖H ι - H ((q : ℂ) + (s : ℂ) * (ι - q))‖ + ‖H w₀ - H ι‖ := by
              rw [norm_sub_rev (H ι), norm_sub_rev (H w₀)]
              have := norm_sub_le_norm_sub_add_norm_sub (H ((q : ℂ) + (s : ℂ) * (ι - q)))
                (H ι) (H w₀)
              linarith
          _ ≤ A * (2 * q) + B * 4 + (A * (3 * q) + B * (6 / o)) := by
              linarith
          _ = A * (5 * q) + B * (4 + 6 / o) := by ring
      · have h2 := hL2 s hs
        rw [norm_sub_rev]
        calc _ ≤ _ := h2
          _ ≤ A * (3 * q) + B * (6 / o) := hB1
          _ ≤ A * (5 * q) + B * (4 + 6 / o) := by nlinarith
    · simp only [hΞ₀]
      have : C * (4 + 6 / o) = 4 * C + 6 * C / o := by field_simp
      have : 0 ≤ ‖w₀‖ := norm_nonneg _
      nlinarith
    · intro V hV hPtV f f' hf hle
      have hμV : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ := fun ζ h => hμ ζ (hV h)
      have pt1 := pathTransport_short (μ := μ) (μ' := μ') (V := V) hC0 hμV (A := (q : ℂ)) (B := ι)
        (m := q / 2) (by positivity) (fun s hs => hPtV (Or.inl ⟨s, hs, rfl⟩))
        (fun s hs => (hleg1 s hs).2) (s₀ := 1) ⟨zero_le_one, le_rfl⟩
      have pt2 := pathTransport_short (μ := μ) (μ' := μ') (V := V) hC0 hμV (A := ι) (B := w₀)
        (m := o * q / 2) (by positivity) (fun s hs => hPtV (Or.inr ⟨s, hs, rfl⟩))
        (fun s hs => (hleg2 s hs).2) (s₀ := 1) ⟨zero_le_one, le_rfl⟩
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at pt1 pt2
      have pt := pt1.trans pt2
      have h1 := (pt.2 f f' hf hle).1
      have hre1 : (μ ι - μ (q : ℂ)).re ≤ 5 / 4 * ‖ι - (q : ℂ)‖ :=
        re_sub_le_of_segment (fun s hs => hμ _ (hleg1 s hs).1) (fun s hs => by
          calc (μ' ((q : ℂ) + (s : ℂ) * (ι - q)) * (ι - q)).re
              ≤ ‖μ' ((q : ℂ) + (s : ℂ) * (ι - q)) * (ι - q)‖ := Complex.re_le_norm _
            _ ≤ 5 / 4 * ‖ι - (q : ℂ)‖ := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hμ'n _ (hleg1 s hs).1) (norm_nonneg _))
      have hre2 : (μ w₀ - μ ι).re ≤ 5 / 4 * ‖w₀ - ι‖ :=
        re_sub_le_of_segment (fun s hs => hμ _ (hleg2 s hs).1) (fun s hs => by
          calc (μ' (ι + (s : ℂ) * (w₀ - ι)) * (w₀ - ι)).re
              ≤ ‖μ' (ι + (s : ℂ) * (w₀ - ι)) * (w₀ - ι)‖ := Complex.re_le_norm _
            _ ≤ 5 / 4 * ‖w₀ - ι‖ := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hμ'n _ (hleg2 s hs).1) (norm_nonneg _))
      have hγ1 : Real.exp (C * ‖ι - (q : ℂ)‖ / (q / 2)) ≤ Real.exp (4 * C) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hγ2 : Real.exp (C * ‖w₀ - ι‖ / (o * q / 2)) ≤ Real.exp (6 * C / o) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ (by positivity)]
        have : 6 * C / o * (o * q / 2) = 3 * C * q := by
          field_simp; ring
        rw [this]
        nlinarith
      have hre : (μ w₀ - μ (q : ℂ)).re ≤ 7 * q := by
        have e : (μ w₀ - μ (q : ℂ)).re = (μ ι - μ (q : ℂ)).re + (μ w₀ - μ ι).re := by
          simp only [Complex.sub_re]; ring
        rw [e]; nlinarith
      calc ‖f w₀‖ ≤ ‖f (q : ℂ)‖ * Real.exp ((μ w₀ - μ (q : ℂ)).re) *
            (Real.exp (C * ‖ι - (q : ℂ)‖ / (q / 2)) *
              Real.exp (C * ‖w₀ - ι‖ / (o * q / 2))) := h1
        _ ≤ ‖f (q : ℂ)‖ * Real.exp (7 * q) * (Real.exp (4 * C) * Real.exp (6 * C / o)) := by
            gcongr
        _ = ‖f (q : ℂ)‖ * Real.exp (7 * q + 4 * C + 6 * C / o) := by
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ ‖f ((q : ℝ) : ℂ)‖ * Real.exp Ξ₀ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            simp only [hΞ₀]
            have : 0 ≤ ‖w₀‖ := norm_nonneg _
            linarith

end Hilbert16.AdditiveA
