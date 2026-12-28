import Hilbert16.AdditiveA.NeighborComplex
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborEntries
import Hilbert16.AdditiveA.Pending.ConjugateGronwall
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.NeighborPath
import Hilbert16.AdditiveA.Pending.PolygonArc
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.TransformCurve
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
/-! # Neighbouring outer moduli of the lateral graphs up to the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

set_option maxHeartbeats 8000000 in
/-- Neighboring outer moduli at a complex point of the polygon whose modulus is at
least `2 q`: the graph difference is transported along the circular arc through the
point to the positive real axis, where the comparison of neighboring anchors applies.
Source: `06-additive.tex:696–726`. -/
private theorem neighbor_graph_arc {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hRR : R ≤ R') {z : ℂ} (hz : z ∈ L.geometry.innerRoom upper q R) {w₀ : ℂ}
    (hw₀ : w₀ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper) (hw₀R : ‖w₀‖ ≤ R) (h2q : 2 * q ≤ ‖w₀‖)
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R') :
    ‖L.graph upper q R (z, w₀, a) - L.graph upper q R' (z, w₀, a)‖ ≤
      L.stateRadius / 8 * neighborLoss S R * Real.exp (-(21 / 4) * R) *
        Real.exp (5 * ‖w₀‖ + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) := by
  classical
  set G := L.geometry with hG
  set r := L.stateRadius with hr
  set C := neighborC S with hC
  set Γ := neighborLoss S R with hΓ
  have hr0 : 0 < r := L.stateRadius_positive
  have hrS : r < S.stateRadius / 4 := L.stateRadius_small
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR' : 4 * q < R' := by linarith
  have ho : 0 < G.obstacle := G.obstacle_positive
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
  have h0U : ∀ ζ ∈ U, ζ ≠ 0 := fun ζ h h' => by
    have := hlow ζ h; rw [h', norm_zero] at this
    have : 0 < G.obstacle * q / 2 := by positivity
    linarith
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
    have hz0 := h0U ζ h
    have hlip := (hfield ζ h).2.1 y₁ y₂ h₁ h₂
    have heq : E ζ y₁ - E ζ y₂ - μ' ζ * (y₁ - y₂) =
        (additiveAFieldValue G S upper q R (P ζ) y₁ -
          additiveAFieldValue G S upper q R (P ζ) y₂) / ζ := by
      simp only [hEdef, hμ', hZdef, additiveAEquation, hPdef]
      field_simp
      ring
    rw [heq, norm_div]
    have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hz0
    rw [div_le_iff₀ hn]
    calc _ ≤ 2 * S.field.bound / S.stateRadius * ‖y₁ - y₂‖ := hlip
      _ = C / ‖ζ‖ * ‖y₁ - y₂‖ * ‖ζ‖ := by rw [hC, neighborC]; field_simp
  have hhalf : r / 16 ≤ S.stateRadius / 2 := by linarith
  set δ : ℂ → ℂ := fun ζ => v₁ ζ - v₂ ζ with hδdef
  have hδd : ∀ ζ ∈ U, HasDerivAt δ (E ζ (v₁ ζ) - E ζ (v₂ ζ)) ζ :=
    fun ζ h => (hv₁ ζ h).sub (hv₂ ζ h)
  have hδle : ∀ ζ ∈ U, ‖(E ζ (v₁ ζ) - E ζ (v₂ ζ)) - μ' ζ * δ ζ‖ ≤ C / ‖ζ‖ * ‖δ ζ‖ :=
    fun ζ h => hE ζ h _ _ ((hv₁s ζ h).trans hhalf) ((hv₂s ζ h).trans hhalf)
  have hδw : δ w₀ = L.graph upper q R (z, w₀, a) - L.graph upper q R' (z, w₀, a) := rfl
  rw [← hδw]
  have hbase : ∀ ρ : ℝ, q ≤ ρ → ρ ≤ R → ‖δ (ρ : ℂ)‖ ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) :=
    fun ρ h1 h2 => (neighbor_fixed_inner L hq hR hRR (w := ρ) ⟨h1, h2⟩ hz ha).1
  have hΓ1 : 1 ≤ Γ := one_le_neighborLoss S hR1
  have hfac0 : 0 ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) := by positivity
  have hCo : 0 ≤ C / G.obstacle := div_nonneg hC0 ho.le
  obtain ⟨φ, hφ, hw₀eq, harcU⟩ := harc w₀ hw₀ h2q (by linarith)
  set ρ := ‖w₀‖ with hρdef
  have hρ0 : 0 < ρ := by linarith
  set γ : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp (((θ * φ : ℝ) : ℂ) * Complex.I) with hγdef
  have hγd : ∀ θ : ℝ, HasDerivAt γ (γ θ * ((φ : ℂ) * Complex.I)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => ((t * φ : ℝ) : ℂ) * Complex.I) ((φ : ℂ) * Complex.I) θ := by
      have := (((hasDerivAt_id θ).mul_const φ).ofReal_comp).mul_const Complex.I
      simpa using this
    have h2 := (h1.cexp).const_mul (ρ : ℂ)
    simp only [hγdef]
    convert h2 using 1
    ring
  have hγn : ∀ θ : ℝ, ‖γ θ‖ = ρ := by
    intro θ
    simp only [hγdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ0]
  have hγ0 : γ 0 = (ρ : ℂ) := by simp [hγdef]
  have hγ1 : γ 1 = w₀ := by
    simp only [hγdef, one_mul]
    exact hw₀eq.symm
  have hγU : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ U := harcU
  have hgron := norm_le_of_deriv_sub_mul_le (f := fun θ => δ (γ θ))
    (F := fun θ => (E (γ θ) (v₁ (γ θ)) - E (γ θ) (v₂ (γ θ))) * (γ θ * ((φ : ℂ) * Complex.I)))
    (M := fun θ => μ (γ θ)) (m := fun θ => μ' (γ θ) * (γ θ * ((φ : ℂ) * Complex.I)))
    (a := 0) (b := 1) (K := C * |φ|) zero_le_one (mul_nonneg hC0 (abs_nonneg _))
    (fun θ hθ => (hδd (γ θ) (hγU θ hθ)).comp θ (hγd θ))
    (fun θ hθ => (hμ (γ θ) (hγU θ hθ)).comp θ (hγd θ))
    (fun θ hθ => by
      have hle := hδle (γ θ) (hγU θ hθ)
      have e : (E (γ θ) (v₁ (γ θ)) - E (γ θ) (v₂ (γ θ))) * (γ θ * ((φ : ℂ) * Complex.I)) -
          μ' (γ θ) * (γ θ * ((φ : ℂ) * Complex.I)) * δ (γ θ) =
          ((E (γ θ) (v₁ (γ θ)) - E (γ θ) (v₂ (γ θ))) - μ' (γ θ) * δ (γ θ)) *
            (γ θ * ((φ : ℂ) * Complex.I)) := by ring
      rw [e, norm_mul]
      have hn : ‖γ θ * ((φ : ℂ) * Complex.I)‖ = ρ * |φ| := by
        rw [norm_mul, hγn, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      calc ‖(E (γ θ) (v₁ (γ θ)) - E (γ θ) (v₂ (γ θ))) - μ' (γ θ) * δ (γ θ)‖ * (ρ * |φ|)
          ≤ C / ‖γ θ‖ * ‖δ (γ θ)‖ * (ρ * |φ|) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = C * |φ| * ‖δ (γ θ)‖ := by rw [hγn]; field_simp)
  have hMre : (μ (γ 1) - μ (γ 0)).re ≤ 5 * ρ := by
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun θ => μ (γ θ))
      (f' := fun θ => μ' (γ θ) * (γ θ * ((φ : ℂ) * Complex.I))) (C := 5 / 4 * (ρ * 4))
      (a := 0) (b := 1)
      (fun θ hθ => ((hμ (γ θ) (hγU θ hθ)).comp θ (hγd θ)).hasDerivWithinAt)
      (fun θ hθ => by
        rw [norm_mul (μ' (γ θ)), show ‖γ θ * ((φ : ℂ) * Complex.I)‖ = ρ * |φ| by
          rw [norm_mul, hγn, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]]
        have := hμ'n (γ θ) (hγU θ (Ico_subset_Icc_self hθ))
        have : ρ * |φ| ≤ ρ * 4 := mul_le_mul_of_nonneg_left hφ hρ0.le
        have h0 : 0 ≤ ρ * |φ| := by positivity
        nlinarith [norm_nonneg (μ' (γ θ))]) 1 ⟨zero_le_one, le_rfl⟩
    calc (μ (γ 1) - μ (γ 0)).re ≤ ‖μ (γ 1) - μ (γ 0)‖ := Complex.re_le_norm _
      _ ≤ 5 / 4 * (ρ * 4) * (1 - 0) := hseg
      _ = 5 * ρ := by ring
  have hb := hbase ρ (by linarith) hw₀R
  rw [← hγ0] at hb
  have h1 := hgron.1
  simp only [hγ1] at h1
  rw [hγ1] at hMre
  calc ‖δ w₀‖ ≤ ‖δ (γ 0)‖ * Real.exp ((μ w₀ - μ (γ 0)).re + C * |φ| * (1 - 0)) := h1
    _ ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) * Real.exp (5 * ρ + 4 * C) := by
        refine mul_le_mul hb (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hfac0
        have : C * |φ| ≤ 4 * C := by nlinarith
        linarith
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfac0
        have : 0 ≤ 6 * C / G.obstacle := by positivity
        linarith

/-- Outer moduli `R₁ ≤ R₂ ≤ 16 R₁` change the lateral graph by `e^{-c R₁}` with a fixed polynomial loss at every point of
the right half of the polygon of modulus at most `R₁` (no ratio condition on `‖w‖ / R₁`).
Proof sketch (as `neighbor_graph_complex`, NeighborComplex.lean, with another transport path). Base: at real points
`ρ ∈ [q₀, R₁]` the graphs differ by `≤ stateRadius/8 · neighborLoss R₁ · e^{-(21/4) R₁}` (`neighbor_fixed_inner`, NeighborCore.lean;
no upper bound on `R₂` is needed there). Transport the difference `δ(ζ) := graph_{R₁} - graph_{R₂}` (with `‖δ' - μ' δ‖ ≤ C/‖ζ‖ ‖δ‖`,
`μ` the polygon primitive of the diagonal coefficient, set up exactly as in `neighbor_graph_complex`) from the real point
`ρ := max q₀ (re w)` to `w` along the vertical segment `[ρ, ρ + i im w]` and, if `re w < q₀`, the horizontal segment
`[q₀ + i im w, w]` (`pathTransport_short` on each; both segments lie in the polygon: on `re ζ = ρ > 0` the vertical section is an
interval containing `0` and `im w`, and along the horizontal one the obstacle condition is weakest at `re w`, where it holds since `w`
is in the polygon). Costs: `Re (μ(w) - μ(ρ)) ≤ (q₀ - re w)^+ + O(‖δ‖ q₀)` (the diagonal coefficient is `sign (1 + O(1/4))`; vertical legs
change `Re μ` by `O(1/4 · length)`… use `‖μ' - sign‖ ≤ 1/4` and `|Re (sign · i t)| = 0` on vertical legs, i.e. the real part changes by at most
`(1/4) |im w|`), and the `C/‖ζ‖` term by `O(log (R₁/θ))`. Since `q₀ < R₁/4` and `|im w| ≤ R₁`: total exponent `≤ -(21/4) R₁ + R₁/4 + R₁/4`
`= -(19/4) R₁`, times polynomial factors. Then sum the two `R`'s as in `neighbor_graph_entry`. Source: `06-additive.tex:696–726`. -/
theorem lateral_graph_anchor_wide {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ Kn c P : ℝ, 0 < Kn ∧ 0 < c ∧ 0 < P ∧ ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ → R₂ ≤ 16 * R₁ →
      z ∈ L.geometry.innerRoom upper q₀ R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper →
      0 < w.re → ‖w‖ ≤ R₁ →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ →
        ‖L.graph upper q₀ R₁ (z, w, a) - L.graph upper q₀ R₂ (z, w, a)‖ ≤
          Kn * (1 + R₁) ^ P * Real.exp (-c * R₁) := by
  have hC0 : 0 ≤ neighborC S := neighborC_nonneg S
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  refine ⟨L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S)) *
      Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle),
    1 / 4, 2 * neighborC S + 1,
    mul_pos (mul_pos (div_pos hr0 (by norm_num)) (by positivity)) (Real.exp_pos _),
    by norm_num, by linarith, ?_⟩
  intro upper q₀ R₁ R₂ z w a hq hR hRR _hR₂ hz hw _hwre hwR ha
  have hq1 : 1 < q₀ := lt_trans L.geometry.threshold_large hq
  have hq0 : 0 < q₀ := by linarith
  have hR₁0 : 0 ≤ R₁ := by linarith
  have hΓ0 : 0 ≤ neighborLoss S R₁ := by
    unfold neighborLoss
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  have hΓr : 0 ≤ L.stateRadius / 8 * neighborLoss S R₁ :=
    mul_nonneg (div_nonneg hr0.le (by norm_num)) hΓ0
  have hkey : ∀ X : ℝ, X ≤ 5 * R₁ + (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) →
      Real.exp (-(21 / 4) * R₁) * Real.exp X ≤
        Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
          Real.exp (-(1 / 4) * R₁) := by
    intro X hX
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hgraph : ‖L.graph upper q₀ R₁ (z, w, a) - L.graph upper q₀ R₂ (z, w, a)‖ ≤
      L.stateRadius / 8 * neighborLoss S R₁ *
        (Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
          Real.exp (-(1 / 4) * R₁)) := by
    by_cases h2q : 2 * q₀ ≤ ‖w‖
    · refine (neighbor_graph_arc L hq hR hRR hz hw hwR h2q ha).trans ?_
      have hk := hkey (5 * ‖w‖ + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)
        (by linarith)
      calc _ = L.stateRadius / 8 * neighborLoss S R₁ * (Real.exp (-(21 / 4) * R₁) *
            Real.exp (5 * ‖w‖ + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)) := by
              ring
        _ ≤ L.stateRadius / 8 * neighborLoss S R₁ *
            (Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
              Real.exp (-(1 / 4) * R₁)) := mul_le_mul_of_nonneg_left hk hΓr
    · push_neg at h2q
      refine (neighbor_graph_complex L hq hR hRR hz hw hwR ha).trans ?_
      have hk := hkey (5 * ‖w‖ + 7 * q₀ + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)
        (by linarith)
      calc _ = L.stateRadius / 8 * neighborLoss S R₁ * (Real.exp (-(21 / 4) * R₁) *
            Real.exp (5 * ‖w‖ + 7 * q₀ + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)) := by
              ring
        _ ≤ L.stateRadius / 8 * neighborLoss S R₁ *
            (Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
              Real.exp (-(1 / 4) * R₁)) := mul_le_mul_of_nonneg_left hk hΓr
  refine hgraph.trans ?_
  rw [neighborLoss_eq S hR₁0]
  have hpow : R₁ ^ (2 * neighborC S) ≤ (1 + R₁) ^ (2 * neighborC S + 1) := by
    calc R₁ ^ (2 * neighborC S) ≤ (1 + R₁) ^ (2 * neighborC S) :=
          Real.rpow_le_rpow hR₁0 (by linarith) (by linarith)
      _ ≤ (1 + R₁) ^ (2 * neighborC S + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hM0 : 0 ≤ L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S)) *
      Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
      Real.exp (-(1 / 4) * R₁) := by
    have h8 : (0 : ℝ) ≤ 8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hr0.le (by norm_num)) h8)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  calc _ = (L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S)) *
          Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
          Real.exp (-(1 / 4) * R₁)) * R₁ ^ (2 * neighborC S) := by ring
    _ ≤ (L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S)) *
          Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
          Real.exp (-(1 / 4) * R₁)) * (1 + R₁) ^ (2 * neighborC S + 1) :=
          mul_le_mul_of_nonneg_left hpow hM0
    _ = L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S)) *
          Real.exp (4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) *
          (1 + R₁) ^ (2 * neighborC S + 1) * Real.exp (-(1 / 4) * R₁) := by ring

end Hilbert16.AdditiveA
