import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.DispersalPieces
import Hilbert16.AdditiveA.Pending.PrefixPlanFits
import Hilbert16.AdditiveA.Pending.PrefixPlanItems
import Hilbert16.AdditiveA.Pending.PrefixPlanKeeps
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
/-!
# Chart dispersals of additive charge data

Along an admitted flag substitution write the outer clock as `Q = Q₀ (1 + Θ_Q)`
with `Q₀ = A₀ Z_i` for its leading node `i`, and a large inner clock as
`q = q₀ (1 + Θ_q)` with `q₀ = A₁ Z_l`; let `s = σ(i)` be the first index of
`h_Q = Q₀⁻¹` and `r ≥ s` that of `log (Q₀ / q₀)` (`r = s` for a bounded inner
clock), and `p₀ = min (l, r) ≤ s`. Up to band `i` the raw functions are the
holomorphic word jets; at the `i` fringe the finite charge expansion is taken to a
large fixed charge with the charge factor kept as its exact affine shift, the
optimal order in `Q⁻¹` and the outer anchor frozen on fixed-factor bins of
`|Q₀|`; later bands Taylor-extract the small arguments whose first index is
current. The anchor retires at `p₀` (optimal `q⁻¹` series of the inner kernels
when `l ≤ r`; positive-profile Taylor expansion and infinite-anchor jets at
`r = s` otherwise), the optimal `Q⁻¹` variable at `s`, the optimal `q⁻¹`
variable at `σ(l)`. Every transition pays its exponential budget on its owning
fringe, the support is iterated left-finite and the leaves are the canonical
terminal coefficients.

Source: `06-additive.tex:1209–1434` (dispersal and retirement), `:1436–1587`
(source precision and independent derivatives), `:1588–1748` (uniformity and
canonical terminal germs); `07-regular.tex:433–641` (the one-clock pattern).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Assemble a `ChartDispersal` of an additive flag map from its raw jet, request
plan, coherence, and the controlled-family dispersal estimates. -/
def additiveChartDispersal (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ChartDispersal G word (additiveATerminalArray X.terminal G word) (additiveChartExtension G) :=
  let pieces := exists_additiveDispersalPieces hmodel X G word
  let pd := pieces.choose
  let growthBound := pieces.choose_spec.choose
  let hpieces := pieces.choose_spec.choose_spec
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let plan := additivePrefixPlan hmodel X G word pd
  { toFlagRawJet := J
    nodes_pos := hm
    cutoff_values := hpieces.2.2.2.2.1.cutoff_value
    cutoff_tags := by
      intro c t
      obtain ⟨r, hr⟩ := hpieces.2.2.2.2.1.cutoff_tag c t
      refine ⟨r, hr, ?_⟩
      intro s x hx
      change x ∈ (pd.cutoff c).domain r
      rw [hpieces.2.2.2.2.1.cutoff_domain c r]
      change x ∈ (pd.cutoff c).domain s at hx
      rwa [hpieces.2.2.2.2.1.cutoff_domain c s] at hx
    coverageBox := (additiveChartExtension G).domain
    coverageBox_open := (additiveChartExtension G).domain_open
    coverageBox_germ := (additiveChartExtension G).ball_domain b
      (Metric.mem_ball_self (additiveChartExtension G).radius_positive)
    plan := plan
    plan_joins := fun _ => rfl
    ordinary_room := additiveRequestPlan_ordinary_room hmodel X G word (additiveChartData G) pd
    ordinary_chart := additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd
    ordinary_chart_closure := additiveRequestPlan_closure hmodel X G word (additiveChartData G) pd
      hpieces.2.2.2.2.1.room_closure
    plan_coverageBox := additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd
    coherenceOrder := 0
    coherence := packetCoherence_of_injective_lift_local (J.toCore hm) (fun _ _ h => h) plan
    plan_comparisons := fun _ => rfl
    plan_later := fun _ _ h => additiveRequestPlan_later hmodel X G word (additiveChartData G) pd h
    plan_keeps := additivePrefixPlan_keeps hmodel X G word pd hpieces.2.2.2.2.1
    plan_fits := additivePrefixPlan_fits hmodel X G word pd
    plan_items := additivePrefixPlan_items hmodel X G word pd
    plan_held := additiveRequestPlan_held hmodel X G word (additiveChartData G) pd
    growthBound := growthBound
    growthBound_sameShape := hpieces.2.2.2.2.2
    planned := hpieces.1
    chart_bounds := hpieces.2.1
    columnStructure := additivePrefix_chartColumnStructure hmodel X G word pd hpieces.2.2.2.2.1
    growth := Hilbert16.OneRateLayers.FamilyLabelGrowth.growthFrom hpieces.2.2.1 0
    family_coverage := by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := hpieces.2.2.2.1 R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩
    coverage := by
      intro R M p epsilon
      obtain ⟨H, hH, hcov⟩ := hpieces.2.2.2.1 R M p epsilon
      refine ⟨H, hH, ?_⟩
      intro T hc hrooms
      rcases hc with ⟨_hbox, _hbackground, _him, _hjet, _hder, _hvert, _hfree,
        hM, hbuf, hpoly, herr, _href, _hord⟩
      exact hcov T.errorFromStart hrooms hM hbuf hpoly (T.errorFromStart_error_le _ herr)
    coverage_chart := hpieces.2.2.2.2.1.coverage_chart }

/-- Charge data of an additive kernel give, on every admitted flag substitution and
for every ambient derivative word, a chart dispersal of the actual derivative jet
whose array is the canonical terminal array of the data.
Source: `06-additive.tex:1209–1748`. -/
theorem exists_additiveChargeDispersal {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∃ E : FlagChartExtension D,
      Nonempty (ChartDispersal G word (additiveATerminalArray X.terminal G word) E) :=
  ⟨additiveChartExtension G, ⟨additiveChartDispersal hmodel X G word⟩⟩

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additiveChartDispersal
