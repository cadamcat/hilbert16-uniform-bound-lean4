import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.RawPackets.Pending.CommonChartExtension
/-! # A common chart inside fixed complex rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/- Proof sketch. Apply flagChartExtension_inside_finite to get a common
extension and its closed real ball in U. The finite intersection of the
given complex rooms is open and contains complexify b. Choose a positive
complex ball in it. Restrict the same extension's domain to this
intersection and reduce its radius to the minimum of the old radius and
the ball radius. Its backgrounds remain the same total functions;
analyticity restricts. Complexification is an isometry for the sup norm,
so ball_domain holds. Inside and the real closed-ball inclusion compose
with their original conclusions. No coefficient-index uniformity is used.
Source: 02-flags.tex:25–49; 04-calculus.tex:141–158;
11-counting.tex:838–871. Constants: only this finite intersection. -/
/-- After fixing finitely many original extensions and fixed complex
neighbourhoods, select one common extension inside all of them while
preserving its closed real ball in the prescribed ordinary room. -/
theorem flagChartExtension_inside_finite_complex
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {ι : Type} [Finite ι] [Nonempty ι]
    (E₀ : ι → FlagChartExtension C) (O : ι → Set (ComplexSpace n))
    (hO : ∀ i, IsOpen (O i)) (hbO : ∀ i, complexify b ∈ O i)
    {U : Set (Space n)} (hU : IsOpen U) (hb : b ∈ U) :
    ∃ E : FlagChartExtension C, (∀ i, E.Inside (E₀ i)) ∧
      Metric.closedBall b E.radius ⊆ U ∧ ∀ i, E.domain ⊆ O i := by
  obtain ⟨E₁, hE₁, hU₁⟩ := flagChartExtension_inside_finite E₀ hU hb
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_iInter_of_finite hO) (complexify b) (mem_iInter.2 hbO)
  refine ⟨E₁.restrict ε hε, fun i => ?_,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hU₁,
    fun i z hz => mem_iInter.1 (hball hz.2) i⟩
  obtain ⟨hr, hdom, hbg⟩ := hE₁ i
  exact ⟨(min_le_left _ _).trans hr, inter_subset_left.trans hdom,
    fun w hw => hbg w hw.1⟩

end Hilbert16.RawPackets
