import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ExponentialProfileWindow
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeGeometrySpec
/-! # Scalar value-offset profiles and fixed windows of exponential probes -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private tests_valueOffsetProfile_of_probe probeMemberRate_pos probeMemberRate_le_tau
  probeMemberRate_half_bound probeRate probeRate_compact
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}
  {R : PacketRequest m n k b}
  {T : PacketTargets (initialChartCore C hm E V hV hVsub) R}

/-- The same exponential returns have full scalar Taylor, real-jet and
initial-room controls on their original forward domains. -/
theorem probeFamily_valueProfile (D : ProbeFamilyData R T) (t : Space n)
    (hT : ∀ q j, T.point q (Fin.castAdd k j) = t j) :
    Hilbert16.PacketCalculus.TestsValueOffsetProfile D.profileFamily (fun _ => t)
      (fun q => (D.family.test q).workingAnchor + D.lead q) := by
  refine tests_valueOffsetProfile_of_probe D.profileFamily t D.delta D.lead (probeRate R)
    (probeRate_compact R).1 (probeRate_compact R).2.1
    (fun q => probeMemberRate_pos R D.paths (q + D.indexStart)) ?_ ?_ ?_
    D.path_anchor (fun q => (D.geometry q).ord_halfWidth) ?_ (D.value_formula t hT)
  · intro q
    change D.delta q ≤ probeRate R / (1 + |(D.family.test q).workingAnchor + D.lead q|)
    rw [D.center]
    exact probeMemberRate_le_tau R D.paths (q + D.indexStart)
  · intro q
    exact probeMemberRate_half_bound R D.paths (q + D.indexStart)
  · change R.backstep ≤ seedBackstep R / 2 + 1
    unfold seedBackstep
    linarith
  · intro q sign j z hz
    change (D.family.test q).path.anchor - seedBackstep R / 2 < z.re
    rw [(D.geometry q).path_anchor]
    have h := hz.1
    change ((D.family.test q).geometry.room sign j).start < z.re at h
    rw [(D.family.test q).geometry.common_start, (D.geometry q).geom_commonStart] at h
    unfold seedBackstep
    linarith

/-- The ordinary tests approach the fixed target on every fixed complex
window centred at its exact future hit time. -/
theorem probeFamily_windows (D : ProbeFamilyData R T) (t : Space n)
    (hT : ∀ q j, T.point q (Fin.castAdd k j) = t j) :
    ∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
      |z.re - ((D.family.test q).workingAnchor + D.lead q)| ≤ r → |z.im| ≤ r →
      ‖(D.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε :=
  exponentialProfile_window b t _ D.delta _ D.delta_tendsto_zero (D.value_formula t hT)

end Hilbert16.TerminalAtlas.InitialChartData
