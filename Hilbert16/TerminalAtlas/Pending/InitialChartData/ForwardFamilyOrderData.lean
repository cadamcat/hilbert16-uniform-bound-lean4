import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
/-! # Localized ordinary controls for common chart starts -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Actual controls at one order, with individual starts for a finite prefix
and common controls on the remaining tail. -/
structure ForwardFamilyOrderData (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (t : ℕ → PacketTest F n b R) (N J : ℕ) (width : ℝ) where
  first : ℕ
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  anchorFloor : ℝ
  anchor_floor : ∀ i, anchorFloor ≤ (t i).workingAnchor
  path_start : ∀ i, (t i).path.start ≤ (t i).workingAnchor
  constant : ℝ
  constant_positive : 0 < constant
  power : ℕ
  error : VanishingModulus
  exceptional : ℕ → VanishingModulus
  jetModulus : VanishingModulus
  derivativeBound : ℝ
  derivativeBound_nonnegative : 0 ≤ derivativeBound
  context : ∀ i, ChartPathContext E (t i).path (t i).ordinary.value
  determination : ∀ i sign j, (t i).geometry.determination sign j =
    chartDetermination E (t i).path (t i).ordinary.value
      (context i).region (context i).region_open (context i).analytic
  individual : ∀ i, ∃ S, (t i).workingAnchor ≤ S ∧ Nonempty
    (PathEstimates (t i).path (fun _ _ => chartDetermination E (t i).path
      (t i).ordinary.value (context i).region (context i).region_open (context i).analytic)
      N width S)
  uniform : ∀ i, first ≤ i → ∃ H : PathEstimates (t i).path
    (fun _ _ => chartDetermination E (t i).path (t i).ordinary.value
      (context i).region (context i).region_open (context i).analytic)
    N width ((t i).workingAnchor - backstep),
    H.constant ≤ constant ∧ H.polylogPower ≤ power ∧
    (∀ u, H.error.value u ≤ error.value u) ∧
    ∀ p u, (H.exceptional_error p).value u ≤ (exceptional p).value u
  individualBackground : ∀ i, ∃ S, (t i).workingAnchor ≤ S ∧ ∀ j l : Fin m,
    ∃ c : ControlledBackground J, angularRange (t i).path j width S ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background ((t i).ordinary.value z) l)
        (angularRange (t i).path j width S) ∧
      ∀ u, c.reference u = ((t i).path.referenceBackground u l : ℂ)
  uniformBackground : ∀ i, first ≤ i → ∀ j l : Fin m,
    ∃ c : ControlledBackground J,
      angularRange (t i).path j width ((t i).workingAnchor - backstep) ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background ((t i).ordinary.value z) l)
        (angularRange (t i).path j width ((t i).workingAnchor - backstep)) ∧
      (∀ u, c.reference u = ((t i).path.referenceBackground u l : ℂ)) ∧ c.constant ≤ constant
  ordinary_forward : ∀ i z, (t i).workingAnchor ≤ z.re → |z.im| < 1 →
    z ∈ (t i).ordinary.domain
  region_strip : ∀ i, {z : ℂ | |z.im| < 1} ⊆ (context i).region
  ordinary_jets : ∀ i j r, 0 < r → r ≤ N → ∀ u : ℝ,
    (u : ℂ) ∈ (t i).ordinary.domain → ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤ jetModulus.value u
  derivative : ∀ i z, (t i).workingAnchor ≤ z.re → |z.im| < 1 → ‖deriv (t i).ordinary.value z‖ ≤ derivativeBound

end Hilbert16.TerminalAtlas.InitialChartData
