import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLiftFrame
import Hilbert16.FramePolynomial.CutoffCore
/-! # Complex samples on the returned polynomial tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {X : PacketTuple C s} {p : PacketPolynomial s}
  {Ctx : PacketData C} {Out : PacketData (framePolyCore X p)}
  {Q Q₀ : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (Out.plan Q).working ι}
  {A₀ : ControlledPacketTests F b (Ctx.plan Q₀).working ι}
  {E : ∀ i, PacketEvaluation (framePolyCore X p) (A.test i)}
  {E₀ : ∀ i, PacketEvaluation C (A₀.test i)}
  {atoms₀ : List (PacketAtom C)} {atoms : List (PacketAtom (framePolyCore X p))}
  {points : ι → ℂ} {K : ComplexPathLiftControl}

/-- The polynomial reply uses the same interpolated input at each sample.
Its anchor may move up to the sample, and its own comparison threshold
is ready there. Its bounds use the common controls chosen for the lift.
Source: 03-separation.tex:91–112,1211–1218; 04-calculus.tex:34–77,223–241,695–713,751–817. -/
structure PolynomialSampleReplyFrame (L : ComplexPacketLiftFamily A₀ E₀ atoms₀ points K)
    (R : PacketRequest m n k b) (control : ComplexPathLiftControl := K) where
  family : ControlledPacketTests F b (Out.plan R).working ι
  evaluation : ∀ i, PacketEvaluation (framePolyCore X p) (family.test i)
  covers : family.Covers (Out.plan R).comparisons
  order : Out.coherenceOrder ≤ (Out.plan R).working.jetOrder
  supply : PacketPathSupply (framePolyCore X p) Out := Out.availability
  history : ι → supply.History
  history_request : ∀ i, (supply.state (history i)).request = (Out.plan R).working
  history_test : ∀ i, HEq ((supply.state (history i)).family.test ()) (family.test i)
  history_lifts : ∀ i, ((supply.state (history i)).evaluation ()).lift = (evaluation i).lift
  sameInputs : ∀ i, (L.family.test i).SameInputs (family.test i)
  anchor : ∀ i, (family.test i).workingAnchor ≤ (points i).re
  ready : ∀ i, family.threshold.Ready (family.test i).path (points i).re
  common_bound : family.commonBound ≤ control.constant
  small_jets : ∀ δ u, (family.smallJets δ).value u ≤ (control.smallJets δ).value u
  geometry_error : ∀ u, family.geometry_error.value u ≤ control.geometryError.value u
  polylog_bound : ∀ i, (family.test i).geometry.polylogPower ≤ control.polylogPower
  buffer_bound : ∀ i, (family.test i).geometry.bufferPower ≤ control.bufferPower

end Hilbert16.CleanRoom.JointGrowth
