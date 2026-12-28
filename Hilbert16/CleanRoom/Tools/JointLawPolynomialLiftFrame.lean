import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.CutoffCore
/-! # The polynomial frame of a continued complex sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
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

/-- The selected polynomial tests on the context's interpolated paths.
The output has its own finite plan, evaluations and histories. The
common bounds are read from the context family chosen at the samples.
Source: 03-separation.tex:91–112,1211–1218; 04-calculus.tex:223–241,288–310,695–713,751–817. -/
structure PolynomialComplexSampleFrame (L : ComplexPacketLiftFamily A₀ E₀ atoms₀ points K)
    (R : PacketRequest m n k b) where
  family : ControlledPacketTests F b (Out.plan R).working ι
  evaluation : ∀ i, PacketEvaluation (framePolyCore X p) (family.test i)
  covers : family.Covers (Out.plan R).comparisons
  order : Out.coherenceOrder ≤ (Out.plan R).working.jetOrder
  history : ι → Out.availability.History
  history_request : ∀ i, (Out.availability.state (history i)).request = (Out.plan R).working
  history_test : ∀ i, HEq ((Out.availability.state (history i)).family.test ()) (family.test i)
  history_lifts : ∀ i, ((Out.availability.state (history i)).evaluation ()).lift = (evaluation i).lift
  path : ∀ i, (family.test i).path = (L.family.test i).path
  ordinary_value : ∀ i, (family.test i).ordinary.value = (L.family.test i).ordinary.value
  real_reference : ∀ i, (family.test i).ordinary.real_reference = (L.family.test i).ordinary.real_reference
  anchor : ∀ i, (family.test i).workingAnchor = (L.family.test i).workingAnchor
  threshold : family.threshold = L.family.threshold
  common_bound : family.commonBound ≤ L.family.commonBound
  small_jets : ∀ δ u, (family.smallJets δ).value u ≤ (L.family.smallJets δ).value u
  geometry_error : ∀ u, family.geometry_error.value u ≤ L.family.geometry_error.value u
  polylog_bound : ∀ i, (family.test i).geometry.polylogPower ≤ (L.family.test i).geometry.polylogPower
  buffer_bound : ∀ i, (family.test i).geometry.bufferPower ≤ (L.family.test i).geometry.bufferPower

end Hilbert16.CleanRoom.JointGrowth
