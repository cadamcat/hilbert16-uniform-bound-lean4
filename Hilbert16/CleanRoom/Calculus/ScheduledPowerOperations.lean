import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticNative
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseWindows
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeChart
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRecut
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.LocalElimination.TestLaws
/-! # Finite operations on the same list at smaller powers

The old list and its real product are independent of the side power.
Evaluate an analytic operation with a strict margin to the original
chart. Its cleanup uses the original positive operands. The working
chart supplies the common native datum at the smaller power.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,191–241,245–432,494–537,623–694,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.SourcedAtPowers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.FramePolynomial Hilbert16.IndependentDerivatives Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {order : ℕ}
  {U : Set (Space n)} {X : Set (Space k)}

theorem recut (h : SourcedAtPowers V order Y)
    (context : Inside C U X) (inside : ∀ e, Inside (Y e).core U X) (nonempty : X.Nonempty)
    (regime : PacketRegimeWitness (Hilbert16.CleanRoom.recut C U X context))
    (close : UsesPaidContinuations (Hilbert16.CleanRoom.recut C U X context))
    (operands : DerivativeRule.PreparedOperands (Hilbert16.CleanRoom.recut C U X context)) :
    SourcedAtPowers (V.recut context) order (fun e => recutAtom (Y e) context (inside e)) := by
  refine ⟨h.common, ?_⟩
  intro p low high
  obtain ⟨area, ⟨chart⟩⟩ := h.charts p low high
  exact ⟨area, chart.recut context inside nonempty regime close operands⟩

theorem coordinate (field : RealPacketField Tag F n b) {V : ServedChart field.core}
    {Y : Fin v → FrameAtom field.core} (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations field.core) (operands : DerivativeRule.PreparedOperands field.core)
    (j : Fin n) (paid : (coordinateOperandMap field j).HeldInputs) :
    SourcedAtPowers V order (Fin.snoc Y (coordinateAtom field j)) := by
  refine ⟨h.common, ?_⟩
  intro p low high
  obtain ⟨area, ⟨chart⟩⟩ := h.charts p low high
  exact ⟨area, chart.coordinate field close operands j paid⟩

theorem monomial (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (x : Fin v) (γ : Space m) (paid : (monomialOperandMap (Y x) γ).HeldInputs) :
    SourcedAtPowers V order (Fin.snoc Y (monomialAtom (Y x) γ)) := by
  refine ⟨h.common, ?_⟩
  intro p low high
  obtain ⟨area, ⟨chart⟩⟩ := h.charts p low high
  exact ⟨area, chart.monomial close operands x γ paid⟩

theorem polynomial (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (T : PacketTuple C s) (f : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
    (pick : Fin s → Fin v) (selected : ∀ i, (Y (pick i)).core = T.core i)
    (paid : ∀ (W : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ),
      (polynomialRule (V := W) T f c context pick selected G).KeepsHeld) :
    SourcedAtPowers V order (Fin.snoc Y (framePolyAtom T f)) := by
  refine ⟨h.common, ?_⟩
  intro p low high
  obtain ⟨area, ⟨chart⟩⟩ := h.charts p low high
  exact ⟨area, chart.polynomial close operands T f c context pick selected (paid _ _)⟩

theorem derivative (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (x : Fin v) (datum : ComplexDatumLaw (Y x).core) (slot : ComplexDerivativeSlot (n + k)) :
    SourcedAtPowers V order (Fin.snoc Y (derivativeAtom (Y x) datum slot)) := by
  refine ⟨h.common, ?_⟩
  intro p low high
  obtain ⟨area, ⟨chart⟩⟩ := h.charts p low high
  exact ⟨area, chart.derivative close operands x datum slot⟩

set_option maxHeartbeats 3200000 in
theorem analyticInventory (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (preserves : SourcePlanPreserves (core H rm))
    (p : ℝ) (low : 2 < p) (high : p ≤ V.atFloor.power) :
    ∃ (g : Fin v → PacketRequest m n k b → ℝ)
      (windows : ∀ N, BandwiseFit c input H rm (V.atFloor.atPower p low high) g N) (inside : _),
      NativeInventory (V.atFloor.atPower p low high) order
        (Fin.snoc Y (analyticAtom H rm free)) inside (BandwiseFit.UniformGeometry windows) := by
  obtain ⟨_, ⟨wide⟩⟩ := h.full
  have gap := high.trans_lt V.floorPower_lt
  obtain ⟨_, ⟨old⟩⟩ := h.charts p low gap.le
  have fits (N : ℕ) : Nonempty (BandwiseFit c input H rm (V.atPower p low gap.le) old.growth N) :=
    BandwiseWindows.fitted c input H rm (wide.bandwise close operands input isInput positive H low gap N)
  let windows := fun N => Classical.choice (fits N)
  exact ⟨old.growth, windows, _, old.analyticInventory c input H rm free ordinary isContext isInput positive windows preserves⟩

#print axioms recut
#print axioms coordinate
#print axioms monomial
#print axioms polynomial
#print axioms derivative
#print axioms analyticInventory

end Hilbert16.CleanRoom.Route.SourcedAtPowers
