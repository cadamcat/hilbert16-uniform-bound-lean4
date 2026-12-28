import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CommonArgumentRoom
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ModelLinearReadings
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryAtomRooms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual call admission and analytic arguments on the common room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- On the common room a normalized large call is admitted throughout the
independent product domain, using its original ordinary ball and chamber.
Source: 10-terminal.tex:973–1029; 11-counting.tex:838–871. -/
theorem large_call_admitted_on_argument_room {d : ℕ} {input : ℕ → Space d}
    {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {P : PrimitiveCall d} (room : LargeTerminalCallRoom P input)
    (hargs : CallOrdinaryArguments D E C (.large room) C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount (.large room)),
      callChamberLower (.large room) i <
        callChamberLinear (.large room) i (retainedAffineMap D E C x)) :
    ∀ x ∈ C.domain, P.arguments (retainedAffineMap D E C x) ∈ P.primitive.kernel.domain := by
  obtain ⟨args, hidentity, hroom⟩ := hargs
  intro x hx
  apply room.admitted
  · have hinside := hroom (fun j => x (Fin.castAdd E.freeCount j)) hx.1
    rw [← hidentity x] at hinside
    simpa only [callOrdinaryLimit, callOrdinaryRadius, callOrdinaryLinear,
      ContinuousLinearMap.coe_comp, Function.comp_apply, primitiveArgumentLinear_apply,
      primitiveWithoutClocksLinear_apply, Metric.mem_ball, dist_eq_norm] using hinside
  · intro i
    simpa [callChamberLower, callChamberLinear, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply] using hchamber x hx i

/-- The retained linear ordinary atom factors give precisely the analytic
argument data read by the atomic frame chart. -/
theorem atomOrdinaryArguments_analytic {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    {input : ℕ → Space d} {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    (A : RawPacketCovers.TerminalAtom P) :
    AtomOrdinaryArguments D E C A C.ordinaryDomain →
    match A with
    | .ordinaryAnalytic arity op slot =>
        ∃ args : Space E.ordinaryCount → Space arity,
          AnalyticOnNhd ℝ args C.ordinaryDomain ∧
          (∀ x ∈ C.domain, args (fun j => x (Fin.castAdd E.freeCount j)) =
            fun j => retainedAffineMap D E C x (slot j)) ∧
          ∀ t ∈ C.ordinaryDomain, args t ∈ Metric.ball op.center op.radius
    | _ => True := by
  intro h
  cases A with
  | ordinaryAnalytic arity op slot =>
    obtain ⟨args, hidentity, hroom⟩ := h
    exact ⟨args, (fun t _ => args.analyticAt t), fun x _ => hidentity x, hroom⟩
  | _ => trivial

/-- Keep the original analytic extension of an ordinary normalized call.
Its independent arguments are the same ordinary factor on the common room.
Source: 10-terminal.tex:846–858; 11-counting.tex:855–862. -/
def ordinaryNormalizedCallInput {d : ℕ} {input : ℕ → Space d}
    {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {P : PrimitiveCall d} (limit : Space P.argumentCount) (radius : ℝ)
    (hpositive : 0 < radius)
    (hconverges : Tendsto (fun q => P.arguments (input q)) atTop (𝓝 limit))
    (extension : Space P.argumentCount → ℝ)
    (hanalytic : AnalyticOnNhd ℝ extension (Metric.ball limit radius))
    (hidentity : EqOn extension P.primitive.kernel.transfer
      (Metric.ball limit radius ∩ P.primitive.kernel.domain))
    (hargs : CallOrdinaryArguments D E C
      (.ordinary limit radius hpositive hconverges extension hanalytic hidentity) C.ordinaryDomain) :
    TerminalCallFlagInput P C (retainedAffineMap D E C) := by
  classical
  let args := Classical.choose hargs
  have hfactor := (Classical.choose_spec hargs).1
  have hroom := (Classical.choose_spec hargs).2
  exact .ordinary args (fun t _ => args.analyticAt t) (fun x _ => hfactor x)
    (Metric.ball limit radius) Metric.isOpen_ball hroom extension hanalytic hidentity

end Hilbert16.RawPackets
