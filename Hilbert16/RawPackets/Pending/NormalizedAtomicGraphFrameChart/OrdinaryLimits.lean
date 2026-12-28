import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ModelLinearReadings
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual finite argument limits on retained ordinary coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The ordinary factor takes the chart point to the original finite limit.
Both limits are taken on the same retained reference sequence.
Source: 02-flags.tex:109–118; 11-counting.tex:838–862. -/
theorem retainedAffineMap_ordinary_arguments_limit {d u : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      input (D.subsequence (E.subsequence q)))
    (L : Space d →L[ℝ] Space u) (v : Space u)
    (hlimit : Tendsto (fun q => L (input q)) atTop (𝓝 v)) :
    ∃ ordinary : Space E.ordinaryCount →L[ℝ] Space u,
      (∀ x, L (retainedAffineMap D E C x) =
        ordinary (fun j => x (Fin.castAdd E.freeCount j))) ∧
      ordinary E.flag.ordinaryLimit = v := by
  obtain ⟨ordinary, hordinary⟩ := retainedAffineMap_ordinary_arguments D E C L v hlimit
  refine ⟨ordinary, hordinary, ?_⟩
  have hactual : Tendsto
      (fun q => ordinary (fun j => C.reference q (Fin.castAdd E.freeCount j))) atTop (𝓝 v) := by
    have heq : (fun q => ordinary (fun j => C.reference q (Fin.castAdd E.freeCount j))) =
        fun q => L (input (D.subsequence (E.subsequence q))) := by
      funext q
      rw [← hhit q, hordinary]
    rw [heq]
    exact hlimit.comp (D.strictMono.comp E.strictMono).tendsto_atTop
  exact tendsto_nhds_unique ((ordinary.continuous.tendsto _).comp C.ordinary_limit) hactual

/-- The finite argument reading retained by the actual call alternative. -/
def callOrdinaryLinear {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : Space d →L[ℝ] Space P.argumentCount :=
  match R with
  | .ordinary .. => primitiveArgumentLinear P
  | .large _ => (primitiveWithoutClocksLinear P.primitive.model).comp (primitiveArgumentLinear P)

def callOrdinaryLimit {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : Space P.argumentCount :=
  match R with
  | .ordinary limit .. => limit
  | .large room => room.ordinaryLimit

def callOrdinaryRadius {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : ℝ :=
  match R with
  | .ordinary _ radius .. => radius
  | .large room => room.radius

theorem callOrdinaryRadius_positive {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) : 0 < callOrdinaryRadius R := by
  cases R with
  | ordinary _ _ h => exact h
  | large room => exact room.radius_positive

theorem callOrdinaryLinear_converges {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) :
    Tendsto (fun q => callOrdinaryLinear R (z q)) atTop (𝓝 (callOrdinaryLimit R)) := by
  cases R with
  | ordinary _ _ _ h => exact h
  | large room => exact room.ordinary_converges

/-- Exact ordinary call factors with room in the original normalized ball.
The identity is on independent inputs, before graph ties are imposed. -/
def CallOrdinaryArguments {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    {P : PrimitiveCall d} (R : TerminalCallSequenceRegime P input)
    (O : Set (Space E.ordinaryCount)) : Prop :=
  ∃ ordinary : Space E.ordinaryCount →L[ℝ] Space P.argumentCount,
    (∀ x, callOrdinaryLinear R (retainedAffineMap D E C x) =
      ordinary (fun j => x (Fin.castAdd E.freeCount j))) ∧
    ∀ t ∈ O, ordinary t ∈ Metric.ball (callOrdinaryLimit R) (callOrdinaryRadius R)

/-- Every normalized call supplies a strict open ordinary room at the same
chart point, for its actual finite arguments.
Source: 11-counting.tex:838–862. -/
theorem call_ordinary_arguments_room {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      input (D.subsequence (E.subsequence q)))
    {P : PrimitiveCall d} (R : TerminalCallSequenceRegime P input) :
    ∃ O : Set (Space E.ordinaryCount), IsOpen O ∧ E.flag.ordinaryLimit ∈ O ∧
      CallOrdinaryArguments D E C R O := by
  obtain ⟨ordinary, hidentity, hpoint⟩ := retainedAffineMap_ordinary_arguments_limit
    D E C hhit (callOrdinaryLinear R) (callOrdinaryLimit R) (callOrdinaryLinear_converges R)
  refine ⟨ordinary ⁻¹' Metric.ball (callOrdinaryLimit R) (callOrdinaryRadius R),
    Metric.isOpen_ball.preimage ordinary.continuous, ?_, ordinary, hidentity, fun _ ht => ht⟩
  change ordinary E.flag.ordinaryLimit ∈ Metric.ball (callOrdinaryLimit R) (callOrdinaryRadius R)
  rw [hpoint]
  exact Metric.mem_ball_self (callOrdinaryRadius_positive R)

end Hilbert16.RawPackets
