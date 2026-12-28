import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedTransferRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointPair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionBase
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalMiddleGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Exact residual additive normalization on a finite-ratio corner -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A finite-ratio residual additive corner admits a fixed finite rewriting
of its old independent jets. The internal states are states of the original
flow and both signed profile powers are retained. Every resulting call has
an actual normalized regime and its canonical library retains its concrete
chart sources. The finite word set and limiting ratio precede the finite
subdivision; neither the graph nor its size varies with sequence index.
Source: 10-terminal.tex:517–555,890–945,973–1029;
11-counting.tex:724–778. -/
def AdditiveBFiniteRatioSourceReductionStatement : Prop :=
  ∀ {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (inner_large : Tendsto (fun q => (C.layout (sequence q)).1) atTop atTop)
    (ratio : ℝ)
    (ratio_converges : Tendsto (fun q =>
      ((C.layout (sequence q)).2.1 - (C.layout (sequence q)).1) /
        (C.layout (sequence q)).1) atTop (𝓝 ratio)),
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (fun q => Fin.append (sequence (R.subsequence q))
          (R.rewriting.graph.branch (sequence (R.subsequence q)))))

/- Construct fixed fractions using additiveB_fixed_fractions after bounding
the convergent ratio. Factor the full signed profiles at the exact internal
endpoints and retain the old flow states. Construct the independent normalized
kernels on spare rooms, choose their canonical libraries with sources, then
form the triangular internal-state and finite differentiated graph ties.
Do not restrict independent tests by those graph ties. -/
/-- Exact independent finite-ratio normalization with the actual source
libraries retained. Source: 10-terminal.tex:517–555,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveB_finite_ratio_source_reduction :
    AdditiveBFiniteRatioSourceReductionStatement := by
  intro a K S C stateRoom workingRoom words sequence admitted inner_large ratio ratio_converges
  obtain ⟨σ, reference, χ, η, δ₀, R, Q, T, hσ, hT, δ, hδ, hM, leftOp, rightOp,
      hbase, hregime, hcontrols, hleft, hright, hendpoint, hmiddle⟩ :=
    AdditiveBActionNormalization.original_middle_expression_graph C workingRoom sequence
      admitted inner_large ratio ratio_converges
  have hleftId := hendpoint leftOp (by simp)
  have hrightId := hendpoint rightOp (by simp)
  let W := AdditiveBActionNormalization.composedKernelRewriting C δ ratio hδ hM T reference
    leftOp rightOp Q words workingRoom hT.le hleftId hrightId
  have htail := AdditiveBActionNormalization.composedTransfer_regular_eventually C δ ratio hδ hM
    T reference leftOp rightOp Q workingRoom hT.le hleftId (fun n => sequence (σ n))
    hbase hcontrols hright
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let τ := fun n : ℕ => n + N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right hij N
  let β := fun n => σ (τ n)
  have hβ : StrictMono β := hσ.comp hτ
  have hb (n : ℕ) : sequence (β n) ∈ W.graph.base := hN (n + N) (by omega)
  let z : ℕ → Space (a + W.extra) := fun n =>
    Fin.append (sequence (β n)) (W.graph.branch (sequence (β n)))
  obtain ⟨room⟩ := hregime
  let newRoom := AdditiveBActionNormalization.embeddedSegmentRoom_restrict
    (M := ratio) (reference := reference) (Q := Q) room τ hτ
  have hroom : LargeTerminalCallRoom (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q) z := newRoom
  have hclock : Tendsto (fun n => (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q).arguments (z n)
      (0 : Fin (AdditiveBActionNormalization.segmentCount S))) atTop atTop := hroom.regime
  let k : Fin (a + W.extra) :=
    (0 : Fin (AdditiveBActionNormalization.segmentCount S)).natAdd a
  have hcoord (n : ℕ) : z n k = (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q).arguments (z n)
      (0 : Fin (AdditiveBActionNormalization.segmentCount S)) := rfl
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let reduction : KernelBoundaryReduction K words sequence := {
    subsequence := β
    strictMono := hβ
    rewriting := W
    admissible := hb
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  refine ⟨reduction, ?_, ?_⟩
  · intro j
    exact Q.primitive_sources
  · intro j
    exact ⟨.large hroom⟩

end Hilbert16.RawPackets
