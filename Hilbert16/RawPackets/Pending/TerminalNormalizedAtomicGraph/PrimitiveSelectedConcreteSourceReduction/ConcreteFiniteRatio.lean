import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
/-! # Finite-ratio additive reduction with concrete plan sources

The fixed finite subdivision is chosen after the limiting ratio. Each
internal call keeps the concrete plan of the normalized one-rate library
and its own large chamber. Source: 10-terminal.tex:517–555,890–945,973–1029;
11-counting.tex:724–778; 04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem additiveB_finite_ratio_forwardPlan_source_reduction
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (inner_large : Tendsto (fun q => (C.layout (sequence q)).1) atTop atTop)
    (ratio : ℝ)
    (ratio_converges : Tendsto (fun q =>
      ((C.layout (sequence q)).2.1 - (C.layout (sequence q)).1) /
        (C.layout (sequence q)).1) atTop (𝓝 ratio)) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, reference, χ, η, δ₀, R, Q, T, hσ, hQ, hT, δ, hδ, hM, leftOp, rightOp,
      hbase, hregime, hcontrols, hleft, hright, hendpoint, hmiddle⟩ :=
    AdditiveBActionNormalization.original_middle_forward_expression_graph C workingRoom sequence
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
  have hroom : LargeTerminalCallRoom (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q) z :=
    newRoom
  have hclock : Tendsto (fun n =>
      (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q).arguments (z n)
      (0 : Fin (AdditiveBActionNormalization.segmentCount S))) atTop atTop := hroom.regime
  let k : Fin (a + W.extra) :=
    (0 : Fin (AdditiveBActionNormalization.segmentCount S)).natAdd a
  have hcoord (n : ℕ) : z n k =
      (AdditiveBActionNormalization.embeddedSegmentCall (a := a) Q).arguments (z n)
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
    exact hQ
  · intro j
    exact ⟨.large hroom⟩

end Hilbert16.RawPackets
