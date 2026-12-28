import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ActualGraphAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentGraphValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CopiedSourceRooms
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogTail
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FullJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.GraphLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBCenterSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBEndpointRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBTwoCalls
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Concrete plans on the finite-inner additive reduction

The center kernel and the right kernel keep their concrete plans. The
two-call rewriting reads those plans, and the reduction returns them on
every call.
Source: 10-terminal.tex:517–533,890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.Graphs
open AdditiveBActionNormalization Hilbert16.TerminalRecords
open scoped Topology

/-- An infinite-ratio residual additive passage with a finite inner clock
has a finite old-jet rewriting whose calls keep concrete plan sources.
Source: 10-terminal.tex:517–533,890–945,973–1029; 11-counting.tex:724–778. -/
theorem additiveB_infinite_ratio_finite_inner_forwardPlan_source_reduction
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (innerLimit : ℝ) (inner_gt_one : 1 < innerLimit)
    (inner_converges : Tendsto (fun q => (C.layout (sequence q)).1) atTop (𝓝 innerLimit))
    (ratio_large : Tendsto (fun q =>
      (C.layout (sequence q)).2.1 / (C.layout (sequence q)).1) atTop atTop) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (fun q => Fin.append (sequence (R.subsequence q))
          (R.rewriting.graph.branch (sequence (R.subsequence q))))) := by
  obtain ⟨D, Qc, hQc⟩ := infinite_ratio_center_source_with_forwardPlan C workingRoom sequence admitted ratio_large
  obtain ⟨k, hk, σ, hσ, M, R, Qr, hQr, T, hT, hrest⟩ :=
    D.endpoint_central_right_regimes_with_forwardPlan Qc workingRoom admitted innerLimit inner_gt_one inner_converges ratio_large
  obtain ⟨leftOp, rightOp, hleft, hright, hid, hrc, hrr, hpair⟩ := hrest
  let leftId := hid leftOp (by simp)
  let rightId := hid rightOp (by simp)
  let ρ := D.subsequence ∘ σ
  let J := twoSourceJetRewriting C D Qc R Qr workingRoom k T hT leftOp rightOp leftId rightId words
  have hratio := ratio_large.comp (D.strictMono.comp hσ).tendsto_atTop
  have hcut := cutLogGraph_eventually C (fun n => sequence (ρ n)) (fun n => admitted _) hratio k hk T hT
  have hlball := hleft.eventually (Metric.ball_mem_nhds _ leftOp.radius_positive)
  have hrball := hright.eventually (Metric.ball_mem_nhds _ rightOp.radius_positive)
  have hbase : ∀ᶠ n in atTop, sequence (ρ n) ∈ J.graph.base := by
    filter_upwards [hpair, hcut, hlball, hrball] with n hn hcutn hln hrn
    rcases hn with ⟨_, _, _, hadc, hadr, hpc, hpr, _, _⟩
    have hlen : rightActionLength C (sequence (D.subsequence (σ n))) k T =
        additiveBActionLength C (sequence (D.subsequence (σ n))) - T -
          additiveBActionLength C (sequence (D.subsequence (σ n))) / k := by
      unfold rightActionLength rightStart
      ring
    rw [hlen] at hadr hpr
    exact twoCallGraph_base_of_actual C hT leftOp rightOp Qc.primitive Qr.primitive D.reference
      leftId hcutn hln hadc hpc hadr hpr hrn
  have hlog := cutLogGraph_outer_diverges C (fun n => sequence (ρ n))
    (fun n => admitted _) hratio k T hT
  have heq : (fun n => |Fin.append (sequence (ρ n)) (J.graph.branch (sequence (ρ n)))
      (twoCallOldSlot a S ((1 : Fin 7).natAdd a))|) =
      (fun n => |Fin.append (sequence (ρ n)) ((cutLogGraph C k T hT).branch (sequence (ρ n)))
        ((1 : Fin 7).natAdd a)|) := by
    funext n
    exact congrArg abs (congrFun (twoCallGraph_log_coordinates C k T hT leftOp Qc.primitive
      Qr.primitive D.reference rightOp (sequence (ρ n))) ((1 : Fin 7).natAdd a))
  have hdiv : Tendsto (fun n => |Fin.append (sequence (ρ n)) (J.graph.branch (sequence (ρ n)))
      (twoCallOldSlot a S ((1 : Fin 7).natAdd a))|) atTop atTop := by
    rw [heq]
    exact hlog
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbase.and hpair)
  have hshift : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  let F : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => ρ (n + N)
    strictMono := (D.strictMono.comp hσ).comp hshift
    rewriting := J
    admissible := fun n => (hN (n + N) (by omega)).1
    alternative := Or.inr ⟨{
      coordinate := twoCallOldSlot a S ((1 : Fin 7).natAdd a)
      diverges := hdiv.comp hshift.tendsto_atTop }⟩ }
  refine ⟨F, twoSourceJetRewriting_forwardPlanSources C D Qc R Qr workingRoom k T hT leftOp rightOp leftId rightId words hQc hQr, ?_⟩
  let z : ℕ → Space (a + ((7 + bDim S) + segmentCount S)) := fun n =>
    Fin.append (sequence (ρ (n + N))) (J.graph.branch (sequence (ρ (n + N))))
  change ∀ j : Fin 2, Nonempty (TerminalCallSequenceRegime
    (twoCallFamily (a := a) (S := S) Qc.primitive Qr.primitive j) z)
  intro j
  fin_cases j
  · obtain ⟨roomc⟩ := hrc
    let croom := Qc.restrict_room roomc (fun n => n + N) hshift
    let cslot := (argumentBlockSlot a 7 (bDim S)).trans
      (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S))
    have hargs : ∀ n, (renameCall Qc.call cslot).arguments (z n) =
        reanchoredPoint (S := S) C (sequence (ρ (n + N))) T
          (rightStart C (sequence (ρ (n + N))) k - T) := by
      intro n
      have hb : sequence (ρ (n + N)) ∈ J.graph.base := (hN (n + N) (by omega)).1
      have hgc : sequence (ρ (n + N)) ∈ (centralArgumentGraph C k T hT leftOp).base := hb.1.1
      exact twoCallFamily_central_arguments C hT leftOp Qc.primitive Qr.primitive D.reference leftId hgc
    exact ⟨.large (Qc.copied_room cslot croom z hargs)⟩
  · obtain ⟨roomr⟩ := hrr
    let rroom := Qr.restrict_room roomr (fun n => n + N) hshift
    let rslot := argumentBlockSlot a (7 + bDim S) (segmentCount S)
    have hargs : ∀ n, (renameCall Qr.call rslot).arguments (z n) =
        segmentPoint C (sequence (ρ (n + N))) D.reference
          (rightStart C (sequence (ρ (n + N))) k)
          (rightActionLength C (sequence (ρ (n + N))) k T) := by
      intro n
      have hb : sequence (ρ (n + N)) ∈ J.graph.base := (hN (n + N) (by omega)).1
      have hgc : sequence (ρ (n + N)) ∈ (centralArgumentGraph C k T hT leftOp).base := hb.1.1
      rcases (hN (n + N) (by omega)).2 with ⟨_, _, _, _, _, hpc, _, _, _⟩
      have he := rightArgumentGraph_actual_arguments C hT leftOp Qc.primitive D.reference
        Qr.primitive leftId hgc hpc
      have hlen : rightActionLength C (sequence (ρ (n + N))) k T =
          additiveBActionLength C (sequence (ρ (n + N))) - T -
            additiveBActionLength C (sequence (ρ (n + N))) / k := by
        unfold rightActionLength rightStart
        ring
      exact he.trans (congrArg (fun h => segmentPoint C (sequence (ρ (n + N))) D.reference
        (rightStart C (sequence (ρ (n + N))) k) h) hlen).symm
    exact ⟨.large (Qr.copied_room rslot rroom z hargs)⟩

theorem additiveB_infinite_ratio_finite_inner_concretePlan_source_reduction
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (stateRoom : UniformKernelStateRoom K)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ q, sequence q ∈ K.domain)
    (innerLimit : ℝ) (inner_gt_one : 1 < innerLimit)
    (inner_converges : Tendsto (fun q => (C.layout (sequence q)).1) atTop (𝓝 innerLimit))
    (ratio_large : Tendsto (fun q =>
      (C.layout (sequence q)).2.1 / (C.layout (sequence q)).1) atTop atTop) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (fun q => Fin.append (sequence (R.subsequence q))
          (R.rewriting.graph.branch (sequence (R.subsequence q))))) := by
  obtain ⟨R, hplan, hregime⟩ := additiveB_infinite_ratio_finite_inner_forwardPlan_source_reduction
    C stateRoom workingRoom words sequence admitted innerLimit inner_gt_one inner_converges ratio_large
  exact ⟨R, fun j => (hplan j).concretePlans, hregime⟩

#print axioms additiveB_infinite_ratio_finite_inner_forwardPlan_source_reduction

end Hilbert16.RawPackets

