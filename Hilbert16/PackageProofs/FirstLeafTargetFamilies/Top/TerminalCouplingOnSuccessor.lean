import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyFromJoins
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalCouplingRequestControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalOldJoinDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
/-!
# Recoupling the last selected family on its terminal successor

The terminal request has no new join and changes no exponent. All old
joins retain common bounds, and the actual successor's quantitative data
supply one complete coupling and its exact selected prefixes.
Source: 03-separation.tex:106–112,270–294,1118–1166,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Recouple on the prescribed terminal successor, keeping actual piece
values and all common numerical and history controls on that same family. -/
theorem leaf_terminal_coupling_on_successor
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G) (a : ℝ)
    (href : (leafTerminalRequest C R p ell a R.ordinary).Refines R')
    (oldjoins : ∀ j ∈ R.retainedJoins, j < p)
    (newjoins : R'.retainedJoins = R.retainedJoins) (window : 2 ≤ R'.collarWindowConstant)
    (exact : S'.Exact) (floor : S'.StartFloor) (phase : UniformHorizontalPhase S'.family)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (clock' : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (G' : CoupledFamily S'.family S'.evaluation p ell)
      (Q' : CoupledQuantitativeControl G') (P' : SelectedCoupledFamily D.pathSupply G'),
      G'.bounds.constant = S'.bounds.constant ∧ Q'.far.threshold = G'.bounds.threshold ∧
      (∀ q, (P'.selected q).history = S'.history q ∧
        (P'.selected q).control.far.threshold = Q'.far.threshold ∧
        (P'.selected q).coupled.bounds.threshold = G'.bounds.threshold) ∧
      Q'.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      (∀ q sign j (hj : j ≤ p) z,
        z ∈ ((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
        z ∈ ((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
        ((G'.packet q sign).piece j hj).jet [] z = ((G.packet q sign).piece j hj).jet [] z) ∧
      ∀ q,
        (P'.selected q).history = S'.history q ∧
        (P'.selected q).control.far.threshold = Q'.far.threshold ∧
        (P'.selected q).coupled.bounds.threshold = G'.bounds.threshold ∧
        (∀ sign, ((P'.selected q).coupled.packet () sign).sourceCount ≤ G'.sourceCount) ∧
        (∀ sign i, G'.sourcePrecision ≤ (((P'.selected q).coupled.packet () sign).source i).precision) ∧
        (∀ sign i, (((P'.selected q).coupled.packet () sign).source i).prefactor ≤ G'.commonBound) ∧
        (∀ sign i, G'.sourcePrecision ≤ (((P'.selected q).coupled.packet () sign).source i).costLower) ∧
        (∀ sign, G'.sourcePrecision ≤ ((P'.selected q).coupled.packet () sign).joinPrecision) ∧
        (∀ sign, ((P'.selected q).coupled.packet () sign).joinConstant ≤ G'.commonBound) ∧
        (P'.selected q).coupled.commonBound = G'.commonBound ∧
        (P'.selected q).coupled.sourcePrecision = G'.sourcePrecision ∧
        (P'.selected q).coupled.sourceCount = G'.sourceCount ∧
        (P'.selected q).coupled.bounds.constant = G'.bounds.constant ∧
        (D.pathSupply.state (P'.selected q).history).family.commonBound = S'.family.commonBound ∧
        (P'.selected q).control.polylogPower = Q'.polylogPower ∧
        (P'.selected q).control.bufferPower = Q'.bufferPower ∧
        (P'.selected q).control.sideWeight = Q'.sideWeight ∧
        (P'.selected q).control.epsilon = Q'.epsilon ∧
        (P'.selected q).control.widthPower = Q'.widthPower ∧
        (P'.selected q).control.marginConstant = Q'.marginConstant ∧
        (P'.selected q).control.cutoffLoss = Q'.cutoffLoss ∧
        (∀ Gr : CoupledGrowth G', ∃ Gr' : CoupledGrowth (P'.selected q).coupled,
          Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold) ∧
        (∀ Env : CoupledSourceEnvelope G', ∃ Env' : CoupledSourceEnvelope (P'.selected q).coupled,
          Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
            Env'.far.threshold = Env.far.threshold) := by
  obtain ⟨raw, retained, joins, norms, zeroth, first, side, dominance, taylor, window⟩ :=
    leaf_terminal_coupling_request_controls Q a href newjoins oldjoins window
  let piece := fun q sign j (hj : j ≤ p) =>
    leafCoupledPieceEvaluation (S'.evaluation q) sign j p ell (raw sign j hj)
  obtain ⟨H, hH, bound⟩ := leaf_terminal_old_join_decay S S' G Q shift successor kept
    clock offset anchor raw piece
  have anchor' q : (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift) := by
    have hpath := (successor q).1.2.2.2.2.1
    rw [(successor q).2.1]
    linarith [anchor q]
  obtain ⟨G', Q', _, constant, far, _, loss, pieces⟩ :=
    leaf_general_family_from_joins S' exact floor p ell piece raw retained joins norms zeroth first
      side taylor window phase clock' (offset + shift) anchor'
      (fun q => dominance.trans (S'.family.test q).side_weight_guard)
      G.commonBound G.sourcePrecision G.commonBound_positive G.sourcePrecision_positive H hH bound
  obtain ⟨P', members⟩ := selected_coupled_family S' exact G' Q' joins
  refine ⟨G', Q', P', constant, far,
    (fun q => ⟨(members q).1, (members q).2.1, (members q).2.2.1⟩), loss, ?_, members⟩
  intro q sign j hj z hz hz'
  exact leaf_same_path_piece_value (S.evaluation q) (S'.evaluation q)
    (successor q).1 (successor q).2.2.1 sign j p ell
    ((G.packet q sign).piece j hj) ((G'.packet q sign).piece j hj) z hz hz'

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
