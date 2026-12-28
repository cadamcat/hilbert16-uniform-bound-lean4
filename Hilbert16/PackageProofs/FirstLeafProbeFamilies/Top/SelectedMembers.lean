import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactMember
/-!
# A selected family on the original exact histories

The common coupling is realized on every recorded history using the exact
state equations. The native selected-family record keeps the common
functions and lifts. The numerical control and source constants remain
those of the original family, including restrictions of its growth and
source envelope.
Source: 03-separation.tex:78–112,1211–1287,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Select the actual histories without changing the family's constants. -/
theorem probe_selected_coupled_family {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (hexact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p) :
    ∃ P : SelectedCoupledFamily D.pathSupply G, ∀ q,
      (P.selected q).history = S.history q ∧
      (P.selected q).control.far.threshold = Q.far.threshold ∧
      (P.selected q).coupled.bounds.threshold = G.bounds.threshold ∧
      (∀ sign, ((P.selected q).coupled.packet () sign).sourceCount ≤ G.sourceCount) ∧
      (∀ sign i, G.sourcePrecision ≤
        (((P.selected q).coupled.packet () sign).source i).precision) ∧
      (∀ sign i, (((P.selected q).coupled.packet () sign).source i).prefactor ≤ G.commonBound) ∧
      (∀ sign i, G.sourcePrecision ≤
        (((P.selected q).coupled.packet () sign).source i).costLower) ∧
      (∀ sign, G.sourcePrecision ≤ ((P.selected q).coupled.packet () sign).joinPrecision) ∧
      (∀ sign, ((P.selected q).coupled.packet () sign).joinConstant ≤ G.commonBound) ∧
      (P.selected q).coupled.commonBound = G.commonBound ∧
      (P.selected q).coupled.sourcePrecision = G.sourcePrecision ∧
      (P.selected q).coupled.sourceCount = G.sourceCount ∧
      (P.selected q).coupled.bounds.constant = G.bounds.constant ∧
      (D.pathSupply.state (P.selected q).history).family.commonBound = S.family.commonBound ∧
      (P.selected q).control.polylogPower = Q.polylogPower ∧
      (P.selected q).control.bufferPower = Q.bufferPower ∧
      (P.selected q).control.sideWeight = Q.sideWeight ∧
      (P.selected q).control.epsilon = Q.epsilon ∧
      (P.selected q).control.widthPower = Q.widthPower ∧
      (P.selected q).control.marginConstant = Q.marginConstant ∧
      (P.selected q).control.cutoffLoss = Q.cutoffLoss ∧
      (∀ Gr : CoupledGrowth G, ∃ Gr' : CoupledGrowth (P.selected q).coupled,
        Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold) ∧
      (∀ Env : CoupledSourceEnvelope G, ∃ Env' : CoupledSourceEnvelope (P.selected q).coupled,
        Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
          Env'.far.threshold = Env.far.threshold) := by
  choose M hhist hreq htest hlift hfar hthr hval hsc hsp hpf hcost hjp hjc
    hcb hspe hsce hbc hfcb hpoly hbuf hside hepsilon hwidth hmargin hcutoff hgrowth henv using
    fun q => probe_exact_coupled_member hexact G Q joins q
  refine ⟨{ selected := M, request := hreq, tests := htest, values := hval, lifts := hlift }, ?_⟩
  intro q
  exact ⟨hhist q, hfar q, hthr q, hsc q, hsp q, hpf q, hcost q, hjp q, hjc q,
    hcb q, hspe q, hsce q, hbc q, hfcb q, hpoly q, hbuf q, hside q, hepsilon q,
    hwidth q, hmargin q, hcutoff q, hgrowth q, henv q⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
