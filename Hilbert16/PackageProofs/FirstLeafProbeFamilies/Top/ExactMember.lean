import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
/-!
# Exact history states carry the common member restrictions

The exact state equation transports the restricted coupling to the
recorded history. This keeps its original request, test and lift,
together with all common constants used by the finite construction.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The member's state of an exact family: the request, the member's test, its evaluation and the
state's bounds `B` (`SelectedHistoryFamily.Exact`).
Source: 03-separation.tex:78–112,1211–1287. -/
private def memberState {D : PacketData C} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R) (q : ℕ)
    (B : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q)) :
    PacketPathState C where
  request := R
  family := S.family.reindex (fun _ : Unit => q)
  evaluation := fun _ => S.evaluation q
  bounds := B

/-- The selected prefix of one member: the restricted coupling and control on the member's exact
state, whose history is the member's, together with the equalities of the copied fields.
Source: 03-separation.tex:78–112,270–294,1211–1287. -/
theorem probe_exact_coupled_member {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R} (hexact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (hj : ∀ j ∈ R.retainedJoins, j < p) (q : ℕ) :
    ∃ M : SelectedCoupledPrefix D.pathSupply p ell,
      M.history = S.history q ∧
      (D.pathSupply.state M.history).request = R ∧
      HEq M.test (S.family.test q) ∧
      (M.evaluation ()).lift = (S.evaluation q).lift ∧
      M.control.far.threshold = Q.far.threshold ∧
      M.coupled.bounds.threshold = G.bounds.threshold ∧
      (∀ sign, (M.coupled.packet () sign).value = (G.packet q sign).value) ∧
      (∀ sign, (M.coupled.packet () sign).sourceCount ≤ G.sourceCount) ∧
      (∀ sign i, G.sourcePrecision ≤ ((M.coupled.packet () sign).source i).precision) ∧
      (∀ sign i, ((M.coupled.packet () sign).source i).prefactor ≤ G.commonBound) ∧
      (∀ sign i, G.sourcePrecision ≤ ((M.coupled.packet () sign).source i).costLower) ∧
      (∀ sign, G.sourcePrecision ≤ (M.coupled.packet () sign).joinPrecision) ∧
      (∀ sign, (M.coupled.packet () sign).joinConstant ≤ G.commonBound) ∧
      M.coupled.commonBound = G.commonBound ∧ M.coupled.sourcePrecision = G.sourcePrecision ∧
      M.coupled.sourceCount = G.sourceCount ∧ M.coupled.bounds.constant = G.bounds.constant ∧
      (D.pathSupply.state M.history).family.commonBound = S.family.commonBound ∧
      M.control.polylogPower = Q.polylogPower ∧ M.control.bufferPower = Q.bufferPower ∧
      M.control.sideWeight = Q.sideWeight ∧ M.control.epsilon = Q.epsilon ∧
      M.control.widthPower = Q.widthPower ∧ M.control.marginConstant = Q.marginConstant ∧
      M.control.cutoffLoss = Q.cutoffLoss ∧
      (∀ Gr : CoupledGrowth G, ∃ Gr' : CoupledGrowth M.coupled,
        Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold) ∧
      (∀ Env : CoupledSourceEnvelope G, ∃ Env' : CoupledSourceEnvelope M.coupled,
        Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
          Env'.far.threshold = Env.far.threshold) := by
  obtain ⟨B, hB⟩ := hexact q
  have core : ∀ st : PacketPathState C, st = memberState S q B →
      ∃ cp : CoupledFamily st.family st.evaluation p ell,
        ∃ ctl : CoupledQuantitativeControl cp,
          st.request = R ∧
          HEq (st.family.test ()) (S.family.test q) ∧
          (st.evaluation ()).lift = (S.evaluation q).lift ∧
          ctl.far.threshold = Q.far.threshold ∧
          cp.bounds.threshold = G.bounds.threshold ∧
          (∀ sign, (cp.packet () sign).value = (G.packet q sign).value) ∧
          (∀ sign, (cp.packet () sign).sourceCount ≤ G.sourceCount) ∧
          (∀ sign i, G.sourcePrecision ≤ ((cp.packet () sign).source i).precision) ∧
          (∀ sign i, ((cp.packet () sign).source i).prefactor ≤ G.commonBound) ∧
          (∀ sign i, G.sourcePrecision ≤ ((cp.packet () sign).source i).costLower) ∧
          (∀ sign, G.sourcePrecision ≤ (cp.packet () sign).joinPrecision) ∧
          (∀ sign, (cp.packet () sign).joinConstant ≤ G.commonBound) ∧
          cp.commonBound = G.commonBound ∧ cp.sourcePrecision = G.sourcePrecision ∧
          cp.sourceCount = G.sourceCount ∧ cp.bounds.constant = G.bounds.constant ∧
          st.family.commonBound = S.family.commonBound ∧
          ctl.polylogPower = Q.polylogPower ∧ ctl.bufferPower = Q.bufferPower ∧
          ctl.sideWeight = Q.sideWeight ∧ ctl.epsilon = Q.epsilon ∧
          ctl.widthPower = Q.widthPower ∧ ctl.marginConstant = Q.marginConstant ∧
          ctl.cutoffLoss = Q.cutoffLoss ∧
          (∀ Gr : CoupledGrowth G, ∃ Gr' : CoupledGrowth cp,
            Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧
              Gr'.threshold = Gr.threshold) ∧
          (∀ Env : CoupledSourceEnvelope G, ∃ Env' : CoupledSourceEnvelope cp,
            Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
              Env'.far.threshold = Env.far.threshold) ∧
          ∀ j ∈ st.request.retainedJoins, j < p := by
    intro st hst
    subst hst
    refine ⟨probeCoupledMember G q, probeControlMember Q q, rfl, HEq.rfl, rfl, rfl, rfl, fun _ => rfl,
      fun sign => G.source_count q sign, fun sign i => G.source_precision q sign i,
      fun sign i => G.source_prefactor q sign i, fun sign i => G.source_cost q sign i,
      fun sign => G.join_precision q sign, fun sign => G.join_constant q sign,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun Gr => ⟨probeGrowthMember Gr q, rfl, rfl, rfl⟩,
      fun Env => ⟨probeEnvelopeMember Env q, rfl, rfl, rfl⟩, hj⟩
  obtain ⟨cp, ctl, hreq, htest, hlift, hfar, hthr, hval, hsc, hsp, hpf, hcost, hjp, hjc,
      hcb, hspe, hsce, hbc, hfcb, hpoly, hbuf, hside, hepsilon, hwidth, hmargin, hcutoff, hgrowth, henv, hnlj⟩ :=
    core (D.pathSupply.state (S.history q)) hB
  refine ⟨{ history := S.history q, coupled := cp, control := ctl, no_later_joins := hnlj },
    rfl, hreq, htest, hlift, hfar, hthr, hval, hsc, hsp, hpf, hcost, hjp, hjc,
    hcb, hspe, hsce, hbc, hfcb, hpoly, hbuf, hside, hepsilon, hwidth, hmargin, hcutoff, hgrowth, henv⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
