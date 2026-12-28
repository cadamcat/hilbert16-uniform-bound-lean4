import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyMembers
/-!
# Exact proxy restrictions retaining their physical start

Exactness places the member restriction on its actual history, retaining
all constants. Source: 03-separation.tex:1211–1287,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Choose the selected prefix, proxies and raw upgrade together on one
exact state, preserving the family's constant, precision and margin. -/
theorem probe_exact_proxy_geometry_controlled {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    (hexact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (joins : ∀ j ∈ R.retainedJoins, j < p)
    (B : CoupledProxyFamily G) (U : PrecedingTransitionUpgrade G B) (q : ℕ) :
    ∃ (M : SelectedCoupledPrefix D.pathSupply p ell) (B' : CoupledProxyFamily M.coupled)
      (U' : PrecedingTransitionUpgrade M.coupled B'),
      M.history = S.history q ∧ M.request = R ∧ HEq M.test (S.family.test q) ∧
      (M.evaluation ()).lift = (S.evaluation q).lift ∧
      U'.constant = U.constant ∧ U'.precision = U.precision ∧
      U'.anchorMargin = U.anchorMargin ∧ U'.far.threshold = U.far.threshold ∧
      (B'.narrowing ()).geometry.commonStart = (B.narrowing q).geometry.commonStart ∧
      (∀ j, j < p → (B'.narrowing ()).geometry.epsilon j = (S.family.test q).geometry.epsilon j) ∧
      ∀ sign j u, j < p → ((B'.narrowing ()).geometry.room sign j).start < u →
        ((S.family.test q).geometry.room sign j).start < u →
        ((B'.narrowing ()).geometry.room sign j).good u = ((S.family.test q).geometry.room sign j).good u ∧
        ((B'.narrowing ()).geometry.room sign j).collarWidth u =
          ((S.family.test q).geometry.room sign j).collarWidth u ∧
        ((B'.narrowing ()).geometry.room sign j).side u = ((S.family.test q).geometry.room sign j).side u := by
  obtain ⟨bounds, hstate⟩ := hexact q
  let actual : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := bounds }
  have core : ∀ st : PacketPathState C, st = actual →
      ∃ (cp : CoupledFamily st.family st.evaluation p ell)
        (ctl : CoupledQuantitativeControl cp) (B' : CoupledProxyFamily cp)
        (U' : PrecedingTransitionUpgrade cp B'),
        st.request = R ∧ HEq (st.family.test ()) (S.family.test q) ∧
        (st.evaluation ()).lift = (S.evaluation q).lift ∧
        U'.constant = U.constant ∧ U'.precision = U.precision ∧
        U'.anchorMargin = U.anchorMargin ∧ U'.far.threshold = U.far.threshold ∧
        (B'.narrowing ()).geometry.commonStart = (B.narrowing q).geometry.commonStart ∧
        (∀ j ∈ st.request.retainedJoins, j < p) ∧
        (∀ j, j < p → (B'.narrowing ()).geometry.epsilon j = (S.family.test q).geometry.epsilon j) ∧
        ∀ sign j u, j < p → ((B'.narrowing ()).geometry.room sign j).start < u →
          ((S.family.test q).geometry.room sign j).start < u →
          ((B'.narrowing ()).geometry.room sign j).good u = ((S.family.test q).geometry.room sign j).good u ∧
          ((B'.narrowing ()).geometry.room sign j).collarWidth u =
            ((S.family.test q).geometry.room sign j).collarWidth u ∧
          ((B'.narrowing ()).geometry.room sign j).side u = ((S.family.test q).geometry.room sign j).side u := by
    intro st hst
    subst st
    refine ⟨probeCoupledMember G q, probeControlMember Q q, probeProxyMember B q,
      probeUpgradeMember B U q, rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, joins, (B.narrowing q).inner_epsilon, ?_⟩
    intro sign j u hj hu hv
    exact ⟨(B.narrowing q).inner_joins sign j u hj hu hv,
      (B.narrowing q).inner_rooms sign j u hj hu hv⟩
  obtain ⟨cp, ctl, B', U', hreq, htest, hlift, hK, hc, hmargin, hfar, hstart, hnlj, heps, hrooms⟩ :=
    core (D.pathSupply.state (S.history q)) hstate
  exact ⟨{ history := S.history q, coupled := cp, control := ctl, no_later_joins := hnlj },
    B', U', rfl, hreq, htest, hlift, hK, hc, hmargin, hfar, hstart, heps, hrooms⟩

/-- Choose the selected prefix, proxies and raw upgrade together on one
exact state, preserving the family's constant, precision and margin. -/
theorem probe_exact_proxy_geometry {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    (hexact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (joins : ∀ j ∈ R.retainedJoins, j < p)
    (B : CoupledProxyFamily G) (U : PrecedingTransitionUpgrade G B) (q : ℕ) :
    ∃ (M : SelectedCoupledPrefix D.pathSupply p ell) (B' : CoupledProxyFamily M.coupled)
      (U' : PrecedingTransitionUpgrade M.coupled B'),
      M.history = S.history q ∧ M.request = R ∧ HEq M.test (S.family.test q) ∧
      (M.evaluation ()).lift = (S.evaluation q).lift ∧
      U'.constant = U.constant ∧ U'.precision = U.precision ∧
      U'.anchorMargin = U.anchorMargin ∧ U'.far.threshold = U.far.threshold ∧
      (B'.narrowing ()).geometry.commonStart = (B.narrowing q).geometry.commonStart := by
  obtain ⟨M, B', U', hh, hr, ht, hl, hK, hc, hm, hf, hs, _, _⟩ :=
    probe_exact_proxy_geometry_controlled hexact G Q joins B U q
  exact ⟨M, B', U', hh, hr, ht, hl, hK, hc, hm, hf, hs⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
