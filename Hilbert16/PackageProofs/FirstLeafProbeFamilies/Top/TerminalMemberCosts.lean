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
# Source counts and costs on exact terminal members

The exact history state identifies the whole canonical member coupling.
Its original finite source count and common double exponential cost bound
therefore remain available on the actual selected prefix.
Source: 03-separation.tex:78–112,1118–1147,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The exact state equation keeps the count and cost estimates for the
same finite supported sources on the selected member. -/
theorem probe_terminal_member_costs
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (envelope : CoupledSourceEnvelope G) (q : ℕ)
    (M : SelectedCoupledPrefix D.pathSupply p ell)
    (history : M.history = S.history q) (coupling : HEq M.coupled (probeCoupledMember G q)) :
    M.test.path = (S.family.test q).path ∧
    (∀ sign, (M.coupled.packet () sign).sourceCount ≤ G.sourceCount) ∧
    ∀ sign j z, z ∈ coupledDomain M.test.geometry sign p →
      envelope.far.threshold.Ready M.test.path z.re →
      ((M.coupled.packet () sign).source j).value z ≠ 0 →
        Real.exp (envelope.costConstant * Real.exp z.re) ≤
          ((M.coupled.packet () sign).source j).cost z := by
  obtain ⟨B, hB⟩ := exact q
  let state : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := B }
  have core : ∀ st : PacketPathState C, st = state →
      ∀ cp : CoupledFamily st.family st.evaluation p ell,
        HEq cp (probeCoupledMember G q) →
        (st.family.test ()).path = (S.family.test q).path ∧
        (∀ sign, (cp.packet () sign).sourceCount ≤ G.sourceCount) ∧
        ∀ sign j z, z ∈ coupledDomain (st.family.test ()).geometry sign p →
          envelope.far.threshold.Ready (st.family.test ()).path z.re →
          ((cp.packet () sign).source j).value z ≠ 0 →
            Real.exp (envelope.costConstant * Real.exp z.re) ≤
              ((cp.packet () sign).source j).cost z := by
    intro st hst cp hcp
    subst st
    cases eq_of_heq hcp
    exact ⟨rfl, G.source_count q, envelope.double_exponential q⟩
  apply core (D.pathSupply.state M.history) ?_ M.coupled coupling
  rw [history]
  exact hB

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
