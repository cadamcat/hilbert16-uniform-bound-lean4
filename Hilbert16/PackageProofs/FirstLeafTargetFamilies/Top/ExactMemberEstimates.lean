import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
/-!
# Common estimates on prescribed exact singleton couplings

The exact state equation and the actual coupling identity transport the
family's growth and source envelope without choosing member constants.
Source: 03-separation.tex:78–112,435–500,765–794,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A canonical singleton coupling on an exact history inherits the SAME
family growth and source envelope, with their exact constants and thresholds. -/
theorem leaf_exact_member_estimates {D : PacketData C}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Gr : CoupledGrowth G) (Env : CoupledSourceEnvelope G) (q : ℕ)
    (M : SelectedCoupledPrefix D.pathSupply p ell) (history : M.history = S.history q)
    (coupling : HEq M.coupled (coupledMember G q)) :
    ∃ (Gr' : CoupledGrowth M.coupled) (Env' : CoupledSourceEnvelope M.coupled),
      Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold ∧
      Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
      Env'.far.threshold = Env.far.threshold := by
  obtain ⟨B, hB⟩ := exact q
  let state : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := B }
  have hstate : D.pathSupply.state M.history = state :=
    (congrArg D.pathSupply.state history).trans hB
  have core : ∀ st : PacketPathState C, st = state →
      ∀ cp : CoupledFamily st.family st.evaluation p ell, HEq cp (coupledMember G q) →
        ∃ (Gr' : CoupledGrowth cp) (Env' : CoupledSourceEnvelope cp),
          Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold ∧
          Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
          Env'.far.threshold = Env.far.threshold := by
    intro st hst
    subst st
    intro cp hcp
    have hc : cp = coupledMember G q := eq_of_heq hcp
    subst cp
    exact ⟨growthMember Gr q, envelopeMember Env q, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact core (D.pathSupply.state M.history) hstate M.coupled coupling

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
