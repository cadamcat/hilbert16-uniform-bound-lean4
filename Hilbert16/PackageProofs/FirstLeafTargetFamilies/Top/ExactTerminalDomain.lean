import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactMemberEstimates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalNormalizedBound
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# Exact transport of terminal envelope, collar and domain estimates

The state and canonical coupling identities identify the same normalized
function and its geometry, without choosing a new selected prefix.
Source: 03-separation.tex:1065–1166,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.Separation (pathDefect)
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The exact prescribed history preserves this terminal estimate and its constants. -/
theorem leaf_exact_terminal_envelope
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell) (q : ℕ)
    (M : SelectedCoupledPrefix D.pathSupply p ell) (history : M.history = S.history q)
    (coupling : HEq M.coupled (coupledMember G q)) (lf : Fin k) (a : ℝ)
    (H : RateThreshold m) (amplitude : ℝ)
    (estimate : ∀ z ∈ fullCoupledDomain M.test.geometry p,
        M.test.InWindow H z.re →
      ‖pathDefect (terminalNormalizedFullValue M.coupled () lf a) z‖ ≤ amplitude * Real.exp (-z.re)) :
    ∀ z ∈ fullCoupledDomain (S.family.test q).geometry p,
        (S.family.test q).InWindow H z.re →
      ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ amplitude * Real.exp (-z.re) := by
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
        (∀ z ∈ fullCoupledDomain (st.family.test ()).geometry p,
        (st.family.test ()).InWindow H z.re →
      ‖pathDefect (terminalNormalizedFullValue cp () lf a) z‖ ≤ amplitude * Real.exp (-z.re)) →
        ∀ z ∈ fullCoupledDomain (S.family.test q).geometry p,
        (S.family.test q).InWindow H z.re →
      ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ amplitude * Real.exp (-z.re) := by
    intro st hst
    subst st
    intro cp hcp
    have hc : cp = coupledMember G q := eq_of_heq hcp
    subst cp
    exact fun h => h
  exact core (D.pathSupply.state M.history) hstate M.coupled coupling estimate

/-- The exact prescribed history preserves this terminal estimate and its constants. -/
theorem leaf_exact_terminal_collar
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell) (q : ℕ)
    (M : SelectedCoupledPrefix D.pathSupply p ell) (history : M.history = S.history q)
    (coupling : HEq M.coupled (coupledMember G q)) (lf : Fin k) (a : ℝ)
    (offset amplitude : ℝ)
    (estimate : ∀ sign z, z ∈ (M.test.geometry.room sign p).collar →
      (S.family.test q).workingAnchor + offset ≤ z.re →
      ‖(M.coupled.packet () sign).value z * terminalNormalizer M.test.path lf a z‖ ≤ amplitude) :
    ∀ sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).workingAnchor + offset ≤ z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ amplitude := by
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
        (∀ sign z, z ∈ ((st.family.test ()).geometry.room sign p).collar →
      (S.family.test q).workingAnchor + offset ≤ z.re →
      ‖(cp.packet () sign).value z * terminalNormalizer (st.family.test ()).path lf a z‖ ≤ amplitude) →
        ∀ sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).workingAnchor + offset ≤ z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ amplitude := by
    intro st hst
    subst st
    intro cp hcp
    have hc : cp = coupledMember G q := eq_of_heq hcp
    subst cp
    exact fun h => h
  exact core (D.pathSupply.state M.history) hstate M.coupled coupling estimate

/-- The exact prescribed history preserves this terminal estimate and its constants. -/
theorem leaf_exact_terminal_domain_bound
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell) (q : ℕ)
    (M : SelectedCoupledPrefix D.pathSupply p ell) (history : M.history = S.history q)
    (coupling : HEq M.coupled (coupledMember G q)) (lf : Fin k) (a : ℝ)
    (last : p.val + 1 = m) (bound offset floor : ℝ)
    (estimate : let left := max ((S.family.test q).geometry.commonStart + offset) floor
    (S.family.test q).geometry.commonStart < left ∧
    (∀ z ∈ terminalGoodDomain (S.family.test q).geometry p, left < z.re →
      ‖terminalNormalizedFullValue G q lf a z‖ ≤ bound) ∧
    ∀ sign z,
      z ∈ coupledDomain (terminalNarrowing (S.family.test q).geometry p last).geometry sign p ∩
        {w | signedHeight sign w <
          ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).good w.re +
          ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).collarWidth w.re} →
      left < z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ bound) :
    let left := max (M.test.geometry.commonStart + offset) floor
    M.test.geometry.commonStart < left ∧
    (∀ z ∈ terminalGoodDomain M.test.geometry p, left < z.re →
      ‖terminalNormalizedFullValue M.coupled () lf a z‖ ≤ bound) ∧
    ∀ sign z,
      z ∈ coupledDomain (terminalNarrowing M.test.geometry p last).geometry sign p ∩
        {w | signedHeight sign w <
          ((terminalNarrowing M.test.geometry p last).geometry.room sign p).good w.re +
          ((terminalNarrowing M.test.geometry p last).geometry.room sign p).collarWidth w.re} →
      left < z.re →
      ‖(M.coupled.packet () sign).value z * terminalNormalizer M.test.path lf a z‖ ≤ bound := by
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
        (let left := max ((S.family.test q).geometry.commonStart + offset) floor
    (S.family.test q).geometry.commonStart < left ∧
    (∀ z ∈ terminalGoodDomain (S.family.test q).geometry p, left < z.re →
      ‖terminalNormalizedFullValue G q lf a z‖ ≤ bound) ∧
    ∀ sign z,
      z ∈ coupledDomain (terminalNarrowing (S.family.test q).geometry p last).geometry sign p ∩
        {w | signedHeight sign w <
          ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).good w.re +
          ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).collarWidth w.re} →
      left < z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ bound) →
        let left := max ((st.family.test ()).geometry.commonStart + offset) floor
    (st.family.test ()).geometry.commonStart < left ∧
    (∀ z ∈ terminalGoodDomain (st.family.test ()).geometry p, left < z.re →
      ‖terminalNormalizedFullValue cp () lf a z‖ ≤ bound) ∧
    ∀ sign z,
      z ∈ coupledDomain (terminalNarrowing (st.family.test ()).geometry p last).geometry sign p ∩
        {w | signedHeight sign w <
          ((terminalNarrowing (st.family.test ()).geometry p last).geometry.room sign p).good w.re +
          ((terminalNarrowing (st.family.test ()).geometry p last).geometry.room sign p).collarWidth w.re} →
      left < z.re →
      ‖(cp.packet () sign).value z * terminalNormalizer (st.family.test ()).path lf a z‖ ≤ bound := by
    intro st hst
    subst st
    intro cp hcp
    have hc : cp = coupledMember G q := eq_of_heq hcp
    subst cp
    exact fun h => h
  exact core (D.pathSupply.state M.history) hstate M.coupled coupling estimate

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
