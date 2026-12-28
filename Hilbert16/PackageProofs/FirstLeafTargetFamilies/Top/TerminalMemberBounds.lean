import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactTerminalEstimates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalFamilyIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalNormalizedCollar
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.Retest.FormalArray
/-!
# Common terminal collar bounds on the original selected histories

The prescribed finite coefficient data supply common isolation constants.
The actual family floor supplies one forward readiness offset, and exact
state transport places every estimate on the same normalized successors.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Produce evaluations, common isolation and normalized collar bounds on
the prescribed selected prefixes, with readiness discharged on full forward rays. -/
theorem leaf_terminal_member_bounds
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (floor : S.StartFloor) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G)
    (P : SelectedCoupledFamily D.pathSupply (coupledFamilySourceRestriction G))
    (histories : ∀ q, (P.selected q).history = S.history q)
    (coupling : ∀ q, HEq (P.selected q).coupled (coupledMember (coupledFamilySourceRestriction G) q))
    (a : ℝ) (last : p.val + 1 = m) (lf : Fin k) (hlf : F.freeNode lf = p)
    (uses : ∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a,
      none, p, .collar⟩ : PacketDomainUse m) ∈ R.domainUses)
    (budget : Bool → ℝ) (K : Bool → Set (ComplexSpace n)) (J : Bool → Finset ℝ)
    (B gap : ℝ) (hB : 0 ≤ B) (hgap : 0 < gap)
    (data : ∀ sign,
      a < budget sign ∧
        (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈ R.transitions ∧
        IsCompact (K sign) ∧ R.ordinary.larger ⊆ K sign ∧
        (∀ c, c ∈ J sign ↔ c = a ∨
          c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧ c < max 0 (budget sign) + 1) ∧
        (∀ c ∈ J sign, K sign ⊆ (C.coefficient sign (Function.update ell p c)).domain) ∧
        (∀ c ∈ J sign, ∀ t ∈ K sign,
          ‖(C.coefficient sign (Function.update ell p c)).value t‖ ≤ B) ∧
        (∀ c ∈ J sign, ∀ word ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
          terminalOrdinaryProjection x ∈ K sign →
          ‖complexIndependentJet word
            (fun y => (C.coefficient sign (Function.update ell p c)).value
              (terminalOrdinaryProjection y)) x‖ ≤ B) ∧
        gap ≤ budget sign - a ∧ ∀ c ∈ J sign, a < c → gap ≤ c - a)
    (earlier : ∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ R.ordinary.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
      ∃ offset constant precision collarBound : ℝ,
        0 ≤ offset ∧ 0 < constant ∧ 0 < precision ∧ 0 < collarBound ∧
        ∀ q, ∃ ev : ∀ sign, FormulaEvaluation ((P.selected q).evaluation ())
            (childIsolationFormula C sign p ell a) ((P.selected q).test.admittedRegion (P.selected q).coupled.bounds.threshold sign p .collar),
          (∀ u, (S.family.test q).workingAnchor + offset ≤ u →
            H.Ready (P.selected q).test.path u) ∧
          (∀ sign z, z ∈ ((P.selected q).test.admittedRegion (P.selected q).coupled.bounds.threshold sign p .collar) →
            (ev sign).jet [] z =
              Complex.exp ((a : ℂ) * ((P.selected q).test.geometry.determination sign p).scale p z) *
                (((P.selected q).evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
              (((P.selected q).evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
          ∀ sign z, z ∈ ((P.selected q).test.geometry.room sign p).collar →
            (S.family.test q).workingAnchor + offset ≤ z.re →
            (∀ word ∈ (P.selected q).request.derivatives,
              ‖(ev sign).jet word z‖ ≤
                constant * Real.exp (-precision * (P.selected q).test.path.joinCost p z.re)) ∧
            ‖((P.selected q).coupled.packet () sign).value z *
              terminalNormalizer (P.selected q).test.path lf a z‖ ≤ collarBound := by
  classical
  have hab := fun sign => (data sign).1
  have transitions := fun sign => (data sign).2.1
  have room := fun sign => (data sign).2.2.2.1
  have hJ := fun sign => (data sign).2.2.2.2.1
  have domains := fun sign => (data sign).2.2.2.2.2.1
  have value := fun sign => (data sign).2.2.2.2.2.2.1
  have jet := fun sign => (data sign).2.2.2.2.2.2.2.1
  have gapChild := fun sign => (data sign).2.2.2.2.2.2.2.2.2
  obtain ⟨evaluation, scalar, H, gate, packet, constant, precision, hconstant, hprecision, estimate⟩ :=
    leaf_terminal_family_isolation S G.bounds p ell a last lf hlf
      (fun sign => Q.raw_labels sign p le_rfl) uses budget K J B gap hB hgap
      hab transitions room hJ domains jet gapChild earlier
  have coefficient : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      ‖(C.coefficient sign (Function.update ell p a)).value ((S.family.test q).ordinary.value z)‖ ≤ B := by
    intro q sign z hz
    exact value sign a ((hJ sign a).mpr (Or.inl rfl)) _
      (room sign ((S.family.test q).room_ordinary_range hz.1).2)
  have coefficientRoom : ∀ sign, R.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain := fun sign =>
    (room sign).trans (domains sign a ((hJ sign a).mpr (Or.inl rfl)))
  obtain ⟨collarBound, hcollarBound, collar⟩ :=
    leaf_terminal_normalized_collar (coupledFamilySourceRestriction G) a last hlf evaluation scalar
      B hB coefficient coefficientRoom H constant precision hconstant hprecision packet
      (fun q sign z hz hr => estimate q sign z hz hr [] Q.zeroth)
  obtain ⟨offset, hoffset, ready⟩ := leaf_selected_forward_ready S floor H gate
  have anchorReady : ∀ q u, (S.family.test q).workingAnchor + offset ≤ u →
      (S.family.test q).InWindow H u := by
    intro q u hu
    have hg := (S.family.test q).commonStart_lt_workingAnchor
    exact ⟨by linarith [R.backstep_nonnegative], ready q u (by linarith [R.backstep_nonnegative])⟩
  refine ⟨H, gate, offset, constant, precision, collarBound, hoffset, hconstant, hprecision,
    hcollarBound, ?_⟩
  intro q
  obtain ⟨ev, hready, hscalar, hisolation, hcollar⟩ :=
    leaf_exact_terminal_estimates S exact (coupledFamilySourceRestriction G) lf a H
      offset constant precision collarBound evaluation anchorReady scalar estimate collar q
      (P.selected q) (histories q) (coupling q)
  exact ⟨ev, fun u hu => (hready u hu).2, hscalar, fun sign z hz hleft =>
    ⟨hisolation sign z hz (hready z.re hleft), hcollar sign z hz (hready z.re hleft)⟩⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
