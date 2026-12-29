import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.OverlayBackgroundFit
import Hilbert16.PacketCalculus.CertifiedBackground
/-! # Overlay anchor production of tuples with prepared evaluations -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Transport `UniformAnchorGeometry` along `IndependentAnchorTests.ofOverlayEvaluationMap`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.ofOverlayEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {S O : PacketRequest m n k b}
    {targets : PacketTargets Q (S.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : PreparedPacketEvaluationMap C Q)
    (hMO : (M.prepare S).Refines O)
    {I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions}
    (G : UniformAnchorGeometry I)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    UniformAnchorGeometry (I.ofOverlayEvaluationMap P M hMO hM) :=
  G.ofSameGeometry (fun q => (I.family.test q).weaken_commonStart_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)).2.2.2.2.2.2.2.2.2.2.1

end Hilbert16.Blueprint
