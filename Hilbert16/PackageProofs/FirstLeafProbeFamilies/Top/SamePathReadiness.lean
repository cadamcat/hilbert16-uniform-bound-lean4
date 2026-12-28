import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
/-!
# Numerical readiness on the same packet path

All rate comparisons use the retained reference logarithms and path anchor.
Source: 03-separation.tex:91–112,1211–1287,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Same-path tests evaluate every numerical rate expression identically. -/
theorem probe_same_path_rate_expression {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (same : SamePacketPath T U) :
    ∀ e : RateExpression m, ∀ u, e.eval T.path u = e.eval U.path u := by
  intro e
  induction e with
  | constant c => intro u; rfl
  | logarithm j => intro u; simp only [RateExpression.eval]; rw [same.2.1]
  | scale j => intro u; simp only [RateExpression.eval, FreePath.scale]; rw [same.2.1]
  | speed j => intro u; simp only [RateExpression.eval, FreePath.rate]; rw [same.2.1]
  | sinceAnchor => intro u; simp only [RateExpression.eval]; rw [same.2.2.2.2.1]
  | add a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | mul a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | inv a ha => intro u; simp only [RateExpression.eval, ha u]
  | exp a ha => intro u; simp only [RateExpression.eval, ha u]
  | log a ha => intro u; simp only [RateExpression.eval, ha u]

/-- A numerical threshold is ready on either reading of the same path. -/
theorem probe_same_path_ready {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (same : SamePacketPath T U)
    (H : RateThreshold m) (u : ℝ) : H.Ready T.path u ↔ H.Ready U.path u := by
  constructor
  · intro hr e he
    rw [← probe_same_path_rate_expression same e.1 u]
    exact hr e he
  · intro hr e he
    rw [probe_same_path_rate_expression same e.1 u]
    exact hr e he

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
