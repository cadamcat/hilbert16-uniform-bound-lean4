import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.PreparedCleanupProbeAroundImage
/-! # The compact ordinary image of the caller of a solved list

The eightfold margin on the earlier ordinary room contains the closed
convex hull of the limiting image. The other domains only need to
contain that hull. In particular no new ball has to be chosen inside
the earlier working room after the caller has been fixed.
Source: `04-calculus.tex:46–77,663–694,795–869,1077–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {Xw : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {Gx : SheetGraph Xw L weight}
  {R : PacketRequest m n k b} {O : PacketRequest m (n + q) k (Fin.append b u)}

/-- The actual old trial contains the closed ball of radius eight
times the radius of the ordinary graph image. -/
def GraphBoxFits (Gx : SheetGraph Xw L weight) (R : PacketRequest m n k b) (O : PacketRequest m (n + q) k (Fin.append b u)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ closedBall (germPoint b u) (8 * r) ⊆ O.ordinary.larger ∧
    ∀ z ∈ closure R.ordinary.larger, z ∈ Gx.graph.ordinary.complexDomain ∧
      Gx.graph.ordinary.complexInput z ∈ ball (germPoint b u) r

theorem GraphBoxFits.preimage (fit : GraphBoxFits Gx R O) :
    closure R.ordinary.larger ⊆ L.complexDomain ∩ L.complexInput ⁻¹' O.ordinary.larger := by
  obtain ⟨r, pos, ball, image⟩ := fit
  exact fun z hz => ⟨(image z hz).1, ball (ball_subset_closedBall
    ((ball_subset_ball (show r ≤ 8 * r by linarith)) (image z hz).2))⟩

theorem GraphBoxFits.hull (fit : GraphBoxFits Gx R O) :
    closure (convexHull ℝ (L.complexInput '' closure R.ordinary.larger)) ⊆ O.ordinary.larger := by
  obtain ⟨r, pos, ball, image⟩ := fit
  refine (closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) isClosed_closedBall).trans ball
  rintro _ ⟨z, hz, rfl⟩
  exact ball_subset_closedBall (ball_subset_ball (show r ≤ 8 * r by linarith) (image z hz).2)

end Hilbert16.CleanRoom.Series
