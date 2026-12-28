import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedCleanupProbeAroundImage
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The compact ordinary image of the caller of a solved list

The eightfold margin on the earlier ordinary room contains the closed
convex hull of the limiting image. The other domains only need to
contain that hull. In particular no new ball has to be chosen inside
the earlier working room after the caller has been fixed.
Source: `04-calculus.tex:46–77,663–694,795–869,1077–1087`. -/

set_option autoImplicit false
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

/-- A single probe for all the old ordinary and cleanup domains
covering the specified limiting image. -/
theorem GraphBoxFits.probe (fit : GraphBoxFits Gx R O)
    {ambient : Set (ComplexSpace (n + q))} (opened : IsOpen ambient)
    (covers : closure (convexHull ℝ (L.complexInput '' closure R.ordinary.larger)) ⊆ ambient) :
    ∃ probe : OrdinaryRoom (n + q) (Fin.append b u),
      L.complexInput '' closure R.ordinary.larger ⊆ probe.smaller ∧
        closure probe.larger ⊆ O.ordinary.larger ∩ ambient := by
  have domain := fit.preimage.trans inter_subset_left
  have compact := R.ordinary.larger_compact_closure.image_of_continuousOn
    (L.complex_analytic.continuousOn.mono domain)
  have base : Blueprint.complexify (Fin.append b u) ∈ L.complexInput '' closure R.ordinary.larger := by
    refine ⟨Blueprint.complexify b, subset_closure (R.ordinary.closure_inside
      (subset_closure R.ordinary.contains_germ)), ?_⟩
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  exact (cleanupProbeRoom_exists_iff_closedConvexHull_subset compact base
    (O.ordinary.larger_open.inter opened)).mpr (subset_inter fit.hull covers)

#print axioms GraphBoxFits.preimage
#print axioms GraphBoxFits.hull
#print axioms GraphBoxFits.probe

end Hilbert16.CleanRoom.Series
