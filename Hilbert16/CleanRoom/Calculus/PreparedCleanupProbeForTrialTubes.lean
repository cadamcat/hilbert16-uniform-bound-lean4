import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PreparedCleanupProbeAroundImage
import Hilbert16.CleanRoom.Calculus.PreparedTrialTubesInRoom
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.TerminalModels.StableRealField
/-! # The fitted cleanup probe of a closed caller box -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The compact limiting image of a prescribed set of ordinary inputs
determines an earlier cleanup probe. Its smaller part contains the
uniform branch trial tubes for those inputs beyond a fixed threshold.
Source: `04-calculus.tex:46–77,663–694,839–869`. -/
theorem SheetGraph.preparedCleanupProbe_onPreimage (G : SheetGraph X L weight) :
    ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧
      ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Convex ℝ U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U) ⊆ near ∧
      ∀ K : Set (ComplexSpace n), IsCompact K → K ⊆ near →
      ∃ (probe : OrdinaryRoom (n + q) (Fin.append b u)) (δ T : ℝ),
        closure probe.larger ⊆ U ∧ 0 < δ ∧ 0 ≤ T ∧
        ∀ x : Space n, Blueprint.complexify x ∈ K →
          ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
            closedBall (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) δ ⊆ probe.smaller := by
  obtain ⟨κ, κ0, close⟩ := X.branch_near_limit G.room G.wide L
  refine ⟨ball (Blueprint.complexify b) κ, isOpen_ball, mem_ball_self κ0, ?_⟩
  intro U opened convex centreIn
  let near := ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U)
  have atBase : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have openNear : IsOpen near :=
    isOpen_ball.inter (L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open opened)
  have germ : Blueprint.complexify b ∈ near := by
    refine ⟨mem_ball_self κ0, L.complex_contains, ?_⟩
    change L.complexInput (Blueprint.complexify b) ∈ U
    rwa [atBase]
  refine ⟨near, openNear, germ, Subset.rfl, fun K compactK fits => ?_⟩
  let box := insert (Blueprint.complexify b) K
  have inNear : box ⊆ near := insert_subset_iff.mpr ⟨germ, fits⟩
  let image := L.complexInput '' box
  have domain : box ⊆ L.complexDomain := fun _ hz => (inNear hz).2.1
  have compact : IsCompact image :=
    (compactK.insert (Blueprint.complexify b)).image_of_continuousOn (L.complex_analytic.continuousOn.mono domain)
  have inside : image ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (inNear hz).2.2
  have base : Blueprint.complexify (Fin.append b u) ∈ image := by
    rw [← atBase]
    exact mem_image_of_mem L.complexInput
      (mem_insert _ _)
  obtain ⟨probe, imageFit, closureFit⟩ :=
    JointGrowth.exists_cleanupProbeRoom_aroundCompactImage compact base opened convex inside
  obtain ⟨margin, positive, thick⟩ :=
    compact.exists_cthickening_subset_open probe.smaller_open imageFit
  have half : 0 < margin / 2 := by positivity
  obtain ⟨T, T0, realClose⟩ := close (margin / 2) half
  refine ⟨probe, margin / 2, T, closureFit, half, T0, fun x hx p far source y hy => ?_⟩
  have xNear : ‖x - b‖ < κ := by
    have h := (fits hx).1
    rwa [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] at h
  obtain ⟨realDomain, error⟩ := realClose x xNear p far source
  apply thick
  refine Metric.mem_cthickening_of_dist_le y (L.complexInput (Blueprint.complexify x)) margin image
    (mem_image_of_mem L.complexInput (mem_insert_of_mem _ hx)) ?_
  have step : dist (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p))))
      (L.complexInput (Blueprint.complexify x)) < margin / 2 := by
    have reality : L.complexInput (Blueprint.complexify x) = Blueprint.complexify (L.realInput x) :=
      L.reality x realDomain
    rw [reality, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub]
    exact error
  exact (dist_triangle _ (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) _).trans
    (by linarith [mem_closedBall.mp hy])

theorem SheetGraph.exists_preparedCleanupProbe_forCompact (G : SheetGraph X L weight)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (convex : Convex ℝ U)
    (centreIn : Blueprint.complexify (Fin.append b u) ∈ U) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ K : Set (ComplexSpace n), IsCompact K → K ⊆ near →
      ∃ (probe : OrdinaryRoom (n + q) (Fin.append b u)) (δ T : ℝ),
        closure probe.larger ⊆ U ∧ 0 < δ ∧ 0 ≤ T ∧
        ∀ x : Space n, Blueprint.complexify x ∈ K →
          ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
            closedBall (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) δ ⊆ probe.smaller := by
  obtain ⟨_, _, _, read⟩ := G.preparedCleanupProbe_onPreimage
  obtain ⟨near, op, mem, _, pay⟩ := read opened convex centreIn
  exact ⟨near, op, mem, pay⟩

/-- The compact limiting image of a caller box in the earlier ambient
determines one ordinary cleanup probe. Its smaller part contains the
uniform branch trial tubes for that entire box beyond a fixed threshold.
Source: `04-calculus.tex:46–77,663–694,839–869`. -/
theorem SheetGraph.exists_preparedCleanupProbe_forClosedBox (G : SheetGraph X L weight)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (convex : Convex ℝ U)
    (centreIn : Blueprint.complexify (Fin.append b u) ∈ U) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ caller : OrdinaryRoom n b, closure caller.larger ⊆ near →
      ∃ (probe : OrdinaryRoom (n + q) (Fin.append b u)) (δ T : ℝ),
        closure probe.larger ⊆ U ∧ 0 < δ ∧ 0 ≤ T ∧
        ∀ x : Space n, Blueprint.complexify x ∈ closure caller.larger →
          ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
            closedBall (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) δ ⊆ probe.smaller := by
  obtain ⟨near, openNear, germ, select⟩ := G.exists_preparedCleanupProbe_forCompact opened convex centreIn
  exact ⟨near, openNear, germ, fun caller fits => select _ caller.larger_compact_closure fits⟩

#print axioms SheetGraph.preparedCleanupProbe_onPreimage
#print axioms SheetGraph.exists_preparedCleanupProbe_forCompact
#print axioms SheetGraph.exists_preparedCleanupProbe_forClosedBox

end Hilbert16.CleanRoom
