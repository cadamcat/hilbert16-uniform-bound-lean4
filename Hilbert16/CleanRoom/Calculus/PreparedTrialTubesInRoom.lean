import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PreparedCleanupProbeAroundImage
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedClosedTrialRoom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.TerminalModels.StableRealField
/-! # Compact trial tubes in the selected earlier ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Fix one local branch neighbourhood before choosing the earlier
ordinary ambient. A fitted compact caller gives uniform real trial tubes
in that ambient beyond a common far threshold.
Source: `04-calculus.tex:46–77,663–694,839–869`. -/
theorem SheetGraph.exists_preparedTrialTubes_uniformNeighbourhood (G : SheetGraph X L weight) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Blueprint.complexify (Fin.append b u) ∈ U →
      let near := ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U)
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ room : OrdinaryRoom n b, closure room.larger ⊆ near →
      ∃ (δ T : ℝ), 0 < δ ∧ 0 ≤ T ∧ ∀ x : Space n, Blueprint.complexify x ∈ closure room.larger →
        ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
        closedBall (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) δ ⊆ U := by
  obtain ⟨κ, κ0, close⟩ := X.branch_near_limit G.room G.wide L
  refine ⟨κ, κ0, ?_⟩
  intro U opened centreIn
  let near := ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U)
  have atBase : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have openNear : IsOpen near :=
    isOpen_ball.inter (L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open opened)
  have contains : Blueprint.complexify b ∈ near := by
    refine ⟨mem_ball_self κ0, L.complex_contains, ?_⟩
    change L.complexInput (Blueprint.complexify b) ∈ U
    rwa [atBase]
  refine ⟨openNear, contains, fun room fits => ?_⟩
  let box := closure room.larger
  let image := L.complexInput '' box
  have domain : box ⊆ L.complexDomain := fun _ hz => (fits hz).2.1
  have compact : IsCompact image :=
    room.larger_compact_closure.image_of_continuousOn (L.complex_analytic.continuousOn.mono domain)
  have inside : image ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (fits hz).2.2
  obtain ⟨margin, positive, thick⟩ := compact.exists_cthickening_subset_open opened inside
  have half : 0 < margin / 2 := by positivity
  obtain ⟨T, T0, realClose⟩ := close (margin / 2) half
  refine ⟨margin / 2, T, half, T0, fun x hx p far source y hy => ?_⟩
  have xNear : ‖x - b‖ < κ := by
    have h := (fits hx).1
    rwa [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] at h
  obtain ⟨realDomain, error⟩ := realClose x xNear p far source
  apply thick
  refine Metric.mem_cthickening_of_dist_le y (L.complexInput (Blueprint.complexify x)) margin image
    (mem_image_of_mem L.complexInput hx) ?_
  have step : dist (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p))))
      (L.complexInput (Blueprint.complexify x)) < margin / 2 := by
    have reality : L.complexInput (Blueprint.complexify x) = Blueprint.complexify (L.realInput x) :=
      L.reality x realDomain
    rw [reality, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub]
    exact error
  exact (dist_triangle _ (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) _).trans
    (by linarith [mem_closedBall.mp hy])

/-- If the closed caller box maps under the limiting ordinary graph into
the selected earlier room, the actual real trial centres there have a
common positive tube lying in that room beyond one far threshold.
Source: `04-calculus.tex:46–77,663–694,839–869`. -/
theorem SheetGraph.exists_preparedTrialTubes_of_closedLimitImage (G : SheetGraph X L weight)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U)
    (centreIn : Blueprint.complexify (Fin.append b u) ∈ U) :
    ∃ κ : ℝ, 0 < κ ∧
      let near := ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U)
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ room : OrdinaryRoom n b, closure room.larger ⊆ near →
      ∃ (δ T : ℝ), 0 < δ ∧ 0 ≤ T ∧ ∀ x : Space n, Blueprint.complexify x ∈ closure room.larger →
        ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
        closedBall (Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p)))) δ ⊆ U := by
  obtain ⟨κ, κ0, select⟩ := G.exists_preparedTrialTubes_uniformNeighbourhood
  exact ⟨κ, κ0, select opened centreIn⟩

#print axioms SheetGraph.exists_preparedTrialTubes_uniformNeighbourhood
#print axioms SheetGraph.exists_preparedTrialTubes_of_closedLimitImage

/-- Real read centres on a compact caller lie inside the selected probe
at every ready trial column. The local branch neighbourhood is fixed
before choosing the probe.
Source: `04-calculus.tex:42–77,663–694,795–869`. -/
theorem SheetGraph.exists_prepared_readRoom_forProbe
    (G : SheetGraph X L weight) (σ : G.SheetRoom) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ probe : OrdinaryRoom (n + q) (Fin.append b u),
      let near := ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' probe.smaller)
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {U : Set (Space n)}, G.RoomFamily σ A → RoomBox σ R U → closure R.ordinary.larger ⊆ near →
        ∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re →
            BranchColumn W.chart G.room G.wide U (A.test i) z.re ∧
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
            Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈
                probe.smaller := by
  obtain ⟨κ, κ0, select⟩ := G.exists_preparedTrialTubes_uniformNeighbourhood
  refine ⟨κ, κ0, fun probe => ?_⟩
  obtain ⟨opened, germ, centres⟩ := select probe.smaller_open probe.contains_germ
  refine ⟨opened, germ, fun {R ι A U} fam fit sub => ?_⟩
  obtain ⟨δ, T, δ0, T0, realClose⟩ := centres R.ordinary sub
  obtain ⟨H₁, c₁, points⟩ := fam.exists_points fit
  obtain ⟨H₂, c₂, free⟩ :=
    controlledFamily_farFree_closed S.contextData.regime.flag_saturated A fam.tuned T0
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, c₁.append c₂, fun i sign j z usable high ready => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  let test := A.test i
  have cut := test.cut_lt_re_of_mem_room usable.1
  have ray := test.root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut
  have range := (test.room_ordinary_range ray).2
  rw [test.ordinary.real_agreement z.re (test.room_ordinary_range ray).1] at range
  have column := points H₁ 0 i sign j z usable high ready₁ ready₁ (by simpa using cut.le) range
  have far := free i z.re cut.le ready₂
  exact ⟨column.column, column.inside,
    realClose _ (subset_closure range) _ far column.column.source (mem_closedBall_self δ0.le)⟩

#print axioms SheetGraph.exists_prepared_readRoom_forProbe

/-- A compact caller in the limiting preimage of a convex ambient room
selects a fitted probe. The same local branch ball works for all such
choices. The ready read centres lie in the smaller part of the probe.
Source: `04-calculus.tex:42–77,663–694,795–869`. -/
theorem SheetGraph.exists_preparedProbe_aroundCaller (G : SheetGraph X L weight) (σ : G.SheetRoom) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {V : Set (ComplexSpace (n + q))}, IsOpen V → Convex ℝ V →
        ∀ {R : PacketRequest m n k b},
          closure R.ordinary.larger ⊆
            ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' V) →
          ∃ probe : OrdinaryRoom (n + q) (Fin.append b u),
            closure probe.larger ⊆ V ∧
            ∀ {ι : Type} {A : ControlledPacketTests F b R ι} {U : Set (Space n)},
              G.RoomFamily σ A → RoomBox σ R U →
              ∃ H : RateThreshold m, CommonFar A H ∧
                ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
                  H.Ready (A.test i).path z.re →
                  BranchColumn W.chart G.room G.wide U (A.test i) z.re ∧
                  packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
                  Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
                    (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller := by
  obtain ⟨κ, κ0, select⟩ := G.exists_prepared_readRoom_forProbe σ
  refine ⟨κ, κ0, ?_⟩
  intro V opened convex R fits
  let box := closure R.ordinary.larger
  let image := L.complexInput '' box
  have domain : box ⊆ L.complexDomain := fun _ hz => (fits hz).2.1
  have compact : IsCompact image :=
    R.ordinary.larger_compact_closure.image_of_continuousOn (L.complex_analytic.continuousOn.mono domain)
  have inside : image ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (fits hz).2.2
  have atBase : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have base : Blueprint.complexify (Fin.append b u) ∈ image := by
    rw [← atBase]
    exact mem_image_of_mem L.complexInput
      (subset_closure (R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ)))
  obtain ⟨probe, imageFit, closureFit⟩ :=
    JointGrowth.exists_cleanupProbeRoom_aroundCompactImage compact base opened convex inside
  obtain ⟨_, _, read⟩ := select probe
  exact ⟨probe, closureFit, fun fam room => read fam room
    (fun z hz => ⟨(fits hz).1, domain hz, imageFit (mem_image_of_mem L.complexInput hz)⟩)⟩

#print axioms SheetGraph.exists_preparedProbe_aroundCaller

end Hilbert16.CleanRoom
