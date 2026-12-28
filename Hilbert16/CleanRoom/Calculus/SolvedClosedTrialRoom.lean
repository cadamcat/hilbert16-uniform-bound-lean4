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
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.TerminalModels.StableRealField
/-! # Real trial centres over a compact fitted ordinary box -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Fit the real trial centres to a fixed radius using the compact image
of the selected ordinary box under the limiting ordinary graph.
The far free threshold is common to all targets from that box.
Source: `04-calculus.tex:46–77,663–694,839–855`. -/
theorem SheetGraph.exists_preparedTrialCentres_of_closedLimitImage (G : SheetGraph X L weight)
    {radius : ℝ} (radius0 : 0 < radius) :
    ∃ κ : ℝ, 0 < κ ∧
      let near := ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3))
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧ ∀ room : OrdinaryRoom n b, closure room.larger ⊆ near →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ x : Space n, Blueprint.complexify x ∈ closure room.larger →
        ∀ p ∈ farFree F T, Fin.append x p ∈ G.room.problem.sourceDomain →
          Blueprint.complexify (Fin.append x (G.wide.value (Fin.append x p))) ∈
            ball (Blueprint.complexify (Fin.append b u)) (radius / 3) := by
  obtain ⟨κ, κ0, close⟩ := X.branch_near_limit G.room G.wide L
  let centre := Blueprint.complexify (Fin.append b u)
  have opened : IsOpen (L.complexDomain ∩ L.complexInput ⁻¹' ball centre (radius / 3)) :=
    L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball
  have atBase : L.complexInput (Blueprint.complexify b) = centre := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have germFit : L.complexInput (Blueprint.complexify b) ∈ ball centre (radius / 3) := by
    rw [atBase]
    exact mem_ball_self (by positivity)
  refine ⟨κ, κ0, isOpen_ball.inter opened, ⟨mem_ball_self κ0, L.complex_contains, germFit⟩, fun room fits => ?_⟩
  let box := closure room.larger
  have centreIn : Blueprint.complexify b ∈ box :=
    subset_closure (room.closure_inside (subset_closure room.contains_germ))
  have domain : box ⊆ L.complexDomain := fun _ hz => (fits hz).2.1
  have continuousInput : ContinuousOn L.complexInput box := L.complex_analytic.continuousOn.mono domain
  have continuousDistance : ContinuousOn (fun z => dist (L.complexInput z) centre) box :=
    (continuous_id.dist continuous_const).comp_continuousOn continuousInput
  obtain ⟨z, hz, maximal⟩ := room.larger_compact_closure.exists_isMaxOn
    ⟨Blueprint.complexify b, centreIn⟩ continuousDistance
  have limitFit : dist (L.complexInput z) centre < radius / 3 :=
    mem_ball.mp (fits hz).2.2
  obtain ⟨T, T0, realClose⟩ := close (radius / 3 - dist (L.complexInput z) centre)
    (sub_pos.mpr limitFit)
  refine ⟨T, T0, fun x hx p far source => ?_⟩
  have xNear : ‖x - b‖ < κ := by
    have h := (fits hx).1
    rwa [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] at h
  obtain ⟨realDomain, error⟩ := realClose x xNear p far source
  have limitBound : dist (L.complexInput (Blueprint.complexify x)) centre ≤ dist (L.complexInput z) centre :=
    maximal hx
  have limitBound' : ‖L.realInput x - Fin.append b u‖ ≤ dist (L.complexInput z) centre := by
    have reality : L.complexInput (Blueprint.complexify x) = Blueprint.complexify (L.realInput x) :=
      L.reality x realDomain
    rw [reality] at limitBound
    simpa only [centre, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] using limitBound
  rw [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub]
  have triangle := dist_triangle (Fin.append x (G.wide.value (Fin.append x p)))
    (L.realInput x) (Fin.append b u)
  simp only [dist_eq_norm] at triangle
  linarith

#print axioms SheetGraph.exists_preparedTrialCentres_of_closedLimitImage

/-- At the far columns, the real trial centres of a fitted caller lie
in the target ball. The fitting neighbourhood is the limiting graph
preimage of that ball intersected with the local branch neighbourhood.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem SheetGraph.exists_prepared_readRoom_atLimitPreimage
    (G : SheetGraph X L weight) (σ : G.SheetRoom) {radius : ℝ} (radius0 : 0 < radius) :
    ∃ κ : ℝ, 0 < κ ∧
      let near := ball (Blueprint.complexify b) κ ∩
        (L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) (radius / 3))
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
                ball (Blueprint.complexify (Fin.append b u)) (radius / 3) := by
  obtain ⟨κ, κ0, opened, germ, centres⟩ := G.exists_preparedTrialCentres_of_closedLimitImage radius0
  refine ⟨κ, κ0, opened, germ, fun {R ι A U} fam fit sub => ?_⟩
  obtain ⟨T, T0, realClose⟩ := centres R.ordinary sub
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
  exact ⟨column.column, column.inside, realClose _ (subset_closure range) _ far column.column.source⟩

/-- Read the real columns on the same closed ordinary box used to select
the interpolation radius. Each target keeps its source on the wide branch.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem SheetGraph.exists_prepared_readRoom_of_closedLimitImage
    (G : SheetGraph X L weight) (σ : G.SheetRoom) {radius : ℝ} (radius0 : 0 < radius) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {U : Set (Space n)}, G.RoomFamily σ A → RoomBox σ R U → closure R.ordinary.larger ⊆ near →
        ∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re →
            BranchColumn W.chart G.room G.wide U (A.test i) z.re ∧
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
            Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈
                ball (Blueprint.complexify (Fin.append b u)) (radius / 3) := by
  obtain ⟨κ, _, opened, germ, read⟩ := G.exists_prepared_readRoom_atLimitPreimage σ radius0
  exact ⟨_, opened, germ, read⟩

#print axioms SheetGraph.exists_prepared_readRoom_atLimitPreimage
#print axioms SheetGraph.exists_prepared_readRoom_of_closedLimitImage

end Hilbert16.CleanRoom
