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
/-! # The real branch lies in the ordinary trial room

A smaller real neighbourhood of the germ and a far free
region put the wide real branch into the central part of
the ordinary interpolation room.
Source: `04-calculus.tex:34–77,540–605,675–687,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The real column and the exact real branch input of every far
target fit one smaller ordinary room. -/
theorem SheetGraph.exists_prepared_readRoom (G : SheetGraph X L weight) (σ : G.SheetRoom)
    {radius : ℝ} (radius0 : 0 < radius) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
        {U : Set (Space n)}, G.RoomFamily σ A → RoomBox σ R U → R.ordinary.larger ⊆ near →
        ∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
            BranchColumn W.chart G.room G.wide U (A.test i) z.re ∧
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
            Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3) := by
  obtain ⟨κ, κ0, close⟩ := X.branch_near_limit G.room G.wide L
  have sixth : 0 < radius / 6 := by positivity
  obtain ⟨T, T0, realClose⟩ := close (radius / 6) sixth
  obtain ⟨h, h0, limitClose⟩ := Metric.continuousAt_iff.mp L.real_analytic.continuousAt _ sixth
  let near := ball (Blueprint.complexify b) (min κ h)
  refine ⟨near, isOpen_ball, mem_ball_self (lt_min κ0 h0), fun {R ι A U} fam fit sub => ?_⟩
  obtain ⟨H₁, c₁, points⟩ := fam.exists_points fit
  obtain ⟨H₂, c₂, free⟩ := controlledFamily_farFree_closed S.contextData.regime.flag_saturated A fam.tuned T0
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, c₁.append c₂, fun i sign j z usable high ready => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  let test := A.test i
  let x := test.ordinary.real_reference z.re
  have cut := test.cut_lt_re_of_mem_room usable.1
  have ray := test.root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut
  have range := (test.room_ordinary_range ray).2
  rw [test.ordinary.real_agreement z.re (test.room_ordinary_range ray).1] at range
  have inNear := sub range
  have normX : ‖x - b‖ < min κ h := by
    change Blueprint.complexify x ∈ ball (Blueprint.complexify b) (min κ h) at inNear
    rwa [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] at inNear
  have col := points H₁ 0 i sign j z usable high ready₁ ready₁ (by simpa using cut.le) range
  let y := pathFreePoint test.path z.re
  have far := free i z.re cut.le ready₂
  have eq : packetRealSourcePath test z.re = Fin.append x y := by
    rfl
  have wideSource : Fin.append x y ∈ G.room.problem.sourceDomain := eq ▸ col.column.source
  obtain ⟨_, value⟩ := realClose x (normX.trans_le (min_le_left _ _)) y far wideSource
  have limit : ‖L.realInput x - Fin.append b u‖ < radius / 6 := by
    rw [← L.real_base, ← dist_eq_norm]
    exact limitClose (by rw [dist_eq_norm]; exact normX.trans_le (min_le_right _ _))
  refine ⟨col.column, col.inside, ?_⟩
  rw [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub, eq]
  have tri := dist_triangle (Fin.append x (G.wide.value (Fin.append x y))) (L.realInput x) (Fin.append b u)
  simp only [dist_eq_norm] at tri
  exact tri.trans_lt (by linarith)

#print axioms SheetGraph.exists_prepared_readRoom

end Hilbert16.CleanRoom
