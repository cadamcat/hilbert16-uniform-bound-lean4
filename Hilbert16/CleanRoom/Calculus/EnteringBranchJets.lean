import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.SolvedReferenceColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The real branch jets for a second trial column

The derivative bound for the real graph curve is uniform on the ready
interval. It supplies the one extra derivative in the horizontal Taylor
remainder for the two-column strip.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,663–709,839–869,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff

variable {Tag T₀ T₁ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₀ : Space n₀} {u : Space q} {C₀ : PacketCore T₀ F n₀ b₀} {C₁ : PacketCore T₁ F n b}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The real graph curve through the carried ordinary reference is smooth
through order `d` and has a uniform bound of each coordinate's `d`th
derivative on all ready columns that fit the neighbourhood for that order. -/
theorem SheetGraph.entering_curve_jets (G : SheetGraph X L weight) (oneRoom : X.square.OneRoomReads)
    (anchors : PacketRegimeWitness C₀) (d : ℕ) (positive : 0 < d) :
    ∃ U : Set (Space n), IsOpen U ∧ b ∈ U ∧
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        2 ≤ R.jetOrder → d ≤ R.jetOrder → (∀ i, TunedFreeRules (A.test i).path) →
        FrameReferences C₁ A → ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧ 0 ≤ M ∧
          ∀ i (t : ℝ) (j : Fin (n + q)), (A.test i).geometry.commonStart < t → H.Ready (A.test i).path t →
            (A.test i).ordinary.real_reference t ∈ U →
            ContDiffAt ℝ (d : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
            ‖realJet d (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ M := by
  obtain ⟨U, openU, memU, _, K, K1, estimates⟩ := G.wideCurveJets_oneRoom oneRoom anchors d
  refine ⟨U, openU, memU, fun {R ι} A two jet tuned references => ?_⟩
  obtain ⟨H, common, estimates⟩ := estimates A two tuned
  let bound := (d.factorial : ℝ) * max (‖u‖ + G.room.problem.radius)
    (((n + k + 1 : ℕ) : ℝ) ^ d * (max 1 A.commonBound ^ d * max K 1))
  have bound0 : 0 ≤ bound := by
    have nonnegative : 0 ≤ ‖u‖ + G.room.problem.radius :=
      add_nonneg (norm_nonneg _) G.room.problem.radius_positive.le
    exact mul_nonneg (Nat.cast_nonneg _) (nonnegative.trans (le_max_left _ _))
  refine ⟨H, max A.commonBound bound, common, bound0.trans (le_max_right _ _), fun i t j past ready inside => ?_⟩
  let T := A.test i
  let x := T.ordinary.real_reference
  let y := fun s => G.wide.value (packetRealSourcePath T s)
  have cut : T.workingAnchor - R.backstep < t := T.geometry_backstep.symm.trans_lt past
  have ref := references.realCurveAt A jet i t past
  have refJets := ref.jets d (Nat.succ_le_of_lt positive) le_rfl
  obtain ⟨source, graphJets⟩ := estimates A.commonBound i x t cut ready inside ref.smooth ref.jets
  have smoothPath := realTestPath_analyticAt_backstep T C₁.firstBand C₁.firstBand_zero cut
  have graphSmooth : ContDiffAt ℝ (d : ℕ) y t :=
    ((G.wide.analytic _ source).comp smoothPath).contDiffAt
  have smooth : ContDiffAt ℝ (d : ℕ) (compositeOldReference T G.wide.value) t :=
    contDiffAt_spaceAppend ref.smooth graphSmooth
  refine ⟨(contDiffAt_pi.mp smooth) j, ?_⟩
  have graphBound : ‖iteratedDeriv d y t‖ ≤ bound := graphJets d le_rfl
  have commonBound := norm_iteratedDeriv_spaceAppend_le ref.smooth graphSmooth
    (bound0.trans (le_max_right A.commonBound bound))
    (refJets.trans (le_max_left A.commonBound bound)) (graphBound.trans (le_max_right A.commonBound bound))
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, ← iteratedDeriv_coordinate smooth]
  exact (norm_le_pi_norm _ j).trans commonBound

#print axioms SheetGraph.entering_curve_jets

end Hilbert16.CleanRoom
