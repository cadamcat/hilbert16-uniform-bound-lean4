import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

namespace WindowSheetService

/-- The served test of a trial through an input over which a sheet has the determination of the new test has the logarithms of the new
test at the point. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,95–109,223–241`. -/
theorem same_logarithms_at_trial (X : WindowSheetService G V mark branch J ρ O A N) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {K : PacketCore G.Lift F n b} {a : X.Index} (seed : PacketFlagEvaluation K (A.test (X.member a)))
    (logs : ∀ sign j l, K.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))
    (germ : ∀ l, SameGermAt (K.logarithm (X.trials.sign a) (X.trials.band a) l) (seed.lift (X.trials.sign a) (X.trials.band a))
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input (X.trials.point a)))
    (s : VectorRepresentativeAt (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc)
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input (X.trials.point a)))
    (input : (X.serving.actual.test a).input (X.trials.point a) =
      (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input (X.trials.point a)))
    (l : Fin m) : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l (X.trials.point a) =
      ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l (X.trials.point a) := by
  have on := fun s => logarithm_on_sheet_at seed logs (X.trials.usable a).1 l (germ l) s
  rw [erased] at on
  obtain ⟨f, value⟩ := on s
  have inside := (X.serving.usable a).1
  obtain ⟨r⟩ := exists_representative ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l) inside
  have value' := (evaluation_jet ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l) inside r []).symm.trans
    ((X.serving.seed a).logarithm_identity (X.trials.sign a) (X.trials.band a) l (X.trials.point a) inside)
  have lift : ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l).lift =
      V.mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a) := by
    rw [(X.serving.seed a).logarithm_lift, X.serving.lifts a]
    rfl
  rw [← value, ← value']
  revert r
  rw [lift, input]
  have chart : V.chart.logarithm = S.context.logarithm := V.logarithm
  generalize V.chart.logarithm = log at chart
  subst chart
  exact fun r _ => (S.context.logarithm (X.trials.sign a) (X.trials.band a) l).overlap r.representative f.representative
    (r.same_lift.trans f.same_lift.symm) ⟨r.contains, f.contains⟩

#print axioms same_logarithms_at_trial

end WindowSheetService

end Hilbert16.CleanRoom.Series
