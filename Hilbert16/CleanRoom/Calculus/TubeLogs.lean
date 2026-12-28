import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PulledFlagIdentity
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The solved logarithms of the first band in the tube

Along a vertical segment of the first band from the real ray, inside the tube where the solved determinations and the
solved logarithms are covered, the solved logarithms are the logarithms of the solved determination: the flag
identities of the chart fix them by the backgrounds and the free logarithms, and the free ones, equal at the real
point, differ by a continuous multiple of the period which vanishes there.
Source: `02-flags.tex:288–364`; `04-calculus.tex:90–122,223–241,905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Along a vertical segment of the first band inside the tube, from a real point where they agree, the solved
logarithms are the logarithms of the solved determination. -/
theorem tube_logs {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (sign : Bool) {t v : ℝ}
    (segment : ∀ v' ∈ uIcc 0 v, (t : ℂ) + Complex.I * (v' : ℂ) ∈ G.firstBandRoom T)
    (real : ∀ l, liftedTagValue (solvedLogarithms G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) (T.input (t : ℂ)) =
      (solvedDetermination G T sign S.context.firstBand).logarithm l (t : ℂ)) :
    ∀ l, liftedTagValue (solvedLogarithms G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand)
        (T.input ((t : ℂ) + Complex.I * (v : ℂ))) =
      (solvedDetermination G T sign S.context.firstBand).logarithm l ((t : ℂ) + Complex.I * (v : ℂ)) := by
  classical
  set τ := pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand with hτ
  set D := solvedDetermination G T sign S.context.firstBand with hD
  let line : ℝ → ℂ := fun v' => (t : ℂ) + Complex.I * (v' : ℂ)
  have lineCont : Continuous line := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have inRoom (v' : ℝ) (hv' : v' ∈ uIcc 0 v) := mem_iInter.mp (segment v' hv') sign
  have inSolved (v' : ℝ) (hv' : v' ∈ uIcc 0 v) : line v' ∈ D.domain := (inRoom v' hv').1
  have ordPath (v' : ℝ) (hv' : v' ∈ uIcc 0 v) : line v' ∈ T.ordinary.domain ∩ T.path.domain := by
    have h : line v' ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹'
        (⋂ l, liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l) τ) := (inRoom v' hv').1
    exact h.1
  have bgCov (v' : ℝ) (hv' : v' ∈ uIcc 0 v) (i : Fin m) :
      T.input (line v') ∈ liftedTagDomain (solvedBackgrounds G sign S.context.firstBand i) τ := by
    have h : line v' ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹'
        (⋂ l, liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l) τ) := (inRoom v' hv').1
    exact mem_iInter.mp h.2 i
  have logCov (v' : ℝ) (hv' : v' ∈ uIcc 0 v) (i : Fin m) :
      T.input (line v') ∈ liftedTagDomain (solvedLogarithms G sign S.context.firstBand i) τ := by
    have h : T.input (line v') ∈ ⋂ l, liftedTagDomain (solvedLogarithms G sign S.context.firstBand l) τ :=
      (inRoom v' hv').2.2
    exact mem_iInter.mp h i
  have flag (v' : ℝ) (hv' : v' ∈ uIcc 0 v) :=
    pulled_flag_identity W.chart (G.graph.atDepth sign S.context.firstBand.castSucc) G.graph.erase sign
      S.context.firstBand (τ := τ) (y := T.input (line v')) (logCov v' hv') (bgCov v' hv')
  have freeCoord (z : ℂ) (l : Fin k) : T.input z (Fin.natAdd n l) = Complex.exp (T.path.freeLog z l) := by
    simp only [PacketTest.input, Fin.append_right]
  have zero : (0 : ℝ) ∈ uIcc 0 v := left_mem_uIcc
  have lineZero : line 0 = (t : ℂ) := by simp [line]
  -- the free logarithms
  have freeEq (l : Fin k) : liftedTagValue (solvedLogarithms G sign S.context.firstBand (F.freeNode l)) τ
      (T.input (line v)) = T.path.freeLog (line v) l := by
    let g : ℝ → ℂ := fun v' => liftedTagValue (solvedLogarithms G sign S.context.firstBand (F.freeNode l)) τ
      (T.input (line v'))
    let f : ℝ → ℂ := fun v' => T.path.freeLog (line v') l
    have gCont : ContinuousOn g (uIcc 0 v) := by
      have inner : ContinuousOn (fun v' => T.input (line v')) (uIcc 0 v) :=
        (testInput_contDiffOn T).continuousOn.comp lineCont.continuousOn (fun v' hv' => ordPath v' hv')
      exact ((liftedTagValue_smooth _ _).continuousOn).comp inner (fun v' hv' => logCov v' hv' (F.freeNode l))
    have fCont : ContinuousOn f (uIcc 0 v) := fun v' hv' =>
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic _ (ordPath v' hv').2) l).continuousAt.comp
        lineCont.continuousAt).continuousWithinAt
    have one : ∀ v' ∈ uIcc 0 v, Complex.exp ((g - f) v') = 1 := by
      intro v' hv'
      rw [Pi.sub_apply, Complex.exp_sub]
      have h := (flag v' hv').1 l
      change Complex.exp (g v') = _ at h
      rw [h, freeCoord]
      exact div_self (Complex.exp_ne_zero _)
    have atZero : (g - f) 0 = 0 := by
      rw [Pi.sub_apply, sub_eq_zero]
      change liftedTagValue (solvedLogarithms G sign S.context.firstBand (F.freeNode l)) τ (T.input (line 0)) =
        T.path.freeLog (line 0) l
      rw [lineZero, real (F.freeNode l), D.free_identity _ (by rw [← lineZero]; exact inSolved 0 zero) l]
    have vanish := eq_zero_of_exp_eq_one isPreconnected_uIcc (gCont.sub fCont) one zero atZero v right_mem_uIcc
    rw [Pi.sub_apply, sub_eq_zero] at vanish
    exact vanish
  -- all logarithms
  have hv : v ∈ uIcc 0 v := right_mem_uIcc
  have all := logs_eq_of_recursion (F := F)
    (L := fun i => liftedTagValue (solvedLogarithms G sign S.context.firstBand i) τ (T.input (line v)))
    (L' := fun i => D.logarithm i (line v)) (B := fun i => D.background (line v) i)
    (fun l => (freeEq l).trans (D.free_identity _ (inSolved v hv) l).symm)
    (fun i hi => (flag v hv).2 i hi)
    (fun i hi => D.dependency_identity _ (inSolved v hv) i hi)
  exact fun l => congrFun all l

end SheetGraph

end Hilbert16.CleanRoom
