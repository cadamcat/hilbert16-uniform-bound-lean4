import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.FixedWindowEquationBranchReads
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchReadPlan
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Branch point readings at every order on one room

Only the common equation and side neighborhoods enter the choice
of interpolation radius. Each finite reading then supplies its own
lead, step and reserve.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:46–77,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight w p outer : ℝ}

def CommonBranchServices (G : SheetGraph X L weight) (w p outer : ℝ) : Prop :=
  ∃ (cap : Fin m → ℝ) (U : Set (ComplexSpace (n + q))), (∀ j, 0 < cap j) ∧ IsOpen U ∧
    Blueprint.complexify (Fin.append b u) ∈ U ∧
    ∀ words, ∃ (span step : ℝ) (jetsR jetsI : ℕ), 0 < span ∧ 0 ≤ step ∧
      ∀ back : ℝ, ∃ Q : PacketRequest m (n + q) k (Fin.append b u),
        back < Q.backstep ∧ (∀ j, j ∈ Q.retainedJoins ∧ cap j ≤ Q.maximumJoinEpsilon j) ∧
        (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ words → word ∈ Q.derivatives) ∧
        ∃ service : PreparedWindowBranchServices (S := S) (W := W) G.old G.order G.power w p outer span step Q,
          U ⊆ service.equationRoom ∧ service.equationJets ≤ jetsR ∧
          U ⊆ service.sideRoom ∧ service.sideJets ≤ jetsI

theorem commonBranchWindows (G : SheetGraph X L weight) (services : G.CommonBranchServices w p outer) :
    G.CommonBranchWindows w p outer := by
  obtain ⟨cap, U, cap0, opened, centre, plans⟩ := services
  obtain ⟨V, openV, inV, atClass⟩ :=
    exists_preparedWindowBranchReadForClass_withReference (mark := G.old) (power := G.power)
      (weight₀ := w) (power₀ := p) (outer := outer) X S.contextData.regime G.room G.wide
      (le_refl G.order) opened centre opened centre
  refine ⟨cap, V, cap0, openV, inV, fun words => ?_⟩
  obtain ⟨span, step, jetsR, jetsI, span0, step0, schedule⟩ := plans words
  let reserve := span + step + 2
  have enough : span + step + 1 < reserve := by dsimp [reserve]; linarith
  obtain ⟨jets, read⟩ := atClass jetsR jetsI span0 step0 enough
  refine ⟨reserve, jets, by unfold reserve; positivity, fun cut => ?_⟩
  obtain ⟨Q, back, angles, derivatives, D, eqRoom, eqJets, sideRoom, sideJets⟩ := schedule (cut + reserve)
  refine ⟨Q, back, angles, derivatives, ?_⟩
  have equations : JointWindowBandReadsIn W.chart G.old G.order G.power (fun c => S.tuple.core c) Q
      D.equationSide D.equationBack D.equationJoins jetsR U D.equationLead := by
    intro n₁ b₁ R ι A sides joins jet taylor short angular tuned explicit inner less powers area trials sub
    exact D.equationReads A sides joins (eqJets.trans jet) (eqJets.trans taylor) short angular tuned explicit
      inner less powers trials (sub.trans eqRoom)
  have inside : WindowInsideSideIn W.chart G.old G.order G.power w p outer Q.maximumJoinEpsilon
      D.sideWeight D.sideLead jetsI D.sideBackstep U := by
    intro n₁ b₁ R ι A sides joins jet taylor short angular explicit inner less powers area trials sub
    exact D.sideReads A sides joins (sideJets.trans jet) (sideJets.trans taylor) short angular explicit
      inner less powers trials (sub.trans sideRoom)
  exact read Q equations D.equationAngles inside D.sideFits D.equationBackFits D.sideLeadFits D.equationSpan D.sideSpan

#print axioms commonBranchWindows

end Hilbert16.CleanRoom.SheetGraph
