import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledPlainGaps
import Hilbert16.CleanRoom.Calculus.ScheduledPlainWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWordProbes
import Hilbert16.CleanRoom.Calculus.ScheduledWordWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # Analytic word probes with fixed angles and ordinary room

One zero-prefix probe for the largest requested word length serves
all the shorter words at their original marks. No transition budget
enters the choice of its controls.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

set_option maxHeartbeats 3200000 in
theorem commonWordProbes (H : RegularOperation A B) {p : ℝ} (low : 2 < p) (high : p < V.power)
    (plain : CommonPlainWindows A.core V)
    {seq : FlagSequence F} (sat : Saturated seq) (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e)) :
    ∃ zone cap, ∀ N, WordProbesAt H (V.atPower p low high.le) N zone cap := by
  obtain ⟨room, cap, opened, centre, pos, through⟩ := plain
  let ambient := {z : ComplexSpace n | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}
  have openReal : IsOpen ambient :=
    V.chart.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have inReal : Blueprint.complexify b ∈ ambient := by
    simpa [ambient, Blueprint.complexify] using V.chart.ordinary_contains
  let zone := (room ∩ ambient) ∩ ball (Blueprint.complexify b) (admissionRadius H)
  refine ⟨zone, cap, fun N => ?_⟩
  obtain ⟨step, lead, jets, step0, lead0, select⟩ := through N
  let span := lead + 1
  let reserve := span + step + 2
  have span0 : 0 < span := by unfold span; positivity
  have reserve0 : 0 ≤ reserve := by unfold reserve; positivity
  refine ⟨max jets (V.order + 2), reserve, reserve0, (opened.inter openReal).inter isOpen_ball,
    ⟨⟨centre, inReal⟩, mem_ball_self (admissionRadius_pos H)⟩, pos, ?_⟩
  intro O Q length held jet taylor
  obtain ⟨R, side, late, words, serve⟩ := select (O.backstep + reserve)
  let W := settledControls O side cap pos
  have advance := settledContour_later O side cap pos
  have small (j : Fin m) : W.maximumJoinEpsilon j ≤ cap j := by
    by_cases hj : j ∈ O.retainedJoins
    · exact ((refines_iff.mp advance.1).1.angle j).trans (held j hj)
    · exact capAngles_free (O.raiseSideWeight side) _ pos hj
  refine ⟨W, capAngles_before _ _ _ _, advance, rfl, ?_⟩
  intro L ctrl back inside ι fam _ angular carried P E₀ Em _ aligned _
  refine ⟨?_, fun _ ht => (List.not_mem_nil ht).elim⟩
  let Q' := wordInventory Q
  have memberAngular : (memberFamily H fam Q').InAngularRooms :=
    angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
  have memberCarried : (V.atPower p low high.le).carrier.Carries (memberFamily H fam Q') :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have total := ((refines_iff.mp advance.1).1).trans ctrl
  exact literalZeroWindow (V := V.atPower p low high.le) (O := memberDemand H L Q') (reserve0 := reserve0) H high serve sat
    (fun e => ReadsAtMarks.atPower low high.le (reads e)) span0 step0 (lt_add_one _)
    (by unfold reserve; linarith) (Q.derivatives.sup List.length) (fun w h => words w (h.trans length))
    opened (inside.trans inter_subset_left) ((subset_closure.trans (inside.trans inter_subset_right)).trans
      ball_subset_closedBall) (((le_max_right _ _).trans taylor).trans total.taylor)
    ((le_max_right _ _).trans ctrl.side) (fun j => (ctrl.angle j).trans (small j))
    (((le_max_left _ _).trans jet).trans total.jet) (((le_max_left _ _).trans taylor).trans total.taylor)
    ((add_le_add_left back reserve).trans_lt late) (memberFamily H fam Q') memberAngular memberCarried
    (P.withItems _) E₀ Em aligned

#print axioms commonWordProbes

end Hilbert16.CleanRoom.PositiveAnalytic
