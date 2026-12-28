import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PreciseWindowWorkingWordFrames
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.WindowWorkingFirstLabel
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafRootRooms
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The selected decay of any first-negative coefficient

The last coordinate of the negative label is an earlier child of an
explicit exponent. The selected scalar family of that exponent gives
the bound on its owning fringe, with the original mark.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:34–77,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup
open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The finite list calculation may read a negative child at any
budgeted cut of an earlier negative prefix. -/
theorem PreciseWindowWorkingWordFrame.exists_negativeLabelValues (P : PreciseWindowWorkingWordFrame C growth)
    (positive : C.tree.array.IsPositive)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (sign : Bool) (p : Fin m) (hp : p.val+1 < m) (α : Space (p.val+1))
    (reachable : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (negative : FirstNegative α) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFrom P.chart.mark U jets side ceil
        lead angle weight P.chart.power decay sign p α P.chart.carrier := by
  obtain ⟨ν, neg, prefixEq, hlt⟩ := exists_exponent_of_firstNegative_label (p := p) negative
  have reached : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt)
      (Fin.snoc (Fin.init α) (α (Fin.last p.val))) := by
    rw [Fin.snoc_init_self]
    exact reachable
  have child := ((reachableRawPrefix_snoc_iff C.tree sign p (Fin.init α) (α (Fin.last p.val)) _).mp reached).2
  have earlier : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
    refine ⟨?_,hlt⟩
    rw [prefixEq]
    cases hs : sign
    · exact Or.inr (by simpa only [hs] using child)
    · exact Or.inl (by simpa only [hs] using child)
  obtain ⟨r, hr, fits⟩ := exists_chainRootFits_room C ν
  let V := concentricRoom b (ρ := r / 4) (by linarith)
  let R : PacketRequest m n k b := PacketRequest.empty V
  have hit : closure R.ordinary.larger ⊆ Metric.closedBall (complexify b) r := by
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    change Metric.ball (complexify b) (2 * (r / 4)) ⊆ Metric.ball (complexify b) r
    exact Metric.ball_subset_ball (by linarith)
  have pay := P.answers.paid R
  let W := P.answers.answers.working (P.answers.first R)
  have fit : ChainRootFitsAt C W ν := fits W ((closure_mono pay.1.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hit)
  have later := OwnAnswers.windowHistories_later (regime := P.regime) (within := P.roomFits) P.window P.backgrounds
  exact OwnAnswers.exists_first_window_working_label_values_from (regime := P.regime) (within := P.roomFits)
    later OwnAnswers.trackedHistories_targets OwnAnswers.windowHistories_probesAndAims P.order P.coherence
    P.precise R rfl positive ν neg sign p hp α prefixEq earlier fit cap cap0 P.window P.backgrounds P.orderTen

#print axioms PreciseWindowWorkingWordFrame.exists_negativeLabelValues

end Hilbert16.CleanRoom.JointGrowth
