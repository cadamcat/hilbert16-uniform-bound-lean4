import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Chart logarithms on the retained free-logarithm branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The distinguished free slot depends on the flag alone: its node is the
last node in every free path. Source: 02-flags.tex:288–295. -/
theorem pathSmallestFree_independent (P Q : FreePath F) :
    pathSmallestFree P = pathSmallestFree Q := by
  apply F.freeNode.injective
  rw [freeNode_pathSmallestFree, freeNode_pathSmallestFree]
  apply Fin.ext
  have hP := P.smallest_last
  have hQ := Q.smallest_last
  omega

/-- Keeping the free logarithms keeps the chart's free-logarithm formula.
The real reference backgrounds do not enter this formula.
Source: 02-flags.tex:288–364; 03-separation.tex:78–86. -/
theorem flagFreeLog_of_sameFreeLog (P Q : FreePath F) (h : P.freeLog = Q.freeLog) :
    flagFreeLog (n := n) (some P) = flagFreeLog (some Q) := by
  funext x l
  have hslow : pathSlowCoordinate P x = pathSlowCoordinate Q x := by
    simp only [pathSlowCoordinate, pathSmallestFree_independent P Q]
  simp only [flagFreeLog, hslow, h]

/-- The full triangular logarithm vector uses the same chart backgrounds
and the same retained free-logarithm formula.
Source: 02-flags.tex:338–364; 04-calculus.tex:141–173. -/
theorem flagLogarithms_of_sameFreeLog {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P Q : FreePath F) (h : P.freeLog = Q.freeLog) :
    flagLogarithms E (some P) = flagLogarithms E (some Q) := by
  funext x
  unfold flagLogarithms
  rw [flagFreeLog_of_sameFreeLog P Q h]

/-- Each band uses either the common principal logarithm or the retained
free-logarithm branch, independently of the path's other reference fields.
Source: 02-flags.tex:338–364; 03-separation.tex:78–86. -/
theorem flagBandLogarithms_of_sameFreeLog {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (P Q : FreePath F) (h : P.freeLog = Q.freeLog)
    (band : Fin m) :
    flagLogarithms E (flagBandLift P band) = flagLogarithms E (flagBandLift Q band) := by
  unfold flagBandLift
  split_ifs
  · rfl
  · exact flagLogarithms_of_sameFreeLog E P Q h

/-- The actual returned continuation family has the original chart
logarithm formulas at every band. This equality concerns logarithm formulas;
no representative or tag of a packet's raw atlas is changed.
Source: 03-separation.tex:78–86; 04-calculus.tex:663–674,695–745. -/
theorem ComplexPacketLiftFamily.chartLogarithm_branch
    {Tag : Type} {Cr : PacketCore Tag F n b} {D : PacketData Cr}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan R).working ι}
    {eval : ∀ i, PacketEvaluation Cr (A.test i)} {atoms : List (PacketAtom Cr)}
    {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A eval atoms points K)
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) (i : ι) (band : Fin m) :
    flagLogarithms E (flagBandLift (L.family.test i).path band) =
      flagLogarithms E (flagBandLift (A.test i).path band) :=
  flagBandLogarithms_of_sameFreeLog E _ _ (L.freeLog i) band

end Hilbert16.InversePackets.DatumEstimates
