import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteFittedReduction
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativePaired
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Finite word readings from the selected prepared frames

The labels of each retained word use its actual answer list and the same
served chart as the original response.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1427;
04-calculus.tex:42–77,223–241,356–432,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {D : PacketData C} {S : RoomComplexPathSupply C D}

private abbrev Word (d N : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ N}

/-- The prepared answers for one derivative word have the same marked
geometry as the chart on which the initial member is read. -/
structure FittedNegativeWordFrame (core : PacketCore Tag F n b) (V : ServedChart K) where
  growth : PacketRequest m n k b → ℝ
  frame : PreparedWindowWordFrame core growth
  cutoffs : ∀ a angles, frame.answers.PreciseAtWithCutoffs a angles 0 0
  chart : frame.chart.chart = V.chart
  mark : frame.chart.mark = V.mark
  power : frame.chart.power = V.power

/-- Select the finite word frames and read the seed carriage in the
fitted ordinary room of the response. -/
def PreparedFiniteFittedWordFrames (V : ServedChart K) (hm : 0 < m) (D : PacketData C)
    (S : RoomComplexPathSupply C D) : Prop :=
  ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
    let Dc := retainedChain hm C D positive
    ∃ (near : Set (ComplexSpace n)),
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ {room words} (c : CoreConfiguration D S room words),
        (D.plan c.Q).working.ordinary.larger ⊆ near → c.Marked V.mark →
        TerminalStripMode.familyWithin .bounded c.A → ResponseSourceLosses c.O →
        V.carrier.Carries c.A) ∧
      ∀ w : Word (n + k) N, Nonempty (FittedNegativeWordFrame (Dc.packet w.val) V)

set_option maxHeartbeats 6500000 in
/-- Each finite negative label is estimated on the selected word
frame, with carriage at the common cut. -/
theorem PreparedFiniteFittedWordFrames.labelReads {hm : 0 < m}
    (prepare : PreparedFiniteFittedWordFrames V hm D S) :
    PreparedFiniteFittedLabelReads V hm D S := by
  classical
  intro positive N
  let Dc := retainedChain hm C D positive
  obtain ⟨near, opened, centre, seed, frames⟩ := prepare positive N
  let chosen (w : Word (n + k) N) : FittedNegativeWordFrame (Dc.packet w.val) V :=
    Classical.choice (frames w)
  let power := min V.power 4
  have power0 : 2 < power := lt_min V.room (by norm_num)
  refine ⟨near, power, fun w => (chosen w).frame.chart.carrier, opened, centre, min_le_right _ _, ?_, ?_⟩
  · intro room words c fit marked bounded losses
    have seedCarry := seed c fit marked bounded losses
    refine ⟨fun w => ?_, fun i => le_min (seedCarry.side_power i) (c.A.test i).geometry.sidePower_upper⟩
    change ChartCarries (chosen w).frame.chart.chart (chosen w).frame.chart.power c.A
    rw [(chosen w).chart, (chosen w).power]
    exact seedCarry
  · intro w label
    let P := chosen w
    have powerFit : power ≤ P.frame.chart.power := (min_le_left _ _).trans_eq P.power.symm
    obtain ⟨U, jets, side, ceil, lead, angle, weight, decay, openU, memU, ceil0, lead0, angle0, decay0, _, read⟩ :=
      PreparedWindowWordFrame.exists_negativeLabelValuesAtCutoffs P.frame P.cutoffs (Dc.positive w.val)
        power power0 powerFit label.sign label.band label.nonterminal label.coefficients label.reachable label.negative
    rw [P.mark] at read
    exact ⟨U, jets, side, ceil, lead, angle, weight, decay, openU, memU, ceil0, lead0, angle0, decay0, read⟩

/-- Reduce the negative-prefix estimate to the fitted frames of the
finite derivative request on the marked input. -/
theorem preparedNegativePrefixValues_of_fitted_word_frames
    (prepare : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C K : PacketCore Tag F n b} (V : ServedChart K)
      (D : PacketData C) (S : RoomComplexPathSupply C D) (hm : 0 < m),
      1 < m → PreparedMarkedRead V D S → PreparedFiniteFittedWordFrames V hm D S) :
    PreparedNegativePrefixValues :=
  preparedNegativePrefixValues_of_fitted_label_reads
    (fun V D S hm many marked => (prepare V D S hm many marked).labelReads)

#print axioms PreparedFiniteFittedWordFrames.labelReads
#print axioms preparedNegativePrefixValues_of_fitted_word_frames

end Hilbert16.CleanRoom.Route
