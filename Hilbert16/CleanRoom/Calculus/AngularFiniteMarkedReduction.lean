import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeRate
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Finite paired readings of first-negative labels

The selected scalar computations for one word bound supply the
negative-prefix estimate. The finite minima and the symbol losses are
chosen before the configurations which use these values.
Source: 03-separation.tex:1053–1115,1211–1255;
04-calculus.tex:407–432,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {D : PacketData C} {S : RoomComplexPathSupply C D}

private abbrev FiniteWord (d N : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ N}

/-- The selected word answers on the fixed finite label room. A single
statement covers owning labels and descendants of an earlier negative
label. The label catalogue is fixed by the word bound. -/
def PreparedFiniteNegativeLabelReads (V : ServedChart K) (hm : 0 < m) (D : PacketData C) : Prop :=
  ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
    let Dc := retainedChain hm C D positive
    ∃ (carrier : ∀ w : FiniteWord (n + k) N, FamilyCarrier (Dc.packet w.val)),
      (∀ (w : FiniteWord (n + k) N) {W : PacketRequest m n k b} {ι : Type}
        {A : ControlledPacketTests F b W ι}, D.carrier.Carries A → (carrier w).Carries A) ∧
      ∀ (w : FiniteWord (n + k) N) (label : ReadNegativeChild Dc N w.val),
        ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
          (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
          0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFrom V.mark U jets side ceil
            lead angle weight (min D.carrier.sidePower 4) decay label.sign label.band label.coefficients (carrier w)

/-- Restrict the rate law to selected responses that have the source
losses at their literal evaluations. -/
theorem NegativeRateBelowLastAfter.withSourceLosses
    (law : NegativeRateBelowLastAfter D S V.mark) : NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  intro positive pruned request germ asked
  obtain ⟨J, E, U, lead, opened, centre, lead0, serve⟩ := law positive pruned request germ asked
  refine ⟨J, E, U, lead, opened, centre, lead0, fun words keeps uses jet taylor _ _ => ?_⟩
  obtain ⟨rate, angle, side, rate0, angle0, read⟩ := serve words keeps uses jet taylor
  exact ⟨rate, angle, side, rate0, angle0, fun c angles side asks paid marked within _ _ =>
    read c angles side asks paid marked within⟩

/-- Combine the finite label rooms and pass their value estimates to the
cleanup at the exact selected marked datum. -/
theorem preparedNegativePrefixValues_of_finite_label_reads
    (prepare : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C K : PacketCore Tag F n b} (V : ServedChart K)
      (D : PacketData C) (S : RoomComplexPathSupply C D) (hm : 0 < m),
      1 < m → PreparedMarkedRead V D S → PreparedFiniteNegativeLabelReads V hm D) :
    PreparedNegativePrefixValues := by
  intro Tag m n k F b C K V D S hm marked
  by_cases one : m = 1
  · exact NegativeRateBelowLastAfter.withSourceLosses (V := V) (negativeRateBelowLastAfter_of_one one)
  refine NegativeRateBelowLastAfter.withSourceLosses (V := V) (?_ : NegativeRateBelowLastAfter D S V.mark)
  exact negativeRateBelowLastAfter_of_window_word_labels hm (min D.carrier.sidePower 4) (min_le_right _ _)
    (fun {_ _ A} carried i => le_min (carried.side_power i) (A.test i).geometry.sidePower_upper)
    (prepare V D S hm (by omega) marked)

#print axioms NegativeRateBelowLastAfter.withSourceLosses
#print axioms preparedNegativePrefixValues_of_finite_label_reads

end Hilbert16.CleanRoom.Route
