import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeConfiguration
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordValueReads
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
/-! # The uniform cleanup rate from the selected word labels

The rate of the deleted jets combines the finite word values with the
symbol growth on the owning fringe. The room, lead and the angle are
chosen before the carried family.
Source: 04-calculus.tex:95–109,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates Cleanup JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

set_option maxHeartbeats 6500000 in
/-- The selected word answers prove the below-last negative rate on the
exact working response. The finite labels and coefficient room are
reserved before the family. -/
theorem negativeRateBelowLastAfter_of_window_word_labels (hm : 0 < m) (power : ℝ) (power4 : power ≤ 4)
    (powers : ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → ∀ i, (A.test i).geometry.sidePower ≤ power)
    (prepare : ∀ positive (N : ℕ),
      let Dc := retainedChain hm C D positive
      let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
      ∃ (carrier : ∀ w : Words, FamilyCarrier (Dc.packet w.val)),
        (∀ (w : Words) {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
          D.carrier.Carries A → (carrier w).Carries A) ∧
        ∀ (w : Words) (α : ReadNegativeChild Dc N w.val),
          ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
            (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
            0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFrom mark U jets side ceil
              lead angle weight power decay α.sign α.band α.coefficients (carrier w)) :
    NegativeRateBelowLastAfter D S mark := by
  classical
  refine negativeRateBelowLastAfter_of_wordValues hm ?_
  intro positive _ N
  let Dc := retainedChain hm C D positive
  let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
  let _ : Fintype Words := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).fintype
  obtain ⟨carrier, carries, ready⟩ := prepare positive N
  obtain ⟨U, J, side, ceil, lead, angle, weight, rate, openU, memU, ceil0, lead0, angle0, rate0, read⟩ :=
    exists_window_word_values_along_from hm D positive mark power N carrier (fun w {_ _ _} h => carries w h) ready
  obtain ⟨angleCap, angleCap0, smallCeil⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) ceil (fun j _ => ceil0 j)
  let small := min angleCap (angle / 2)
  let E := (Finset.univ : Finset Words).toList.map (fun w => wordPrepared hm C D w.val (wordLabelRequest Dc N w.val))
  refine ⟨E, J, U, lead, rate, small, max side weight, openU, memU, lead0, rate0,
    lt_min angleCap0 (half_pos angle0), ?_⟩
  intro room words c length jet taylor fit sideW angles demands _ marked bounded
  obtain ⟨controls, inControls⟩ := bounded
  have work (j : Fin m) : (D.plan c.Q).working.maximumJoinEpsilon j ≤ small := by
    by_cases kept : j ∈ c.request'.retainedJoins
    · exact (c.working.2.2.2.2.2.1 j).trans (angles.1 j kept)
    · exact angles.2 j kept
  have smallAngles (i : c.ι) (j : Fin m) : 2 * (c.O.family.test i).geometry.epsilon j ≤ angle := by
    have bound := (c.epsilon_le_of_anglesBelow angles i j).trans (min_le_right _ _)
    linarith
  have weightLe (i : c.ι) : weight ≤ (c.O.family.test i).geometry.sideWeight :=
    ((le_max_right _ _).trans sideW).trans (c.O.family.test i).side_weight_guard
  have powerLe (i : c.ι) : (c.O.family.test i).geometry.sidePower ≤ power := by
    rw [c.O.side_power i]
    exact powers c.carried i
  have asks (w : Words) : DemandsIn (wordPrepared hm C D w.val (wordLabelRequest Dc N w.val)) (D.plan c.Q).working :=
    demands _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  exact c.negativeValuesAtOn_of_workingWords Dc power4 smallAngles weightLe powerLe
    (read (D.plan c.Q).working jet taylor ((le_max_left _ _).trans sideW)
      (fun j => (work j).trans ((min_le_left _ _).trans (smallCeil j (Set.mem_univ _))))
      fit asks c.ι c.A c.seed controls inControls c.carried marked c.O _ length)

#print axioms negativeRateBelowLastAfter_of_window_word_labels

end Hilbert16.CleanRoom
