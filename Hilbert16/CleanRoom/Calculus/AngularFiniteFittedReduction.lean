import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteMarkedReduction
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeConfiguration
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordValueReads
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
/-! # Negative-prefix values on a fitted carrying room

The word packets are read on the seed at the chosen response. Their
carriage is required only in their common fitted room.
Source: 03-separation.tex:1053–1115,1211–1255;
04-calculus.tex:42–77,407–432,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {D : PacketData C} {S : RoomComplexPathSupply C D}

private abbrev Word (d N : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ N}

/-- The finite word values use the same seed on the fitted response.
The side power and the eligible word labels are chosen before that response. -/
def PreparedFiniteAdmittedLabelReads (V : ServedChart K) (hm : 0 < m) (D : PacketData C)
    (S : RoomComplexPathSupply C D) : Prop :=
  ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
    let Dc := retainedChain hm C D positive
    ∃ (near : Set (ComplexSpace n)) (power : ℝ)
      (admission : ∀ (w : Word (n + k) N) {W : PacketRequest m n k b} {ι : Type},
        ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop),
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧ power ≤ 4 ∧
      (∀ {room words} (c : CoreConfiguration D S room words),
        (D.plan c.Q).working.ordinary.larger ⊆ near → c.Marked V.mark →
        TerminalStripMode.familyWithin .bounded c.A → ResponseSourceLosses c.O →
        (∀ w : Word (n + k) N, admission w c.A (fun i => (c.seed i).lift)) ∧
        ∀ i, (c.A.test i).geometry.sidePower ≤ power) ∧
      ∀ (w : Word (n + k) N) (label : ReadNegativeChild Dc N w.val),
        ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
          (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
          0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets side ceil
            lead angle weight power decay label.sign label.band label.coefficients (C := Dc.packet w.val) (admission w)

/-- The finite word values use the same seed on the fitted response.
The side power and the eligible word labels are chosen before that response. -/
def PreparedFiniteFittedLabelReads (V : ServedChart K) (hm : 0 < m) (D : PacketData C)
    (S : RoomComplexPathSupply C D) : Prop :=
  ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
    let Dc := retainedChain hm C D positive
    ∃ (near : Set (ComplexSpace n)) (power : ℝ)
      (carrier : ∀ w : Word (n + k) N, FamilyCarrier (Dc.packet w.val)),
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧ power ≤ 4 ∧
      (∀ {room words} (c : CoreConfiguration D S room words),
        (D.plan c.Q).working.ordinary.larger ⊆ near → c.Marked V.mark →
        TerminalStripMode.familyWithin .bounded c.A → ResponseSourceLosses c.O →
        (∀ w : Word (n + k) N, (carrier w).Carries c.A) ∧
        ∀ i, (c.A.test i).geometry.sidePower ≤ power) ∧
      ∀ (w : Word (n + k) N) (label : ReadNegativeChild Dc N w.val),
        ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
          (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
          0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFrom V.mark U jets side ceil
            lead angle weight power decay label.sign label.band label.coefficients (carrier w)

/-- Fitted chart carriage supplies the admission of each finite read. -/
theorem PreparedFiniteFittedLabelReads.toAdmitted {hm : 0 < m} (read : PreparedFiniteFittedLabelReads V hm D S) :
    PreparedFiniteAdmittedLabelReads V hm D S := by
  intro positive N
  obtain ⟨near, power, carrier, opened, centre, bound, pay, labels⟩ := read positive N
  exact ⟨near, power, fun w {_ _} A _ => (carrier w).Carries A, opened, centre, bound, pay, labels⟩

/-- Read a rate estimate on the marked responses with the prescribed
source losses and cutoff precision. -/
theorem NegativeRateBelowLastAfterOn.withSourceLosses
    (law : NegativeRateBelowLastAfterOn D S V.mark (fun {_ _} c => ResponseSourceLosses c.O)) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  intro positive pruned request germ asked
  obtain ⟨J, E, U, lead, opened, centre, lead0, serve⟩ := law positive pruned request germ asked
  refine ⟨J, E, U, lead, opened, centre, lead0, fun words keeps uses jet taylor _ _ => ?_⟩
  obtain ⟨rate, angle, side, rate0, angle0, read⟩ := serve words keeps uses jet taylor
  exact ⟨rate, angle, side, rate0, angle0, fun c angles side asks paid marked within sources _ =>
    read c angles side asks paid marked within sources⟩

set_option maxHeartbeats 6500000 in
/-- Combine the fitted paired readings and the symbol losses for the
finite derivative request. -/
theorem negativeRateBelowLastAfter_of_admitted_label_reads (hm : 0 < m)
    (prepare : PreparedFiniteAdmittedLabelReads V hm D S) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  apply NegativeRateBelowLastAfterOn.withSourceLosses (V := V)
  classical
  refine negativeRateBelowLastAfterOn_of_wordValues hm _ ?_
  intro positive _ N
  let Dc := retainedChain hm C D positive
  let Wd := Word (n + k) N
  let _ : Fintype Wd := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).fintype
  obtain ⟨near, power, admission, openNear, memNear, power4, fitCarry, ready⟩ := prepare positive N
  let maps (w : Wd) := JointGrowth.wordEvaluationMap hm C D w.val
  have mapsPrepare (w : Wd) (R : PacketRequest m n k b) :
      (maps w).prepare R = wordPrepared hm C D w.val R :=
    JointGrowth.wordEvaluationMap_prepare hm C D w.val R
  have samePreparation (w : Wd) (R R' : PacketRequest m n k b) (same : R.SameBeforeCeiling R') :
      ((maps w).prepare R).SameBeforeCeiling ((maps w).prepare R') := by
    rw [mapsPrepare, mapsPrepare]
    exact wordPrepared_sameBeforeCeiling hm C D w.val R R' same
  obtain ⟨U, J, side, ceil, lead, angle, weight, rate, openU, memU, ceil0, lead0, angle0, rate0, read⟩ :=
    exists_window_word_values_along_from_admitted_maps D Dc V.mark power N maps samePreparation admission ready
  obtain ⟨angleCap, angleCap0, smallCeil⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) ceil (fun j _ => ceil0 j)
  let small := min angleCap (angle / 2)
  let E := (Finset.univ : Finset Wd).toList.map (fun w => (maps w).prepare (wordLabelRequest Dc N w.val))
  refine ⟨E, J, U ∩ near, lead, rate, small, max side weight, openU.inter openNear, ⟨memU, memNear⟩,
    lead0, rate0, lt_min angleCap0 (half_pos angle0), ?_⟩
  intro room words c length jet taylor fit sideW angles demands _ marked bounded sources
  obtain ⟨carried, powers⟩ := fitCarry c (fit.trans inter_subset_right) marked bounded sources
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
    exact powers i
  have asks (w : Wd) : DemandsIn ((maps w).prepare (wordLabelRequest Dc N w.val)) (D.plan c.Q).working :=
    demands _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  exact c.negativeValuesAtOn_of_workingWords Dc power4 smallAngles weightLe powerLe
    (read (D.plan c.Q).working jet taylor ((le_max_left _ _).trans sideW)
      (fun j => (work j).trans ((min_le_left _ _).trans (smallCeil j (Set.mem_univ _))))
      (fit.trans inter_subset_left) asks c.ι c.A c.seed controls inControls carried marked c.O _ length)

theorem negativeRateBelowLastAfter_of_fitted_label_reads (hm : 0 < m)
    (prepare : PreparedFiniteFittedLabelReads V hm D S) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark :=
  negativeRateBelowLastAfter_of_admitted_label_reads hm prepare.toAdmitted

/-- The selected marked data suffice once its finite word frames are
read on the fitted seed. -/
theorem preparedNegativePrefixValues_of_fitted_label_reads
    (prepare : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C K : PacketCore Tag F n b} (V : ServedChart K)
      (D : PacketData C) (S : RoomComplexPathSupply C D) (hm : 0 < m),
      1 < m → PreparedMarkedRead V D S → PreparedFiniteFittedLabelReads V hm D S) :
    PreparedNegativePrefixValues := by
  intro Tag m n k F b C K V D S hm marked
  by_cases one : m = 1
  · exact NegativeRateBelowLastAfter.withSourceLosses (V := V) (negativeRateBelowLastAfter_of_one one)
  exact negativeRateBelowLastAfter_of_fitted_label_reads hm (prepare V D S hm (by omega) marked)

#print axioms NegativeRateBelowLastAfterOn.withSourceLosses
#print axioms negativeRateBelowLastAfter_of_fitted_label_reads
#print axioms preparedNegativePrefixValues_of_fitted_label_reads

end Hilbert16.CleanRoom.Route
