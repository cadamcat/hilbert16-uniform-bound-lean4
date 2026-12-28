import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargedAdvance
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedSplitChild
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Advancing to the selected answer at a prescribed seam rate

The narrowed reply bounds the collar terms on the same prefix.
The next step keeps the seam rate reserved for the original calculation.
Source: 03-separation.tex:959–1115,1335–1427; 04-calculus.tex:504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

open private cast_preserves_child_origins cast_preserves_coupling_clocks from
  Hilbert16.CleanRoom.Calculus.AngularPreparedChargedAdvance

set_option maxHeartbeats 6500000 in
/-- The selected next answer can advance with a common floor on the
seam after the collar terms of the working request have been paid. -/
theorem exists_preparedWorkingAdvanceOnAtRates
    (P : PreparedScalarAnswers V.carrier C growth)
    (certify : P.CertifiesTracked D near)
    (answer next : P.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power parentJoin : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (parentJoin0 : 0 < parentJoin)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.working answer).retainedJoins, eps j ≤ (P.working answer).maximumJoinEpsilon j)
    (ε κ δ earlier : ℝ) (ε0 : 0 < ε) (κ0 : 0 < κ) (δ0 : 0 < δ) (earlier0 : 0 ≤ earlier)
    (parentReady : TerminalWorkingPrefix D p ell → Prop)
    (freshJoin : PreparedSuccessorCollarControl (V := V) (near := near) (growth := growth)
      (P.working answer) (childRequestAt C (P.working answer) p ell (ell p) 1 one_pos)
      p ell (ell p) hp ε δ κ earlier earlier parentReady)
    (charge : PacketAtom C → ℝ) (source join rate : ℝ) (rate0 : 0 < rate)
    (selected : P.PreciseSuccessorOnWithCharges D.pathSupply D.uniform_forward_anchors.rateConstant
      answer next (childRequestAt C (P.working answer) p ell (ell p) 1 one_pos)
      O side earlier source join eps (fun j => min (cap j) ε) near charge)
    (seamFloor : rate ≤ min (min parentJoin join / 4) (isolationRate (ell p)
      (if p ∈ (P.working answer).retainedJoins then eps p
       else min (min ((P.working next).maximumJoinEpsilon p) (eps p / 2)) (min (cap p) ε)) δ κ)) :
    let R := P.working answer
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    let angles j := if j ∈ R.retainedJoins then eps j
      else min (min ((P.working next).maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
    ∃ (shift nextClock weight : ℝ),
      0 ≤ shift ∧ 0 ≤ nextClock ∧ (∀ j, 0 < angles j) ∧
      (P.working next).retainedJoins = insert p R.retainedJoins ∧
      (P.working next).ordinary.larger ⊆ R.ordinary.larger ∧
      (∀ j, angles j ≤ (P.working next).maximumJoinEpsilon j) ∧
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps P₀ → parentReady P₀ →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D nextBand ell),
          WindowWorkingPrefixWithCharges V near growth O (P.working next) nextClock weight power rate angles Q ∧
          CofinalRoomAdvance P₀.source Q.source N shift ∧
          HasAtomSourceCharge Q.source.bounds.toUniformPacketBounds charge ∧
          ∀ i sign q,
            let j := (Q.coupling.coupled.packet i sign).sourceBand q
            PieceSourceOrigin Q.source.bounds i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
              ((Q.coupling.coupled.packet i sign).source q) ∨
            (min (rate / 2) 1) ^ 2 ≤ ((Q.coupling.coupled.packet i sign).source q).precision *
              ((Q.coupling.coupled.packet i sign).source q).costLower := by
  dsimp only
  let R := P.working answer
  obtain ⟨shift, weight, shift0, refines, joins, actualRate0, capFits, serve⟩ :=
    exists_preparedWorkingChildOnWithRemainder P certify
      answer next p ell (ell p) hp O 1 one_pos side eps cap eps0 cap0 keptEps ε κ ε0 κ0 δ δ0
      clock earlier earlier earlier0 parentJoin0 parentReady freshJoin source join selected
  let W := P.working next
  let nextClock := workingChildClockBound clock 0 0 earlier
  let angles' j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (min (cap j) ε)
  let actualRate := min (min parentJoin join / 4) (isolationRate (ell p) (angles' p) δ κ)
  have costFloor : (min (rate / 2) 1) ^ 2 ≤ (min (actualRate / 2) 1) ^ 2 :=
    pow_le_pow_left₀ (le_min (by positivity) zero_le_one)
      (min_le_min (div_le_div_of_nonneg_right seamFloor (by norm_num)) le_rfl) _
  have nextClock0 : 0 ≤ nextClock := clock0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have angle0 (j : Fin m) : 0 < angles' j := by
    dsimp [angles']
    split
    · exact eps0 j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (lt_min (cap0 j) ε0)
  have room : W.ordinary.larger ⊆ R.ordinary.larger := refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨shift, nextClock, weight, shift0, nextClock0, angle0, joins, room, capFits, ?_⟩
  intro P₀ hS ready
  obtain ⟨strip, box, tracked, contains⟩ := hS.strips
  obtain ⟨M, T, coupling, window, exact', cert, listedClock, after, controlClock, packetClock, _, angles,
    actualWeight, _, joined, origins, powerEq, ownClock, _, narrowTracked, narrowHeld, rooms, charges⟩ :=
    serve P₀ hS.request ready hS.exact hS.join_bound hS.fixed_angles hS.side_bound
      hS.control_clock hS.packet_clock hS.family_clock
      strip box tracked contains hS.marked power powerLow powerHigh hS.power_bound
  have sameEll : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let coupling' : UniformCoupling (D := D) T (⟨p.val + 1, hp⟩ : Fin m) ell := sameEll ▸ coupling
  let Q : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ ell := ⟨W, T, coupling', window, cert⟩
  have numeric := cast_preserves_coupling_clocks sameEll coupling nextClock controlClock packetClock
  have sources := cast_preserves_child_origins sameEll coupling rate
    ⟨fun i sign => seamFloor.trans (joined i sign),
      fun i sign q => (origins i sign q).imp id (costFloor.trans ·)⟩
  have reached : WindowWorkingPrefixWithCharges V near growth O W nextClock weight power rate angles' Q :=
    ⟨rfl, exact', listedClock, numeric.1, numeric.2, ownClock, narrowHeld,
      ⟨strip.reindex (fun i => i + M), box, narrowTracked, contains⟩,
      angles, fun i => (actualWeight i).le, fun i => (powerEq i).ge, sources.1⟩
  have step : CofinalRoomAdvance P₀.source Q.source M shift :=
    ⟨fun i => (after i).1, fun i => (after i).2.2, fun i => (after i).2.1, rooms⟩
  exact ⟨M, Q, reached, step, charges, sources.2⟩

#print axioms exists_preparedWorkingAdvanceOnAtRates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
