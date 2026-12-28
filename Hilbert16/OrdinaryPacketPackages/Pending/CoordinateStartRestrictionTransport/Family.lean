import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

open Hilbert16.Blueprint Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan} {rate : ℝ} {R : PacketRequest m n k b}

/-- Equip a restricted numerical family with histories realizing its tests and lifts. -/
def restrictedFamily (S : SelectedHistoryFamily V rate R) {s a : ℕ → ℝ}
    (Q : PacketFamilyStartRestriction S.family S.evaluation S.bounds s a)
    (hs : ∀ i, (S.family.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (S.family.test i).workingAnchor ≤ a i)
    (hslack : ∀ i, s i = a i - R.backstep)
    (history : ℕ → V.History)
    (request : ∀ i, (V.state (history i)).request = R)
    (tests : ∀ i, HEq ((V.state (history i)).family.test ()) (Q.controlled.family.test i))
    (lifts : ∀ i, ((V.state (history i)).evaluation ()).lift = (Q.evaluation i).lift) :
    SelectedHistoryFamily V rate R where
  family := Q.controlled.family
  evaluation := Q.evaluation
  bounds := Q.differentiated.bounds
  history := history
  request := request
  tests := tests
  lifts := lifts
  forward := by
    intro H hcf hcomp backstep hback
    obtain ⟨N, hN⟩ := S.forward H hcf
      (by simpa only [Q.controlled.threshold] using hcomp) backstep hback
    refine ⟨N, ?_⟩
    intro i hi u hu
    rw [(Q.controlled.tests i).path]
    apply hN i hi u
    rw [(Q.controlled.tests i).anchor] at hu
    linarith [ha i]
  clock_split := by
    simpa only [Q.controlled.threshold] using S.clock_split
  controls := {
    start := S.controls.start
    start_bound := fun i => by
      rw [(Q.controlled.tests i).start, (Q.controlled.tests i).anchor]
      exact (le_of_eq (hslack i)).trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun i => by
      rw [(Q.controlled.tests i).path, (Q.controlled.tests i).anchor]
      exact (S.controls.path_bound i).trans
        (max_le_max (by linarith [ha i]) le_rfl)
    polylogPower := S.controls.polylogPower
    polylog_bound := fun i => by
      rw [(Q.controlled.tests i).polylogPower]
      exact S.controls.polylog_bound i
    bufferPower := S.controls.bufferPower
    buffer_bound := fun i => by
      rw [(Q.controlled.tests i).bufferPower]
      exact S.controls.buffer_bound i
    sideWeight := S.controls.sideWeight
    side_weight_bound := fun i => by
      rw [(Q.controlled.tests i).sideWeight]
      exact S.controls.side_weight_bound i
    epsilon := S.controls.epsilon
    epsilon_positive := S.controls.epsilon_positive
    epsilon_fixed := fun i j => by
      rw [(Q.controlled.tests i).epsilon]
      exact S.controls.epsilon_fixed i j
  }
  anchors_far := by
    apply tendsto_atTop_mono (f := fun i => (S.family.test i).workingAnchor)
    · intro i
      rw [(Q.controlled.tests i).anchor]
      exact ha i
    · exact S.anchors_far
  rate := by
    intro i j u hu
    rw [(Q.controlled.tests i).path]
    apply S.rate i j u
    rw [(Q.controlled.tests i).start] at hu
    exact lt_of_le_of_lt (hs i) hu

end Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport
