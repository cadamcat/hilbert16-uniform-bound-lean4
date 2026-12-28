import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalChildSelected
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TerminalTrackedChild
import Hilbert16.CleanRoom.Calculus.TerminalTrackedEarlier
import Hilbert16.CleanRoom.Calculus.TerminalTrackedPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformChildEpsilon
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # A tracked advance past one band

Before using the family, prepare the answers of the earlier children
and then the answer which retains the selected child. Their numerical
clock and distance allowances serve every exact tracked input.
Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected exponent has a positive gap to the finitely many larger
children of either sign that its transition reads. -/
theorem childGapAt (p : Fin m) (ell : Space m) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t := by
  let maxTerm := max 0 (childBudget a) + 1
  let above := ((C.tree.children true p (prefixCoefficients ell p) ∪
    C.tree.children false p (prefixCoefficients ell p)) ∩ Iic maxTerm) ∩ Ioi a
  have finite : above.Finite := by
    apply ((C.tree.children_left_finite true p (prefixCoefficients ell p) maxTerm).union
      (C.tree.children_left_finite false p (prefixCoefficients ell p) maxTerm)).subset
    intro t ht
    obtain ⟨⟨hs, hle⟩, _⟩ := ht
    exact hs.elim (fun h => Or.inl ⟨h, hle⟩) (fun h => Or.inr ⟨h, hle⟩)
  obtain ⟨δ, pos, below⟩ := exists_pos_le_on finite (fun t => t - a) (fun t ht => sub_pos.mpr ht.2)
  refine ⟨δ, pos, ?_⟩
  intro sign t ht hta hmax
  have h : t ∈ above := ⟨⟨by cases sign <;> first | exact Or.inl ht | exact Or.inr ht, hmax.le⟩, hta⟩
  linarith [below t h]

namespace JointGrowth.OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

private theorem uniformCoupling_clock_cast {D : PacketData C} {R : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R} {p : Fin m} {ell ell' : Space m} (eq : ell = ell')
    (Q : UniformCoupling S p ell) {clock : ℝ} (control : ClockValuesAtMost Q.control.far.threshold clock)
    (bounds : ClockValuesAtMost Q.coupled.bounds.threshold clock) :
    let T : UniformCoupling S p ell' := eq ▸ Q
    ClockValuesAtMost T.control.far.threshold clock ∧ ClockValuesAtMost T.coupled.bounds.threshold clock := by
  cases eq
  exact ⟨control, bounds⟩

set_option maxHeartbeats 6500000 in
/-- Fix the later answer, advance and clock cap of the selected child. The
parent's retained joins are preserved and the next angle can be capped
at the time of application. -/
theorem exists_tracked_advance_on_answer (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (offset clock : ℝ) (offsetNonneg : 0 ≤ offset)
    (held : ∀ j ∈ (P.answers.working answer).retainedJoins, j < p)
    (zero : ∀ c ∈ earlierChildSet C p ell (ell p), ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (fits : let R := P.answers.working answer
      ∀ c, (c = ell p ∨ c ∈ earlierChildSet C p ell (ell p)) →
        OrdinaryRoomFits C R (childRequestAt C R p ell c 1 one_pos)) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    let nextBand : Fin m := ⟨p.val + 1, hp⟩
    ∃ (answer' : P.answers.Answer) (shift nextClock : ℝ), 0 ≤ shift ∧ 0 ≤ nextClock ∧
      (P.answers.working answer').retainedJoins = insert p R.retainedJoins ∧
      (P.answers.working answer').ordinary.larger ⊆ R.ordinary.larger ∧
      ∀ (P₀ : UniformPrefixFamily D p ell), TrackedPrefixAt V near growth O R offset clock P₀ →
      ∀ cap : Fin m → ℝ, (∀ j, 0 < cap j) →
      ∃ (N : ℕ) (Q : UniformPrefixFamily D nextBand ell),
        TrackedPrefixAt V near growth O (P.answers.working answer') (offset + shift) nextClock Q ∧
        (∀ i, SamePacketPath (P₀.source.family.test (i + N)) (Q.source.family.test i) ∧
          (Q.source.family.test i).workingAnchor = (P₀.source.family.test (i + N)).workingAnchor + shift ∧
          (Q.source.evaluation i).lift = (P₀.source.evaluation (i + N)).lift) ∧
        (∀ i j, (Q.source.family.test i).geometry.epsilon j ≤ (P₀.source.family.test (i + N)).geometry.epsilon j) ∧
        (∀ i, (Q.source.family.test i).geometry.epsilon p ≤ cap p) ∧
        (∀ i sign j, ((Q.source.family.test i).geometry.room sign j).domain ⊆
          ((P₀.source.family.test (i + N)).geometry.room sign j).domain) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  have prep c (hc : c ∈ earlierChildSet C p ell (ell p)) (earlier : ℝ) :
      ∃ bound : ℝ, PreparedEarlierUpgrade V near growth O R D p ell offset clock c earlier bound := by
    obtain ⟨δ, δpos, δgap⟩ := childGapAt (C := C) p ell c
    obtain ⟨bound, serve⟩ := exists_tracked_earlier_upgrade_on_answer (within := within) later targets probes
      order coherence answer p ell c hp O 1 one_pos (childRequestAt_extension R p ell held c 1 one_pos)
      (fits c (Or.inr hc)) δ δpos δgap (zero c hc) offset clock earlier offsetNonneg
    refine ⟨bound, fun S state U hu => ?_⟩
    obtain ⟨strip, box, tracked, contains⟩ := state.strips
    obtain ⟨power, low, high, powers⟩ := state.marked.power
    exact serve S state.request state.exact state.anchor state.control_clock state.packet_clock state.family_clock
      U hu strip box tracked contains state.marked power low high (fun i => (powers i).ge) (fun _ => 1)
      (fun _ => one_pos)
  obtain ⟨earlier, _, ready⟩ := prepareEarlierUpgrades O R offset clock (ell p) prep
  obtain ⟨δ, δpos, δgap⟩ := childGapAt (C := C) p ell (ell p)
  obtain ⟨answer', shift, shift0, refines, joins, serve⟩ := exists_tracked_child_on_answer (within := within) later targets probes
    order coherence answer p ell (ell p) hp O 1 one_pos (childRequestAt_extension R p ell held (ell p) 1 one_pos)
    (fits (ell p) (Or.inl rfl)) δ δpos δgap offset clock earlier offsetNonneg
  let W := P.answers.working answer'
  let nextClock := selectedChildClockBound clock offset shift W.backstep earlier
  have nextClock0 : 0 ≤ nextClock := (by linarith : 0 ≤ offset + shift + 1).trans (le_max_right _ _)
  refine ⟨answer', shift, nextClock, shift0, nextClock0, joins, refines.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro P₀ state cap capPos
  obtain ⟨N, S, U, tail, state', clocks⟩ := ready P₀ state
  obtain ⟨strip, box, tracked, contains⟩ := state'.strips
  obtain ⟨power, low, high, powers⟩ := state'.marked.power
  obtain ⟨ε, epsPos, epsSmall⟩ := exists_uniform_child_epsilon U
  classical
  let precision (t : ℝ) := if ht : t ∈ earlierChildSet C p ell (ell p) then (5 / 8) * (U t ht).precision else 1
  obtain ⟨κ, κPos, κLe⟩ := exists_pos_le_on (earlierChildSet_finite C p ell (ell p)) precision (by
    intro t ht
    simp only [precision, dite_eq_left ht]
    exact mul_pos (by norm_num) (U t ht).precision_positive)
  obtain ⟨M, T, coupling, window, exact', cert, listedClock, after, offset', controlClock, packetClock, _, angles,
    newAngle, _, ownClock, _, narrowTracked, narrowHeld, rooms⟩ :=
    serve S state'.request state'.exact state'.anchor state'.control_clock state'.packet_clock state'.family_clock
      U clocks ε κ epsPos κPos epsSmall (fun t ht => by simpa only [precision, dite_eq_left ht] using κLe t ht)
      strip box tracked contains state'.marked power low high (fun i => (powers i).ge) cap capPos
  have sameEll : Function.update ell p (ell p) = ell := Function.update_eq_self _ _
  let coupled' : UniformCoupling T (⟨p.val + 1, hp⟩ : Fin m) ell := sameEll ▸ coupling
  let Q : UniformPrefixFamily D ⟨p.val + 1, hp⟩ ell :=
    ⟨W, T, coupled', window, listedClock, ⟨offset + shift, offset'⟩, cert⟩
  have capClocks := uniformCoupling_clock_cast sameEll coupling controlClock packetClock
  have read : TrackedPrefixAt V near growth O W (offset + shift) nextClock Q :=
    ⟨rfl, exact', offset', capClocks.1, capClocks.2, ownClock, narrowHeld,
      ⟨strip.reindex (fun i => i + M), box, narrowTracked, contains⟩⟩
  refine ⟨M + N, Q, read, ?_, ?_, newAngle, ?_⟩
  · intro i
    rcases after i with ⟨path, atAnchor, lift⟩
    have oldPath := tail.testField (fun t => t.path) (i + M)
    have oldOrd := tail.testField (fun t => t.ordinary.value) (i + M)
    rcases path with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [oldPath, Nat.add_assoc] at h₁ h₂ h₃ h₄ h₅
    rw [oldOrd, Nat.add_assoc] at h₆
    rw [tail.testField (fun t => t.workingAnchor), Nat.add_assoc] at atAnchor
    rw [tail.lift, Nat.add_assoc] at lift
    exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, atAnchor, lift⟩
  · intro i j
    have h := angles i j
    rw [tail.testField (fun t => t.geometry.epsilon j), Nat.add_assoc] at h
    exact h
  · intro i sign j
    have h := rooms i sign j
    rw [tail.testField (fun t => (t.geometry.room sign j).domain), Nat.add_assoc] at h
    exact h

#print axioms childGapAt
#print axioms exists_tracked_advance_on_answer

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
