import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Differentiated
/-!
# Packet data on the sharp core

Plans, regimes, targets, families, histories and anchor productions are the
old ones; evaluations carry the global logistic cutoff and bounds charge the
old cutoff sources to it. A new evaluation is carried back with its old
cutoffs evaluated nowhere, so the old coherence and planned responses apply;
the global cutoff has one representative, and its jets along tests with the
same inputs agree.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

/-! ### Plans, regimes and targets -/

/-- A plan of the old core is a plan of the sharp core. -/
def sharpPlan {R : PacketRequest m n k b} (Pl : PlannedPacketRequest C R) :
    PlannedPacketRequest (sharpCore C t₀ e) R :=
  { Pl with }

def sharpPlans (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) :
    ∀ R : PacketRequest m n k b, PlannedPacketRequest (sharpCore C t₀ e) R :=
  fun R => sharpPlan (plan R)

def sharpRegime (W : PacketRegimeWitness C) : PacketRegimeWitness (sharpCore C t₀ e) :=
  ⟨W.point, W.admissible, W.ordinary_converges, W.flag, W.flag_saturated, W.flag_scale,
    W.flag_background⟩

def unsharpTargets {R : PacketRequest m n k b} (T : PacketTargets (sharpCore C t₀ e) R) :
    PacketTargets C R :=
  ⟨T.firstBand, T.firstBand_zero, T.point, T.point_admissible, T.lift, T.lift_real, T.central,
    T.logarithm, T.background, T.logarithm_real, T.background_real, T.ordinary_range, T.flag,
    T.flag_saturated, T.flag_scale, T.flag_background⟩

def sharpTargets {R : PacketRequest m n k b} (T : PacketTargets C R) :
    PacketTargets (sharpCore C t₀ e) R :=
  ⟨T.firstBand, T.firstBand_zero, T.point, T.point_admissible, T.lift, T.lift_real, T.central,
    T.logarithm, T.background, T.logarithm_real, T.background_real, T.ordinary_range, T.flag,
    T.flag_saturated, T.flag_scale, T.flag_background⟩

variable {R : PacketRequest m n k b}

/-- Old anchor tests through the same targets, with sharp evaluations. -/
def sharpAnchorTests {T : PacketTargets (sharpCore C t₀ e) R} {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (unsharpTargets T) expressions) :
    IndependentAnchorTests T expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation q := sharpEvaluation (I.evaluation q)
  comparisons := I.comparisons
  coverage := I.coverage
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

def sharpAnchorGeometry {T : PacketTargets (sharpCore C t₀ e) R}
    {expressions : List (RateExpression m)}
    {I : IndependentAnchorTests (unsharpTargets T) expressions} (G : UniformAnchorGeometry I) :
    UniformAnchorGeometry (sharpAnchorTests I) :=
  ⟨G.start, G.path_bound, G.polylogPower, G.polylog_bound, G.bufferPower,
    G.buffer_bound, G.sideWeight, G.side_weight_bound, G.epsilon, G.epsilon_positive,
    G.epsilon_fixed⟩

theorem sharpLabelGrowth {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {L : PacketRequest m n k b} {K : ℝ}
    (h : PacketLabelGrowth A E L K) :
    PacketLabelGrowth A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i)) L K := by
  obtain ⟨H, hH, G⟩ := h
  exact ⟨H, hH, ⟨G.1, G.2, G.3, G.4⟩⟩

/-! ### Availability -/

/-- An old path state with sharp evaluations and bounds. -/
def sharpState (S : PacketPathState C) : PacketPathState (sharpCore C t₀ e) where
  request := S.request
  family := S.family
  evaluation u := sharpEvaluation (S.evaluation u)
  bounds := sharpDifferentiatedBounds S.bounds

def sharpAvailability {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) :
    PacketAvailability (sharpCore C t₀ e) (sharpPlans plan) where
  History := V.History
  state h := sharpState (V.state h)
  free_rules := V.free_rules
  next := V.next
  requested := V.requested
  compatible := V.compatible
  initial_joins := V.initial_joins
  extension_joins := V.extension_joins
  clock_expression := V.clock_expression
  gap_expressions := V.gap_expressions
  same_path := V.same_path
  anchor := V.anchor
  lifts := V.lifts
  joins := V.joins
  join_collars := V.join_collars
  collar_window := V.collar_window
  through_anchors R T := by
    obtain ⟨I, history, hh⟩ := V.through_anchors R (unsharpTargets T)
    exact ⟨sharpAnchorTests I, history, hh⟩

end Hilbert16.OrdinaryPacketPackages
