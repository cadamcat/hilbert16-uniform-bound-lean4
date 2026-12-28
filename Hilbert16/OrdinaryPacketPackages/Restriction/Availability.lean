import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-!
# Packet data of a restricted core

Plans of the restricted core are the old plans of the request whose ordinary
room is cut down to a small ball around the germ point, so their ordinary rooms
lie in the smaller ordinary room. Targets of the restricted core are old
targets; anchor families, histories, responses and coherence are the old ones
with copied evaluations. The regime witness is a tail of a regime sequence
whose free parts eventually enter the smaller free room.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem packetRequest_refines_trans {R O Q : PacketRequest m n k b} (hRO : R.Refines O)
    (hOQ : O.Refines Q) : R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hT', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hT.trans hT', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

namespace ProductRoom

variable (D : ProductRoom C)

/-- The radius of a ball around the germ point inside the smaller ordinary room. -/
theorem exists_radius : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball b (2 * ρ) ⊆ D.ordinary := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp D.ordinary_open b D.ordinary_contains
  exact ⟨ε / 2, by positivity, by rwa [show 2 * (ε / 2) = ε by ring]⟩

/-- The radius used to cut requests down. -/
def radius : ℝ := D.exists_radius.choose

theorem radius_pos : 0 < D.radius := D.exists_radius.choose_spec.1

theorem ball_subset : Metric.ball b (2 * D.radius) ⊆ D.ordinary :=
  D.exists_radius.choose_spec.2

/-- A request with its ordinary room cut down to the small ball. -/
def cut (R : PacketRequest m n k b) : PacketRequest m n k b :=
  requestWithRoom R (ballRoom R.ordinary D.radius D.radius_pos)

theorem refines_cut (R : PacketRequest m n k b) : R.Refines (D.cut R) := by
  have h := refines_requestWithRoom (PacketRequest.refines_refl R) R.ordinary
    (ballRoom R.ordinary D.radius D.radius_pos) Set.inter_subset_left Set.inter_subset_left
  exact h

/-- Real points of the cut larger room lie in the smaller ordinary room. -/
theorem mem_ordinary_of_cut {R : PacketRequest m n k b} {t : Space n}
    (ht : (fun j => (t j : ℂ)) ∈ (D.cut R).ordinary.larger) : t ∈ D.ordinary := by
  apply D.ball_subset
  have h := ht.2
  rw [Metric.mem_ball] at h ⊢
  have hr : 0 < 2 * D.radius := by linarith [D.radius_pos]
  rw [dist_pi_lt_iff hr] at h ⊢
  intro j
  have hj := h j
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hj
  rwa [Real.dist_eq]

/-- Targets of the restricted core are targets of the old core. -/
def ofTargets {R : PacketRequest m n k b} (T : PacketTargets D.core R) : PacketTargets C R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible q := D.real_subset (T.point_admissible q)
  lift := T.lift
  lift_real := T.lift_real
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

/-- Anchor tests through old targets are anchor tests through restricted targets. -/
def toTests {R : PacketRequest m n k b} {T : PacketTargets D.core R}
    {es : List (RateExpression m)} (I : IndependentAnchorTests (D.ofTargets T) es) :
    IndependentAnchorTests T es where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation q := D.toEval (I.evaluation q)
  comparisons := I.comparisons
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree
  coverage := I.coverage

def toGeometry {R : PacketRequest m n k b} {T : PacketTargets D.core R}
    {es : List (RateExpression m)} {I : IndependentAnchorTests (D.ofTargets T) es}
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (D.toTests I) where
  start := G.start
  path_bound := G.path_bound
  polylogPower := G.polylogPower
  polylog_bound := G.polylog_bound
  bufferPower := G.bufferPower
  buffer_bound := G.buffer_bound
  sideWeight := G.sideWeight
  side_weight_bound := G.side_weight_bound
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  epsilon_fixed := G.epsilon_fixed

/-- A path state of the old core is a path state of the restricted core. -/
def toState (S : PacketPathState C) : PacketPathState D.core where
  request := S.request
  family := S.family
  evaluation u := D.toEval (S.evaluation u)
  bounds := D.toDifferentiatedBounds S.bounds

variable (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)

/-- The plans of the restricted core: old plans of cut requests. -/
def restrictedPlan (R : PacketRequest m n k b) : PlannedPacketRequest D.core R where
  working := (plan (D.cut R)).working
  refines := packetRequest_refines_trans (D.refines_cut R) (plan (D.cut R)).refines
  comparisons := (plan (D.cut R)).comparisons
  comparisons_clockFree := (plan (D.cut R)).comparisons_clockFree
  buffer_requests := (plan (D.cut R)).buffer_requests
  safe_interval := (plan (D.cut R)).safe_interval
  collar_window := (plan (D.cut R)).collar_window
  truncation := (plan (D.cut R)).truncation
  truncation_terms := (plan (D.cut R)).truncation_terms
  child_use := (plan (D.cut R)).child_use
  backgroundTruncation := (plan (D.cut R)).backgroundTruncation
  backgroundTruncation_terms := (plan (D.cut R)).backgroundTruncation_terms
  background_child_use := (plan (D.cut R)).background_child_use

theorem restrictedPlan_working (R : PacketRequest m n k b) :
    (D.restrictedPlan plan R).working = (plan (D.cut R)).working := rfl

/-- Flag atom evaluations of the restricted core are those of the old core. -/
def ofFlagAtomEval {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation D.core T) : PacketFlagAtomEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value

/-- Coherence of the old core restricts. -/
theorem restrictedCoherence {order : ℕ} (H : PacketCoherence C order plan) :
    PacketCoherence D.core order (D.restrictedPlan plan) where
  identifies := by
    intro R R' ι ι' A A' E E' hA hA'
    obtain ⟨H₁, H₂, h₁, h₂, hid⟩ := H.identifies (D.cut R) (D.cut R') ι ι' A A'
      (fun i => D.ofEval (E i)) (fun i => D.ofEval (E' i)) hA hA'
    refine ⟨H₁, H₂, h₁, h₂, ?_⟩
    intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    have h := hid i i' z (D.ofAtom a)
    cases a <;> exact h ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  identifies_flag := by
    intro R R' ι ι' A A' E E' hA hA'
    obtain ⟨H₁, H₂, h₁, h₂, hid⟩ := H.identifies_flag (D.cut R) (D.cut R') ι ι' A A'
      (fun i => D.ofFlagAtomEval (E i)) (fun i => D.ofFlagAtomEval (E' i)) hA hA'
    refine ⟨H₁, H₂, h₁, h₂, ?_⟩
    intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    cases a with
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'

/-- Availability of the old core restricts. -/
def restrictedAvailability (V : PacketAvailability C plan) :
    PacketAvailability D.core (D.restrictedPlan plan) where
  History := V.History
  state h := D.toState (V.state h)
  free_rules := V.free_rules
  next := V.next
  requested := V.requested
  compatible := V.compatible
  initial_joins R := V.initial_joins (D.cut R)
  extension_joins := V.extension_joins
  clock_expression := V.clock_expression
  gap_expressions := V.gap_expressions
  same_path := V.same_path
  anchor := V.anchor
  lifts := V.lifts
  joins := V.joins
  join_collars := V.join_collars
  collar_window := V.collar_window
  through_anchors := by
    intro R T
    obtain ⟨I, history, hh⟩ := V.through_anchors (D.cut R) (D.ofTargets T)
    exact ⟨D.toTests I, history, hh⟩

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
