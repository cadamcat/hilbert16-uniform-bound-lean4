import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-!
# Angular positive estimates asked by a request

The forward targets of a member may begin at any fixed backstep before its working anchor, instead of the backstep of
its own request. Fixed backsteps are available: a later request keeps the earlier backstep as a fixed distance before
its anchors. A request asks the angular estimates for its own derivative words, at every band, at the forward targets
a lead beyond the backstep of the working request. The lead and the constants of the estimates depend only on the
controls of the family (`FamilyControls`) and are chosen before it; the thresholds from which the estimates hold are
chosen with the family and the response. At each retained join a request asks the gap of the band as a zero-prefix
transition.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,197–205,494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A band after the retained joins of a request: every retained join lies at or before it.
Source: `03-separation.tex:132–141,263–265`. -/
def _root_.Hilbert16.Blueprint.PacketRequest.AfterJoins (R : PacketRequest m n k b) (j : Fin m) : Prop :=
  ∀ q ∈ R.retainedJoins, q ≤ j

/-- One request refines another apart from the angles: the second keeps the demands, joins, side weight, orders and
backstep of the first and its ordinary room lies in that of the first, but its angles may be wider. A lifted test
through a point serves at any angles below the ceiling, so a demand may carry wider angles than the request it answers.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
structure _root_.Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles (A B : PacketRequest m n k b) : Prop where
  labels : A.labels ⊆ B.labels
  joins : A.retainedJoins ⊆ B.retainedJoins
  words : A.derivatives ⊆ B.derivatives
  uses : ∀ u ∈ A.domainUses, u ∈ B.domainUses
  side : A.minimumSideWeight ≤ B.minimumSideWeight
  transitions : ∀ t ∈ A.transitions, t ∈ B.transitions
  normalizations : A.normalizations ⊆ B.normalizations
  jet : A.jetOrder ≤ B.jetOrder
  taylor : A.taylorOrder ≤ B.taylorOrder
  backstep : A.backstep ≤ B.backstep
  smaller : B.ordinary.smaller ⊆ A.ordinary.smaller
  larger : B.ordinary.larger ⊆ A.ordinary.larger
  named : ∀ U ∈ A.ordinaryDomainRequirements, U ∈ B.ordinaryDomainRequirements

theorem _root_.Hilbert16.Blueprint.PacketRequest.Refines.exceptAngles {A B : PacketRequest m n k b}
    (h : A.Refines B) : A.RefinesExceptAngles B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem _root_.Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles.trans_refines {A B C : PacketRequest m n k b}
    (h : A.RefinesExceptAngles B) (next : B.Refines C) : A.RefinesExceptAngles C :=
  let g := next.exceptAngles
  ⟨h.labels.trans g.labels, h.joins.trans g.joins, h.words.trans g.words, fun u hu => g.uses u (h.uses u hu),
    h.side.trans g.side, fun t ht => g.transitions t (h.transitions t ht), h.normalizations.trans g.normalizations,
    h.jet.trans g.jet, h.taylor.trans g.taylor, h.backstep.trans g.backstep, g.smaller.trans h.smaller,
    g.larger.trans h.larger, fun U hU => g.named U (h.named U hU)⟩

/-- With the angles in order, a refinement apart from the angles is a refinement. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles.refines {A B : PacketRequest m n k b}
    (h : A.RefinesExceptAngles B) (angles : ∀ j, B.maximumJoinEpsilon j ≤ A.maximumJoinEpsilon j) : A.Refines B :=
  ⟨h.labels, h.joins, h.words, h.uses, h.side, angles, h.transitions, h.normalizations, h.jet, h.taylor, h.backstep,
    h.smaller, h.larger, h.named⟩

/-- A forward target of a member from a given backstep before its working anchor.
Source: `04-calculus.tex:40–43,101–109`. -/
def ForwardTargetFrom {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (back : ℝ)
    (far : RateThreshold m) (i : ι) (z : ℂ) : Prop :=
  (A.test i).workingAnchor - back ≤ z.re ∧ RateReady A.threshold (A.test i).path z.re ∧ far.Ready (A.test i).path z.re

theorem forwardTargetFrom_backstep {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (far : RateThreshold m) (i : ι) (z : ℂ) : ForwardTargetFrom A R.backstep far i z ↔ ForwardTarget A far i z :=
  Iff.rfl

theorem ForwardTargetFrom.mono {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {back back' : ℝ} (smaller : back' ≤ back) {far : RateThreshold m} {i : ι} {z : ℂ}
    (target : ForwardTargetFrom A back' far i z) : ForwardTargetFrom A back far i z :=
  ⟨by linarith [target.1], target.2.1, target.2.2⟩

/-- The response is started and its threshold is ready at the forward targets from a given backstep.
Source: `04-calculus.tex:40–43,101–122`. -/
def ResponseAtTargetsFrom (back : ℝ) {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (far : RateThreshold m) : Prop :=
  ∀ i (z : ℂ), ForwardTargetFrom A back far i z →
    ((A.test i).workingAnchor - back < z.re → ∀ sign j, ((O.family.test i).geometry.room sign j).start < z.re) ∧
    O.bounds.threshold.Ready (O.family.test i).path z.re

/-- The controls of a controlled family: a common bound, the polylog and buffer exponents, the floors of the entering
starts and of the path anchors, the side weight and the join angles of the rooms, the rate and gap comparisons of the
threshold, the error modulus of the flags, the moduli of the small jets, a modulus of the cap comparisons, the modulus of
the slow forward jets, the constant of the ordinary Taylor control, and the constants of the vertical drift and of the
Taylor remainder of the ordinary tests on the rooms. Every clause of a family
within the controls is a clause on each member with these controls. The growth of the ordinary derivative on the rooms
follows from the Taylor remainder, the common bound and the buffer exponent (`RateFamily.exists_derivative_bound`), so it
is not among them.
Source: `03-separation.tex:36–54,91–101,191–204`; `04-calculus.tex:34–62,746–786`; `02-flags.tex:305–322,581–634,793–830`. -/
structure FamilyControls (m : ℕ) where
  /-- A bound of the common bound of the family. -/
  common : ℝ
  /-- A bound of the polylog exponents. -/
  polylog : ℕ
  /-- A bound of the buffer exponents. -/
  buffer : ℕ
  /-- A floor of the entering starts, as `ControlledPacketTests.startFloor`. -/
  start : ℝ
  /-- A floor of the path anchors, as `ControlledPacketTests.anchorFloor`. -/
  anchor : ℝ
  /-- The side weight and the join angles of the rooms. -/
  angles : AngularParameters m
  /-- The rate and gap comparisons of the threshold. -/
  threshold : RateThreshold m
  /-- A bound of the error modulus of the flags. -/
  error : VanishingModulus
  /-- Bounds of the moduli of the small jets, for each window length. -/
  smallJets : ℝ → VanishingModulus
  /-- The start of the cap comparisons at each accuracy. -/
  cap : ℝ → ℝ
  /-- One modulus of the positive-order jets of the ordinary references on the whole forward range. -/
  slow : VanishingModulus
  /-- The constant of the ordinary Taylor control (`OrdinaryTaylorControl`): of the real jets up to the Taylor order on the
  forward range and of the Taylor comparison on the regions. Its small jets are below `smallJets`. -/
  jets : ℝ
  /-- The constant of the vertical drift of the ordinary values. -/
  drift : ℝ
  /-- The constant of the Taylor remainder of the ordinary tests. -/
  taylor : ℝ

/-- The cap comparisons of the members (`FamilyCapControl`) from a given start at each accuracy. -/
def FamilyCapControlWith {R : PacketRequest m n k b} {ι : Type} (test : ι → PacketTest F n b R) (U : ℝ → ℝ) : Prop :=
  ∀ d e c : Fin m, e.val = d.val + 1 → e < c → LeadingChild F d c →
    (∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) →
    ∀ ε : ℝ, 0 < ε → ∀ i u, U ε ≤ u → (test i).workingAnchor - R.backstep ≤ u →
      (test i).path.referenceLog e u - (test i).path.referenceLog c u ≤
        ε * Real.exp ((test i).path.referenceLog c u) ∧
      (test i).path.rate e u - (test i).path.rate c u ≤
        ε * Real.exp ((test i).path.referenceLog c u) * (test i).path.rate c u

theorem FamilyCapControlWith.capControl {R : PacketRequest m n k b} {ι : Type} {test : ι → PacketTest F n b R}
    {U : ℝ → ℝ} (h : FamilyCapControlWith test U) : Blueprint.FamilyCapControl test :=
  fun d e c next before leading free ε positive => ⟨U ε, h d e c next before leading free ε positive⟩

/-- Linear vertical drift of the ordinary values on the rooms (`OrdinaryRoomDrift`) at a given constant. -/
def OrdinaryRoomDriftWith {R : PacketRequest m n k b} {ι : Type} (test : ι → PacketTest F n b R) (C : ℝ) : Prop :=
  ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((test i).geometry.room sign j).domain → (test i).workingAnchor - R.backstep ≤ z.re →
    |z.im| ≤ 1 →
    ‖(test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)‖ ≤ C * |z.im|

theorem OrdinaryRoomDriftWith.drift {R : PacketRequest m n k b} {ι : Type} {test : ι → PacketTest F n b R} {C : ℝ}
    (h : OrdinaryRoomDriftWith test C) : OrdinaryRoomDrift test :=
  ⟨C, h⟩

/-- The differentiated Taylor comparison of the ordinary tests on the rooms (`OrdinaryDerivativeTaylor`) at a given
constant. -/
def OrdinaryDerivativeTaylorWith {N : ℕ} {ι : Type} (ordinary : ι → OrdinaryTest n b N)
    (rooms : ι → Bool → Fin m → Set ℂ) (M : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ i sign band j (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ rooms i sign band →
    (∀ p : ℕ, 1 ≤ p → p ≤ max 1 M →
      ‖realJet p (fun x => ((ordinary i).real_reference x j : ℂ)) u‖ ≤ K) ∧
    ∀ q p : ℕ, q ≤ max 1 M → 1 ≤ p → p ≤ q →
      ‖realJet p (fun y => (ordinary i).value ((u : ℂ) + Complex.I * y) j) v -
        realJet p (realTaylor q (fun x => ((ordinary i).real_reference x j : ℂ)) u) v‖ ≤
          K * |v| ^ (q + 1 - p)

theorem OrdinaryDerivativeTaylorWith.taylor {N : ℕ} {ι : Type} {ordinary : ι → OrdinaryTest n b N}
    {rooms : ι → Bool → Fin m → Set ℂ} {M : ℕ} {K : ℝ} (h : OrdinaryDerivativeTaylorWith ordinary rooms M K) :
    OrdinaryDerivativeTaylor ordinary rooms M :=
  ⟨K, h⟩

/-- A controlled family within the controls: its common bound, polylog and buffer exponents and floors are at most
theirs, its request asks at most their side weight and its rooms are the angular rooms at their angular parameters, its
rate and gap comparisons are theirs, its flag errors and small jets are below their moduli, its members meet the cap
comparisons from their start, it is slow on its whole forward range at their modulus (`SlowForward`), its members are
explicit from their working starts (`ExplicitPath`, a clause on each member without a constant), its members have the
consecutive floor ready after their common starts (`FloorAfterStarts`, without a constant), the buffer powers of its
members are at most eight (fixed with the angular rooms before the family), it has an ordinary
Taylor control to the Taylor order of its request at their constant and below their moduli of the small jets, and its
ordinary tests drift and have Taylor remainders at their constants on the rooms.
Source: `03-separation.tex:36–54,191–204`; `04-calculus.tex:34–62,46–49,746–786`;
`02-flags.tex:288–336,429–487,581–634,603–612,793–830`. -/
structure _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinControls {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (K : FamilyControls m) : Prop where
  common : A.commonBound ≤ K.common
  polylog : A.polylogBound ≤ K.polylog
  buffer : A.bufferBound ≤ K.buffer
  start : A.startFloor ≤ K.start
  anchor : A.anchorFloor ≤ K.anchor
  side : R.minimumSideWeight ≤ K.angles.side
  rooms : ∀ i, (A.test i).InAngularRoomsAt K.angles
  rates : ∀ e, e ∈ K.threshold.comparisons ↔ e ∈ A.threshold.comparisons ∧ RateGapExpression e.1
  error : ∀ u, A.geometry_error.value u ≤ K.error.value u
  smallJets : ∀ L u, (A.smallJets L).value u ≤ (K.smallJets L).value u
  cap : FamilyCapControlWith A.test K.cap
  slow : ∀ i j a, 0 < a → a ≤ R.taylorOrder → ∀ u : ℝ, (A.test i).workingAnchor - R.backstep ≤ u →
    ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ K.slow.value u
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)
  floor : FloorAfterStarts A
  buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8
  jets : ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ K.jets ∧
    ∀ L u, (T.smallJets L).value u ≤ (K.smallJets L).value u
  drift : OrdinaryRoomDriftWith A.test K.drift
  taylor : OrdinaryDerivativeTaylorWith (fun i => (A.test i).ordinary)
    (fun i sign j => ((A.test i).geometry.room sign j).domain) R.taylorOrder K.taylor

/-- A family within controls lies in the angular rooms of its request. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinControls.inAngularRooms {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {K : FamilyControls m} (h : A.WithinControls K) :
    A.InAngularRooms :=
  ⟨K.angles, h.side, h.rooms⟩

/-- The lead and the constants of the angular estimates, chosen with the controls of the family before the family:
a lead `L ≥ 0` beyond the backstep of the working request, a bound `M > 0`, a decay `p > 0`, and for each derivative word
and each accuracy of its limit, or of its free decay at a weight, a lead. The thresholds from which the estimates hold
are chosen with the family and the response.
Source: `03-separation.tex:91–101`; `04-calculus.tex:40–43,540–605`. -/
structure AngularLeads (n k : ℕ) where
  lead : ℝ
  bound : ℝ
  decay : ℝ
  /-- The lead of the limit of a word at an accuracy. -/
  limitLead : List (ComplexDerivativeSlot (n + k)) → ℝ → ℝ
  /-- The lead of the free decay of a word in a free coordinate, at a weight and an accuracy. -/
  freeLead : List (ComplexDerivativeSlot (n + k)) → Fin k → ℝ → ℝ → ℝ
  lead_nonneg : 0 ≤ lead
  bound_pos : 0 < bound
  decay_pos : 0 < decay
  limitLead_nonneg : ∀ word η, 0 ≤ limitLead word η
  freeLead_nonneg : ∀ word l weight η, 0 ≤ freeLead word l weight η

/-- The angular positive estimates of `TargetAngularPacketBounds` which a request asks of a response at a later working
request: for its derivative words, at every band, at the forward targets which lie the lead of `leads` beyond the
backstep of the working request, with the bound and the decay of `leads`, and for the limits and the free decays at the
leads of `leads` for their accuracies. The leads and constants are given before the family; only the thresholds from
which the estimates hold are chosen with the family and the response, uniformly as the anchors recede.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,197–205,540–605`. -/
def TargetAngularPacketBoundsFrom (asked : PacketRequest m n k b) (leads : AngularLeads n k) {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  let limit := (C.coefficient true 0).value
  ∃ far : RateThreshold m, CommonFar tests far ∧
    ResponseAtTargetsFrom (R.backstep - leads.lead) O far ∧
    (∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTargetFrom tests (R.backstep - leads.lead) far i z → z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ i sign (j : Fin m), ∀ z, z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTargetFrom tests (R.backstep - leads.lead) far i z →
      ∀ h : j.val + 1 < m, z ∈ (O.evaluation i).domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩) ∧
    (∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTargetFrom tests (R.backstep - leads.lead) far i z →
        ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ leads.bound) ∧
    (∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ H : RateThreshold m, CommonFar tests H ∧
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom tests (R.backstep - leads.limitLead word η) far i z → H.Ready (tests.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension limit) ((O.family.test i).input z)‖ ≤ η) ∧
    (∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ H : RateThreshold m, CommonFar tests H ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom tests (R.backstep - leads.freeLead word l weight η) far i z →
          H.Ready (tests.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η) ∧
    ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTargetFrom tests (R.backstep - leads.lead) far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) limit sign j word z‖ ≤ leads.bound * Real.exp
          (-leads.decay * (((O.family.test i).geometry.determination sign j).scale j z).re)

/-- The cleaned transitions of `TargetCleanedTransitions` which the request of the cuts asks: for its derivative words,
at every band, on the fringes at the forward targets which lie the lead of `leads` beyond the backstep of the working
request, with the bound of `leads`. The lead and the bound are given before the family; only the threshold from which
the transitions hold is chosen with the family and the response.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,101–109,494–537`. -/
def TargetCleanedTransitionsFrom {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
    (cut : CleanupTruncations C R) (leads : AngularLeads n k) {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  ∃ far : RateThreshold m, CommonFar tests far ∧
    ResponseAtTargetsFrom (W.backstep - leads.lead) O far ∧
    ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (hzero : t.prefixValues = 0), ∀ i,
      let region := {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe |
        ForwardTargetFrom tests (W.backstep - leads.lead) far i z}
      ∃ V : FormulaEvaluation (O.evaluation i) (cleanedTransitionFormula C t (cut t ht hzero).terms) region,
        ∀ word ∈ R.derivatives, ∀ z ∈ region,
          ‖V.jet word z‖ ≤ leads.bound * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- A request asks a zero-prefix transition with a positive budget at its last retained join, for both signs.
Source: `04-calculus.tex:494–537,571–573`. -/
def GapTransitionsAtLastJoin (R : PacketRequest m n k b) : Prop :=
  ∀ sign, ∀ j ∈ R.retainedJoins, R.AfterJoins j →
    ∃ t ∈ R.transitions, t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget

#print axioms ForwardTargetFrom
#print axioms Hilbert16.Blueprint.PacketRequest.RefinesExceptAngles.trans_refines
#print axioms ForwardTargetFrom.mono
#print axioms ResponseAtTargetsFrom
#print axioms OrdinaryRoomDriftWith.drift
#print axioms OrdinaryDerivativeTaylorWith.taylor
#print axioms FamilyCapControlWith.capControl
#print axioms Hilbert16.Blueprint.ControlledPacketTests.WithinControls.inAngularRooms
#print axioms TargetAngularPacketBoundsFrom
#print axioms TargetCleanedTransitionsFrom
#print axioms GapTransitionsAtLastJoin

end Hilbert16.CleanRoom
