import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
/-! # Anchor tests and histories on one more layer of fixed item domains

The tests, their geometry and every history choice of a core are kept when fixed item
domains are added to it. The core is a variable, so a copy compares one layer only.

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313,704–794.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.ItemGuard
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Forget one layer of item domains on a target sequence. -/
def sourceTargets (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTargets (itemGuardCore C X) R) : PacketTargets C R :=
  { T with }

/-- The target points are literally the same. -/
theorem sourceTargets_point (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTargets (itemGuardCore C X) R) :
    (sourceTargets C X T).point = T.point := rfl

/-- Copy independent anchor tests to one more layer of item domains. -/
def anchorCopy (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions) :
    IndependentAnchorTests T expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation := fun q => itemGuardEvaluation C X (I.evaluation q)
  comparisons := I.comparisons
  coverage := I.coverage
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

theorem anchorCopy_subsequence (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions) :
    (anchorCopy C X I).subsequence = I.subsequence := rfl

theorem anchorCopy_family (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions) :
    (anchorCopy C X I).family = I.family := rfl

theorem anchorCopy_lift (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions) (q : ℕ) :
    ((anchorCopy C X I).evaluation q).lift = (I.evaluation q).lift := rfl

/-- After two layers the evaluations are the doubly copied evaluations of the original tests. -/
theorem anchorCopyTwice_evaluation (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore (itemGuardCore C X) Y) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X (sourceTargets (itemGuardCore C X) Y T)) expressions) :
    HEq (anchorCopy (itemGuardCore C X) Y (anchorCopy C X I)).evaluation
      (fun q => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (I.evaluation q))) := by
  change HEq (fun q => itemGuardEvaluation (itemGuardCore C X) Y ((anchorCopy C X I).evaluation q)) _
  exact HEq.rfl

def anchorCopy_geometry (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions)
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (anchorCopy C X I) :=
  G.ofSameGeometry (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) le_rfl

theorem anchorCopy_profile (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions)
    (profile : OrdinaryAnchorProfileData I) :
    Nonempty (OrdinaryAnchorProfileData (anchorCopy C X I)) :=
  ordinaryAnchorProfileData_transport I (anchorCopy C X I) profile rfl rfl
    (fun _ _ _ => Set.Subset.rfl) (fun _ => le_rfl) (fun _ => rfl)
    (fun _ => le_rfl) profile.values

def anchorCopy_bounds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions)
    (B : DifferentiatedPacketBounds I.family I.evaluation) :
    DifferentiatedPacketBounds (anchorCopy C X I).family (anchorCopy C X I).evaluation :=
  differentiatedBounds C X B

theorem anchorCopy_growth (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (itemGuardCore C X) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (sourceTargets C X T) expressions)
    {J : PacketRequest m n k b} {g : ℝ} (label : PacketLabelGrowth I.family I.evaluation J g) :
    PacketLabelGrowth (anchorCopy C X I).family (anchorCopy C X I).evaluation J g :=
  growth C X label

/-- Copy an availability to one more layer of item domains, with a chosen bound of every
copied state. Its histories, later choices, requests, tests, lifts and target sequences
are the same. Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:46–77,95–127. -/
def availabilityWith (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (bounds : ∀ h, DifferentiatedPacketBounds (V.state h).family
      (fun i => itemGuardEvaluation C X ((V.state h).evaluation i))) :
    PacketAvailability (itemGuardCore C X) (fun R => itemGuardPlan X (plan R)) where
  History := V.History
  state := fun h => {
    request := (V.state h).request
    family := (V.state h).family
    evaluation := fun i => itemGuardEvaluation C X ((V.state h).evaluation i)
    bounds := bounds h }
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
    obtain ⟨I, history, tests⟩ := V.through_anchors R (sourceTargets C X T)
    exact ⟨anchorCopy C X I, history, tests⟩

/-- Copy an availability to one more layer of item domains, with the copied bound of
every state. Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:46–77,95–127. -/
def availability (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan) :
    PacketAvailability (itemGuardCore C X) (fun R => itemGuardPlan X (plan R)) :=
  availabilityWith C X V (fun h => differentiatedBounds C X (V.state h).bounds)

/-- Copy an availability to two more layers of item domains, with a chosen bound of every
doubly copied state. Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:46–77,95–127. -/
def availabilityTwice (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (bounds : ∀ S : PacketPathState C, DifferentiatedPacketBounds S.family
      (fun i => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (S.evaluation i)))) :
    PacketAvailability (itemGuardCore (itemGuardCore C X) Y)
      (fun R => itemGuardPlan Y (itemGuardPlan X (plan R))) :=
  availabilityWith (itemGuardCore C X) Y (availability C X V) (fun h => bounds (V.state h))

/-- A copied state has the request, test and lift of the original state. -/
theorem availabilityWith_member (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (bounds : ∀ h, DifferentiatedPacketBounds (V.state h).family
      (fun i => itemGuardEvaluation C X ((V.state h).evaluation i)))
    (h : V.History) {R : PacketRequest m n k b} {T : PacketTest F n b R} {T₀ : PacketTest F n b R}
    (E : PacketEvaluation C T₀)
    (hq : (V.state h).request = R ∧ HEq ((V.state h).family.test ()) T ∧
      ((V.state h).evaluation ()).lift = E.lift) :
    ((availabilityWith C X V bounds).state h).request = R ∧
      HEq (((availabilityWith C X V bounds).state h).family.test ()) T ∧
      (((availabilityWith C X V bounds).state h).evaluation ()).lift = (itemGuardEvaluation C X E).lift :=
  hq

theorem availability_member (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (h : V.History) {R : PacketRequest m n k b} {T : PacketTest F n b R} {T₀ : PacketTest F n b R}
    (E : PacketEvaluation C T₀)
    (hq : (V.state h).request = R ∧ HEq ((V.state h).family.test ()) T ∧
      ((V.state h).evaluation ()).lift = E.lift) :
    ((availability C X V).state h).request = R ∧
      HEq (((availability C X V).state h).family.test ()) T ∧
      (((availability C X V).state h).evaluation ()).lift = (itemGuardEvaluation C X E).lift :=
  availabilityWith_member C X V (fun h => differentiatedBounds C X (V.state h).bounds) h E hq

/-- A doubly copied state has the request, test and lift of the original state. -/
theorem availabilityTwice_member (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (bounds : ∀ S : PacketPathState C, DifferentiatedPacketBounds S.family
      (fun i => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (S.evaluation i))))
    (h : (availability C X V).History) {R : PacketRequest m n k b} {T : PacketTest F n b R} {T₀ : PacketTest F n b R}
    (E : PacketEvaluation C T₀)
    (hq : (V.state h).request = R ∧ HEq ((V.state h).family.test ()) T ∧
      ((V.state h).evaluation ()).lift = E.lift) :
    ((availabilityTwice C X Y V bounds).state h).request = R ∧
      HEq (((availabilityTwice C X Y V bounds).state h).family.test ()) T ∧
      (((availabilityTwice C X Y V bounds).state h).evaluation ()).lift =
        (itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X E)).lift :=
  availabilityWith_member (itemGuardCore C X) Y (availability C X V) (fun h => bounds (V.state h)) h
    (itemGuardEvaluation C X E) (availability_member C X V h E hq)

/-- The doubly copied availability keeps every history and every later choice of the copy
with one layer. -/
theorem availabilityTwice_retains (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan)
    (bounds : ∀ S : PacketPathState C, DifferentiatedPacketBounds S.family
      (fun i => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (S.evaluation i)))) :
    let V' := availabilityTwice C X Y V bounds
    let V₀ := availability C X V
    V'.History = V₀.History ∧
      ∃ projection : V'.History → V₀.History,
        Function.Bijective projection ∧
        (∀ h, (V'.state h).request = (V₀.state (projection h)).request ∧
          HEq (V'.state h).family (V₀.state (projection h)).family ∧
          HEq (V'.state h).evaluation
            (fun u => itemGuardEvaluation (itemGuardCore C X) Y ((V₀.state (projection h)).evaluation u))) ∧
        ∀ h (R' : PacketRequest m n k b)
          (hr : LaterRequestExtension (V'.state h).request R')
          (hr₀ : LaterRequestExtension (V₀.state (projection h)).request R')
          (held : HeldDemandsKept (V'.state h).request R')
          (held₀ : HeldDemandsKept (V₀.state (projection h)).request R'),
          projection (V'.next h R' hr held) = V₀.next (projection h) R' hr₀ held₀ :=
  ⟨rfl, fun h => h, Function.bijective_id, fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩, fun _ _ _ _ _ _ => rfl⟩

/-- The chart of a core, read on the core with one more layer of item domains: the real domain,
scales and backgrounds are the same. Source: 04-calculus.tex:36–57,223–241. -/
def carrier (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) (V : FamilyCarrier C) :
    FamilyCarrier (itemGuardCore C X) :=
  V.transfer (itemGuardCore C X) (fun _ inside => inside) (fun _ _ => rfl) fun _ _ => rfl

theorem carrier_admitted (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) (V : FamilyCarrier C)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι} {reserve : ℝ}
    (admission : FamilyAdmittedAt (carrier C X V) T reserve) : FamilyAdmittedAt V T reserve := admission

end Hilbert16.FramePolynomial.ItemGuard
