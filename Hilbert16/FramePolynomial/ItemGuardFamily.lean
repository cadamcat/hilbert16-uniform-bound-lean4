import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
/-! # Selected families on more layers of fixed item domains

A selected family of histories, its growth, its certificate and its member states are
kept when a layer of fixed item domains is added to the core. The core is a variable, and
the copies to two layers are compositions of the copies to one.

Source: 03-separation.tex:78–112,1211–1354; 04-calculus.tex:34–77,95–127,288–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.ItemGuard
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section OneLayer

variable (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan}
  (bounds : ∀ h, DifferentiatedPacketBounds (V.state h).family
    (fun i => itemGuardEvaluation C X ((V.state h).evaluation i)))

/-- The copied availability has the original label growth on every state. -/
theorem availabilityWith_growth {g : PacketRequest m n k b → ℝ} (states : AvailabilityLabelGrowth V g) :
    AvailabilityLabelGrowth (availabilityWith C X V bounds) g :=
  fun h J hJ => growth C X (states h J hJ)

/-- Copy a selected family to one more layer of item domains: the tests, histories, controls
and rate are the same. Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
def family {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    SelectedHistoryFamily (availabilityWith C X V bounds) c R where
  family := S.family
  evaluation := fun q => itemGuardEvaluation C X (S.evaluation q)
  bounds := differentiatedBounds C X S.bounds
  history := S.history
  request := S.request
  tests := S.tests
  lifts := S.lifts
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

theorem family_labelGrowth {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {g : PacketRequest m n k b → ℝ} (hS : S.LabelGrowth g) : (family C X bounds S).LabelGrowth g :=
  fun J hJ => growth C X (hS J hJ)

theorem family_growthAt {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {K : PacketRequest m n k b} {g : PacketRequest m n k b → ℝ} (hS : S.GrowthAt K g) :
    (family C X bounds S).GrowthAt K g :=
  fun J hJ => ⟨growth C X (hS J hJ).1, fun q => growth C X ((hS J hJ).2 q)⟩

/-- A transported certificate reads the tests and histories of a family, which the copy
keeps, and its label growth. Source: 03-separation.tex:91–112,1211–1287,1335–1354. -/
theorem family_certificate {Tag' : Type} {n' k' : ℕ} {F' : FlagSignature m k'} {b' : Space n'}
    {C' : PacketCore Tag' F' n' b'} {plan' : ∀ R : PacketRequest m n' k' b', PlannedPacketRequest C' R}
    {V' : PacketAvailability C' plan'} (U : UniformForwardAnchorProduction C' plan' V')
    (base : V.History → V'.History) {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {g : PacketRequest m n k b → ℝ} (hS : U.TransportCertificate base c g R S) :
    U.TransportCertificate (V' := availabilityWith C X V bounds) base c g R (family C X bounds S) :=
  ⟨hS.1, family_labelGrowth C X bounds S hS.2⟩

/-- Every member state of the copied family is the copy of the original member state. -/
theorem family_state {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ)
    {B : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q)}
    (hq : V.state (S.history q) = {
      request := R
      family := S.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S.evaluation q
      bounds := B }) :
    ∃ B' : DifferentiatedPacketBounds ((family C X bounds S).family.reindex (fun _ : Unit => q))
        (fun _ => (family C X bounds S).evaluation q),
      (availabilityWith C X V bounds).state ((family C X bounds S).history q) = {
        request := R
        family := (family C X bounds S).family.reindex (fun _ : Unit => q)
        evaluation := fun _ => (family C X bounds S).evaluation q
        bounds := B' } := by
  change ∃ B' : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q))
      (fun _ => itemGuardEvaluation C X (S.evaluation q)),
    ({ request := (V.state (S.history q)).request
       family := (V.state (S.history q)).family
       evaluation := fun i => itemGuardEvaluation C X ((V.state (S.history q)).evaluation i)
       bounds := bounds (S.history q) } : PacketPathState (itemGuardCore C X)) = _
  generalize bounds (S.history q) = B₁
  revert B₁
  rw [hq]
  exact fun B₁ => ⟨B₁, rfl⟩

theorem family_family {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    (family C X bounds S).family = S.family := rfl

theorem family_history {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ) :
    (family C X bounds S).history q = S.history q := rfl

theorem family_lift {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ) :
    ((family C X bounds S).evaluation q).lift = (S.evaluation q).lift := rfl

theorem family_evaluation {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    HEq (family C X bounds S).evaluation (fun q => itemGuardEvaluation C X (S.evaluation q)) := HEq.rfl

theorem family_bounds {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    HEq (family C X bounds S).bounds (differentiatedBounds C X S.bounds) := HEq.rfl

/-- Copy a whole finite path state, with its own differentiated bound. -/
def pathState (P : PacketPathState C) : PacketPathState (itemGuardCore C X) where
  request := P.request
  family := P.family
  evaluation := fun i => itemGuardEvaluation C X (P.evaluation i)
  bounds := differentiatedBounds C X P.bounds

/-- When every member state is the restriction of the common family, the copied states are the
restrictions of the copied family, with the restrictions of its common bound. -/
theorem family_pathState {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ)
    (hq : V.state (S.history q) = {
      request := R
      family := S.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S.evaluation q
      bounds := S.bounds.reindex (fun _ : Unit => q) }) :
    pathState C X (V.state (S.history q)) = {
      request := R
      family := (family C X bounds S).family.reindex (fun _ : Unit => q)
      evaluation := fun _ => (family C X bounds S).evaluation q
      bounds := (family C X bounds S).bounds.reindex (fun _ : Unit => q) } := by
  rw [hq]
  rfl

/-- The copy of an exact family is exact. -/
theorem family_exact {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (hS : S.Exact) : (family C X bounds S).Exact :=
  fun q => (hS q).elim fun _ hq => family_state C X bounds S q hq

/-- A family aimed at the targets of the original core is aimed at the same targets of the
copied core: the input, the tagged lift, the slow strips and the scalar profile are kept.
Source: 03-separation.tex:78–112,1131–1166; 04-calculus.tex:704–794. -/
theorem family_aimed {c : ℝ} {R R₀ : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (T : PacketTargets (itemGuardCore C X) R₀) (σ : ℕ → ℕ) (time : ℕ → ℂ) (center : ℕ → ℝ)
    (h : (∀ q, (S.family.test q).input (time q) = fun j => ((sourceTargets C X T).point (σ q) j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = (sourceTargets C X T).lift (σ q)) ∧
      S.SlowStrips ∧
      S.SlowValueOffsetProfile (fun q i => (sourceTargets C X T).point (σ q) (Fin.castAdd k i)) center) :
    (∀ q, ((family C X bounds S).family.test q).input (time q) = fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, ((family C X bounds S).evaluation q).lift true (itemGuardCore C X).firstBand = T.lift (σ q)) ∧
      (family C X bounds S).SlowStrips ∧
      (family C X bounds S).SlowValueOffsetProfile (fun q i => T.point (σ q) (Fin.castAdd k i)) center :=
  h

/-- Forget one layer of item domains on a regime witness. -/
def sourceRegime (A : PacketRegimeWitness (itemGuardCore C X)) : PacketRegimeWitness C := { A with }

/-- Read targets of the original core on the core with one more layer of item domains. -/
def guardTargets {R : PacketRequest m n k b} (T : PacketTargets C R) :
    PacketTargets (itemGuardCore C X) R := { T with }

/-- A successor of the original family is a successor of the copied family: paths, common
anchor shift, lifts and retained joins are the same.
Source: 03-separation.tex:91–105,911–919,1211–1287. -/
theorem family_successor {c shift : ℝ} {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily V c R) (S' : SelectedHistoryFamily V c R')
    (h : S.Successor shift S') : (family C X bounds S).Successor shift (family C X bounds S') := h

theorem family_startFloor {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (h : S.StartFloor) : (family C X bounds S).StartFloor := h

/-- Certified probes of the original core are certified probes of the copied core, on the same
room, targets, lead times, histories and regime subsequence.
Source: 03-separation.tex:91–98,1146–1166,1288–1299,1335–1374; 04-calculus.tex:288–304. -/
theorem family_probeClause {c : ℝ} {g : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V c R → Prop}
    {Certified' : ∀ R : PacketRequest m n k b,
      SelectedHistoryFamily (availabilityWith C X V bounds) c R → Prop}
    (certify : ∀ R S, Certified R S → Certified' R (family C X bounds S))
    {K : Set (ComplexSpace n)} (probes : CertifiedRequestProbeGrowthClause V c g Certified K) :
    CertifiedRequestProbeGrowthClause (availabilityWith C X V bounds) c g Certified' K := by
  intro A p M R₀ hR₀
  obtain ⟨room, isOpen, center, hroom⟩ := probes (sourceRegime C X A) p M R₀ hR₀
  refine ⟨room, isOpen, center, fun t ht hM => ?_⟩
  obtain ⟨R₁, R, S, targets, lead, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    certified, growth, h16, h17⟩ := hroom t ht hM
  exact ⟨R₁, R, family C X bounds S, guardTargets C X targets, lead, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, certify R S certified, family_growthAt C X bounds S growth, h16, h17⟩

end OneLayer

section TwoLayers

variable (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan}

/-- Every stored state of the copy with one layer has, after the second layer, the original
label growth. -/
theorem availability_storedGrowth {g : PacketRequest m n k b → ℝ} (states : AvailabilityLabelGrowth V g)
    (h : (availability C X V).History) (J : PacketRequest m n k b)
    (hJ : J.Refines ((availability C X V).state h).request) :
    PacketLabelGrowth ((availability C X V).state h).family
      (fun u => itemGuardEvaluation (itemGuardCore C X) Y (((availability C X V).state h).evaluation u))
      J (g J) :=
  growth (itemGuardCore C X) Y (availabilityWith_growth C X _ states h J hJ)

variable (bounds : ∀ S : PacketPathState C, DifferentiatedPacketBounds S.family
  (fun i => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (S.evaluation i))))

/-- The doubly copied availability has the original label growth on every state. -/
theorem availabilityTwice_growth {g : PacketRequest m n k b → ℝ} (states : AvailabilityLabelGrowth V g) :
    AvailabilityLabelGrowth (availabilityTwice C X Y V bounds) g :=
  availabilityWith_growth (itemGuardCore C X) Y _ (availabilityWith_growth C X _ states)

/-- Copy a selected family to two more layers of item domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
def familyTwice {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    SelectedHistoryFamily (availabilityTwice C X Y V bounds) c R :=
  family (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h))
    (family C X (fun h => differentiatedBounds C X (V.state h).bounds) S)

theorem familyTwice_labelGrowth {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {g : PacketRequest m n k b → ℝ} (hS : S.LabelGrowth g) :
    (familyTwice C X Y bounds S).LabelGrowth g :=
  family_labelGrowth (itemGuardCore C X) Y _ _ (family_labelGrowth C X _ S hS)

theorem familyTwice_growthAt {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {K : PacketRequest m n k b} {g : PacketRequest m n k b → ℝ} (hS : S.GrowthAt K g) :
    (familyTwice C X Y bounds S).GrowthAt K g :=
  family_growthAt (itemGuardCore C X) Y _ _ (family_growthAt C X _ S hS)

/-- The transported certificate of a family passes to its copy with two more layers. -/
theorem familyTwice_certificate {Tag' : Type} {n' k' : ℕ} {F' : FlagSignature m k'} {b' : Space n'}
    {C' : PacketCore Tag' F' n' b'} {plan' : ∀ R : PacketRequest m n' k' b', PlannedPacketRequest C' R}
    {V' : PacketAvailability C' plan'} (U : UniformForwardAnchorProduction C' plan' V')
    (base : V.History → V'.History) {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    {g : PacketRequest m n k b → ℝ} (hS : U.TransportCertificate base c g R S) :
    U.TransportCertificate (V' := availabilityTwice C X Y V bounds) base c g R
      (familyTwice C X Y bounds S) :=
  family_certificate (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) U base _
    (family_certificate C X (fun h => differentiatedBounds C X (V.state h).bounds) U base S hS)

theorem familyTwice_family {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    (familyTwice C X Y bounds S).family = S.family :=
  (family_family (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) _).trans
    (family_family C X (fun h => differentiatedBounds C X (V.state h).bounds) S)

theorem familyTwice_lift {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ) :
    ((familyTwice C X Y bounds S).evaluation q).lift = (S.evaluation q).lift :=
  (family_lift (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) _ q).trans
    (family_lift C X (fun h => differentiatedBounds C X (V.state h).bounds) S q)

theorem familyTwice_evaluation {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    HEq (familyTwice C X Y bounds S).evaluation
      (fun q => itemGuardEvaluation (itemGuardCore C X) Y (itemGuardEvaluation C X (S.evaluation q))) :=
  family_evaluation (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h))
    (family C X (fun h => differentiatedBounds C X (V.state h).bounds) S)

theorem familyTwice_bounds {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) :
    HEq (familyTwice C X Y bounds S).bounds
      (differentiatedBounds (itemGuardCore C X) Y (differentiatedBounds C X S.bounds)) :=
  family_bounds (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h))
    (family C X (fun h => differentiatedBounds C X (V.state h).bounds) S)

/-- The doubly copied member states are the restrictions of the doubly copied family. -/
theorem familyTwice_pathState {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R) (q : ℕ)
    (hq : V.state (S.history q) = {
      request := R
      family := S.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S.evaluation q
      bounds := S.bounds.reindex (fun _ : Unit => q) }) :
    pathState (itemGuardCore C X) Y (pathState C X (V.state (S.history q))) = {
      request := R
      family := (familyTwice C X Y bounds S).family.reindex (fun _ : Unit => q)
      evaluation := fun _ => (familyTwice C X Y bounds S).evaluation q
      bounds := (familyTwice C X Y bounds S).bounds.reindex (fun _ : Unit => q) } :=
  family_pathState (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h))
    (family C X (fun h => differentiatedBounds C X (V.state h).bounds) S) q
    (family_pathState C X (fun h => differentiatedBounds C X (V.state h).bounds) S q hq)

/-- The doubly copied family is exact when the original one is. -/
theorem familyTwice_exact {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (hS : S.Exact) : (familyTwice C X Y bounds S).Exact :=
  family_exact (itemGuardCore C X) Y _ _ (family_exact C X _ S hS)

/-- A family aimed at the targets of the original core is aimed at the same targets after
two more layers. -/
theorem familyTwice_aimed {c : ℝ} {R R₀ : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (T : PacketTargets (itemGuardCore (itemGuardCore C X) Y) R₀) (σ : ℕ → ℕ) (time : ℕ → ℂ)
    (center : ℕ → ℝ)
    (h : (∀ q, (S.family.test q).input (time q) =
        fun j => ((sourceTargets C X (sourceTargets (itemGuardCore C X) Y T)).point (σ q) j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand =
        (sourceTargets C X (sourceTargets (itemGuardCore C X) Y T)).lift (σ q)) ∧
      S.SlowStrips ∧
      S.SlowValueOffsetProfile (fun q i =>
        (sourceTargets C X (sourceTargets (itemGuardCore C X) Y T)).point (σ q) (Fin.castAdd k i)) center) :
    (∀ q, ((familyTwice C X Y bounds S).family.test q).input (time q) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, ((familyTwice C X Y bounds S).evaluation q).lift true
        (itemGuardCore (itemGuardCore C X) Y).firstBand = T.lift (σ q)) ∧
      (familyTwice C X Y bounds S).SlowStrips ∧
      (familyTwice C X Y bounds S).SlowValueOffsetProfile
        (fun q i => T.point (σ q) (Fin.castAdd k i)) center :=
  family_aimed (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) _ T σ time center
    (family_aimed C X (fun h => differentiatedBounds C X (V.state h).bounds) S _ σ time center h)

theorem familyTwice_successor {c shift : ℝ} {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily V c R) (S' : SelectedHistoryFamily V c R') (h : S.Successor shift S') :
    (familyTwice C X Y bounds S).Successor shift (familyTwice C X Y bounds S') :=
  family_successor (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) _ _
    (family_successor C X (fun h => differentiatedBounds C X (V.state h).bounds) S S' h)

theorem familyTwice_startFloor {c : ℝ} {R : PacketRequest m n k b} (S : SelectedHistoryFamily V c R)
    (h : S.StartFloor) : (familyTwice C X Y bounds S).StartFloor :=
  family_startFloor (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h)) _
    (family_startFloor C X (fun h => differentiatedBounds C X (V.state h).bounds) S h)

/-- Certified probes pass through two more layers of item domains. -/
theorem familyTwice_probeClause {c : ℝ} {g : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V c R → Prop}
    {Certified' : ∀ R : PacketRequest m n k b,
      SelectedHistoryFamily (availabilityTwice C X Y V bounds) c R → Prop}
    (certify : ∀ R S, Certified R S → Certified' R (familyTwice C X Y bounds S))
    {K : Set (ComplexSpace n)} (probes : CertifiedRequestProbeGrowthClause V c g Certified K) :
    CertifiedRequestProbeGrowthClause (availabilityTwice C X Y V bounds) c g Certified' K :=
  family_probeClause (itemGuardCore C X) Y (V := availability C X V) (fun h => bounds (V.state h))
    (Certified := fun R S₁ => ∃ S : SelectedHistoryFamily V c R, Certified R S ∧
      S₁ = family C X (fun h => differentiatedBounds C X (V.state h).bounds) S)
    (fun R _ h => h.elim fun S hS => hS.2 ▸ certify R S hS.1)
    (family_probeClause C X (fun h => differentiatedBounds C X (V.state h).bounds)
      (fun _ S hS => ⟨S, hS, rfl⟩) probes)

end TwoLayers

end Hilbert16.FramePolynomial.ItemGuard
