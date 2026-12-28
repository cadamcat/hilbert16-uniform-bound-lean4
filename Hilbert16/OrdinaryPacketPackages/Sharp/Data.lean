import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SharpForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Sharp.Availability
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Differentiated
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
/-!
# Packet data of the sharp core: anchor production, coherence, responses
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

variable {R : PacketRequest m n k b}

/-! ### Anchor production -/

def sharpUniformForward {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    UniformForwardAnchorProduction (sharpCore C t₀ e) (sharpPlans plan) (sharpAvailability V) where
  targets R := by
    obtain ⟨T⟩ := U.targets R
    exact ⟨sharpTargets T⟩
  growthBound := U.growthBound
  growthBound_sameShape := U.growthBound_sameShape
  rateConstant := U.rateConstant
  rateConstant_positive := U.rateConstant_positive
  certified := U.TransportCertificate (V' := sharpAvailability V) id U.rateConstant U.growthBound
  certified_background := U.transport_certifiedBackground (V' := sharpAvailability V)
    rfl id U.rateConstant U.growthBound fun _ => rfl
  certified_background_later := U.transport_certifiedBackground_later (V' := sharpAvailability V)
    rfl id U.growthBound (fun _ => rfl) fun _ _ fit => fit
  certified_growth := fun _ _ h => h.2
  forward_families := sharp_forwardFamilies U
  produce R T := by
    obtain ⟨I, ⟨DB⟩, ⟨G⟩, hthr, hrate, hgrowth, history, hh⟩ := U.produce R (unsharpTargets T)
    exact ⟨sharpAnchorTests I, ⟨sharpDifferentiatedBounds DB⟩, ⟨sharpAnchorGeometry G⟩, hthr,
      hrate, fun L hL => sharpLabelGrowth (hgrowth L hL), history, fun q =>
        ⟨(hh q).1, (hh q).2.1, (hh q).2.2.1, fun L hL => sharpLabelGrowth ((hh q).2.2.2 L hL)⟩⟩
  next_growth h R' hr words L hL := sharpLabelGrowth (U.next_growth h R' hr words L hL)
  subspace_produce p M R T hT := by
    obtain ⟨I, ⟨profile⟩, hsub, ⟨DB⟩, ⟨G⟩, hthr, hrate, hgrowth, history, hh⟩ :=
      U.subspace_produce p M R (unsharpTargets T) hT
    exact ⟨sharpAnchorTests I,
      ordinaryAnchorProfileData_transport I (sharpAnchorTests I) profile rfl rfl
        (fun _ _ _ => Set.Subset.rfl) (fun _ => le_rfl) (fun _ => rfl)
        (fun _ => le_rfl) profile.values,
      hsub, ⟨sharpDifferentiatedBounds DB⟩, ⟨sharpAnchorGeometry G⟩,
      hthr, hrate, fun L hL => sharpLabelGrowth (hgrowth L hL), history, fun q =>
        ⟨(hh q).1, (hh q).2.1, (hh q).2.2.1, fun L hL => sharpLabelGrowth ((hh q).2.2.2 L hL)⟩⟩

/-! ### Coherence -/

theorem sharpAtom_unsharp_lift {T : PacketTest F n b R}
    (E : PacketEvaluation (sharpCore C t₀ e) T) (a : PacketAtom C) (ha : ∀ c, a ≠ .cutoff c) :
    (a.evaluation (unsharpEvaluation E)).lift = ((sharpAtom (t₀ := t₀) (e := e) a).evaluation E).lift := by
  cases a with
  | cutoff c => exact absurd rfl (ha c)
  | _ => rfl

/-- A flag atom evaluation of the sharp core, read in the old core. The old
cutoffs are not evaluated; the sharp core's own cutoff has one representative.
Source: 04-calculus.tex:93–96,141–158. -/
def unsharpFlagAtomEvaluation {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation (sharpCore C t₀ e) T) : PacketFlagAtomEvaluation C T :=
  { E with
    cutoffDomain := fun _ => ∅
    cutoff := fun _ =>
      { lift := t₀
        jet := fun _ _ => 0
        locally_represented := fun _ h => absurd h (Set.notMem_empty _) } }

def sharpCoherence {order : ℕ} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (H : PacketCoherence C order plan) :
    PacketCoherence (sharpCore C t₀ e) order (sharpPlans plan) where
  identifies R R' ι ι' A A' E E' hA hA' := by
    obtain ⟨H₀, H₀', hH, hH', hid⟩ := H.identifies R R' ι ι' A A'
      (fun i => unsharpEvaluation (E i)) (fun i => unsharpEvaluation (E' i)) hA hA'
    refine ⟨H₀, H₀', hH, hH', ?_⟩
    intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    cases a with
    | cutoff c => exact Filter.EventuallyEq.rfl
    | raw s α =>
      exact hid i i' z (.raw s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  identifies_flag R R' ι ι' A A' E E' hA hA' := by
    obtain ⟨H₀, H₀', hH, hH', hid⟩ := H.identifies_flag R R' ι ι' A A'
      (fun i => unsharpFlagAtomEvaluation (E i)) (fun i => unsharpFlagAtomEvaluation (E' i))
      hA hA'
    refine ⟨H₀, H₀', hH, hH', ?_⟩
    intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    cases a with
    | cutoff c => exact Filter.EventuallyEq.rfl
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'

/-! ### Planned responses -/

theorem input_eq_of_sameInputs {R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} (h : T.SameInputs U) (z : ℂ) : T.input z = U.input z := by
  obtain ⟨hfree, -, -, -, -, hval⟩ := h
  simp [PacketTest.input, hfree, hval]

/-- The retained determinations of a sharp seed, with the old cutoffs
evaluated nowhere. -/
def unsharpFlagEvaluation {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (sharpCore C t₀ e) T) : PacketFlagEvaluation C T :=
  { E with
    cutoffDomain := fun _ => ∅
    cutoff := fun _ =>
      { lift := t₀
        jet := fun _ _ => 0
        locally_represented := fun _ h => absurd h (Set.notMem_empty _) } }

/-- An old response to the carried-back seeds, with sharp evaluations. -/
def sharpResponse {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketFlagEvaluation (sharpCore C t₀ e) (A.test i)}
    (O : FlagPacketResponse A (fun i => unsharpFlagEvaluation (E i))) :
    FlagPacketResponse A E where
  family := O.family
  evaluation i := sharpEvaluation (O.evaluation i)
  bounds := sharpDifferentiatedBounds O.bounds
  same_inputs := O.same_inputs
  domain_subset := O.domain_subset
  side_weight := O.side_weight
  side_power := O.side_power
  epsilon := O.epsilon
  contours := O.contours
  side_defining := O.side_defining
  cutoff_overlap := by
    intro i c word z _ hz'
    change complexIndependentJet word (sigmoidCutoff e) ((O.family.test i).input z) = _
    rw [sigmoid_jet_eq ((E i).cutoff c) hz' word, input_eq_of_sameInputs (O.same_inputs i) z]
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := O.seed_coverage
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := O.family_ready
  family_logarithm := O.family_logarithm
  full_forward_ray := O.full_forward_ray
  lifts := O.lifts

/-! ### Packet data -/

def sharpData (D : PacketData C) : PacketData (sharpCore C t₀ e) where
  regime := sharpRegime D.regime
  plan := sharpPlans D.plan
  familyRooms := D.familyRooms
  carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve := D.familyReserve
  familyReserve_nonnegative := D.familyReserve_nonnegative
  familyRooms_angular R ι A admission E :=
    D.familyRooms_angular R ι A admission (fun i => unsharpFlagEvaluation (E i))
  coherenceOrder := D.coherenceOrder
  coherence := sharpCoherence D.coherence
  availability := sharpAvailability D.availability
  uniform_forward_anchors := sharpUniformForward D.uniform_forward_anchors
  ordinary_room := D.ordinary_room
  independent_tests R T :=
    ⟨sharpAnchorTests (Classical.choice (D.independent_tests R (unsharpTargets T)))⟩
  planned_response R ι A hcov hr E :=
    sharpResponse (D.planned_response R ι A hcov hr (fun i => unsharpFlagEvaluation (E i)))
  planned_transition R ι A hcov hr E t ht :=
    D.planned_transition R ι A hcov hr (fun i => unsharpFlagEvaluation (E i)) t ht
  planned_background R ι A hcov hr E l sign j t ht :=
    D.planned_background R ι A hcov hr (fun i => unsharpFlagEvaluation (E i)) l sign j t ht
  planned_growth R ι A hcov hr E L hL :=
    sharpLabelGrowth (D.planned_growth R ι A hcov hr (fun i => unsharpFlagEvaluation (E i)) L hL)

/-! ### The field -/

open Hilbert16.Blueprint.Elimination in
/-- A real packet field with its cutoffs replaced by the global logistic cutoff. -/
def sharpField (P : RealPacketField Tag F n b) (t₀ : Tag) (e : Fin (n + k)) :
    RealPacketField Tag F n b where
  core := sharpCore P.core t₀ e
  data := sharpData P.data
  path_supply := sharpAvailability P.path_supply
  value := P.value
  analytic := P.analytic
  actual := P.actual

end Hilbert16.OrdinaryPacketPackages
