import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutFamilyOrigin
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Framed polynomial payloads on a supplied common seed family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable (D : PacketData C)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)

local notation "src" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "g" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape

include hindex

/-- A planned context family with a seed of every original member supplies
the whole polynomial evaluation and bound on that same common family.
The polynomial's evaluation retains the context lifts and its original
request growth constant. The seeds may come from a continued chart state.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,245–313. -/
theorem framePolyPayload_of_seededFamily (R O : PacketRequest m n k b)
    (prepared : (prepare (src R)).Refines O)
    (planned : ∃ Q : PacketRequest m n k b, O = (D.plan Q).working)
    {κ : Type} (family : ControlledPacketTests F b O κ)
    (evaluation : ∀ i, PacketEvaluation C (family.test i))
    (seeds : ∀ x : β, ∃ ev : ∀ i, PacketEvaluation (Src x).core (family.test i),
      (∀ i, (Src x).Good O (family.test i) (ev i)) ∧
      ∀ i, (ev i).lift = (evaluation i).lift) :
    ∃ href : R.Refines O,
      let out := family.weaken (PacketRequest.frameOverlay_refines_right href) rfl
      ∃ eval : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (out.test i),
        Nonempty (DifferentiatedPacketBounds out eval) ∧
        (∀ i, (eval i).lift = (evaluation i).lift) ∧
        ∀ J : PacketRequest m n k b, J.Refines (R.frameOverlay O) → PacketLabelGrowth out eval J (g J) := by
  classical
  choose chosen good tags using seeds
  let recipe e := SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
    L.recipe (framePolyCanonicalFamilyIndex index e)
  let eval e x i := chosen ((recipe e).source x) i
  have keep e x i sign band : (eval e x i).lift sign band = (evaluation i).lift sign band :=
    congrFun (congrFun ((tags ((recipe e).source x)) i) sign) band
  have href : R.Refines O := (polyTransitionClosure_refines A p R).trans
    ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).trans
      ((joint.2.1 R).trans ((refines (src R)).trans prepared)))
  obtain ⟨origin⟩ := framePolyCutFamilyOrigin_exists D Src prepare refines W L
    A index hindex p R O prepared href planned family evaluation eval
    (fun e x i => good ((recipe e).source x) i) keep
  refine ⟨href, fun i => PayloadPlannedEstimates.payloadEvaluation A p Z (origin.evaluation i),
    ?_, ?_, ?_⟩
  · exact ⟨PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z origin.bounds⟩
  · intro i
    exact (PayloadPlannedEstimates.payloadEvaluation_lift A p Z (origin.evaluation i)).trans
      (funext fun sign => funext fun band => origin.lifts i sign band)
  · exact fun J hJ => PayloadPlannedEstimates.payloadGrowth A p Z (origin.growth J hJ)

/-- The polynomial payload on a seeded common family, with its bounds exposed:
every transition and background transition of those bounds uses the source
prefix truncation of the polynomial tree fixed by the joint preparation.
Source: 03-separation.tex:91–112,132–147,149–204; 04-calculus.tex:46–77,245–313,407–429. -/
theorem framePolyPayload_of_seededFamily_cuts (R O : PacketRequest m n k b)
    (prepared : (prepare (src R)).Refines O)
    (planned : ∃ Q : PacketRequest m n k b, O = (D.plan Q).working)
    {κ : Type} (family : ControlledPacketTests F b O κ)
    (evaluation : ∀ i, PacketEvaluation C (family.test i))
    (seeds : ∀ x : β, ∃ ev : ∀ i, PacketEvaluation (Src x).core (family.test i),
      (∀ i, (Src x).Good O (family.test i) (ev i)) ∧
      ∀ i, (ev i).lift = (evaluation i).lift) :
    ∃ href : R.Refines O,
      let out := family.weaken (PacketRequest.frameOverlay_refines_right href) rfl
      ∃ eval : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (out.test i),
      ∃ bounds : DifferentiatedPacketBounds out eval,
        (∀ t ht, (bounds.transition t ht).truncation =
          sourcePrefixTruncation (framePolyCore A p).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ i, (eval i).lift = (evaluation i).lift) ∧
        ∀ J : PacketRequest m n k b, J.Refines (R.frameOverlay O) → PacketLabelGrowth out eval J (g J) := by
  classical
  choose chosen good tags using seeds
  let recipe e := SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
    L.recipe (framePolyCanonicalFamilyIndex index e)
  let eval e x i := chosen ((recipe e).source x) i
  have keep e x i sign band : (eval e x i).lift sign band = (evaluation i).lift sign band :=
    congrFun (congrFun ((tags ((recipe e).source x)) i) sign) band
  have href : R.Refines O := (polyTransitionClosure_refines A p R).trans
    ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).trans
      ((joint.2.1 R).trans ((refines (src R)).trans prepared)))
  obtain ⟨origin⟩ := framePolyCutFamilyOrigin_exists D Src prepare refines W L
    A index hindex p R O prepared href planned family evaluation eval
    (fun e x i => good ((recipe e).source x) i) keep
  refine ⟨href, fun i => PayloadPlannedEstimates.payloadEvaluation A p Z (origin.evaluation i),
    PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z origin.bounds, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (PayloadPlannedEstimates.payloadDifferentiatedBounds_transition A p Z origin.bounds t ht).trans
      (origin.preparation.transition_canonical t ht)
  · intro l sign j t ht matchAt
    exact (PayloadPlannedEstimates.payloadDifferentiatedBounds_background A p Z origin.bounds
      l sign j t ht matchAt).trans
      (origin.preparation.background_transition_canonical l sign j t ht matchAt)
  · intro i
    exact (PayloadPlannedEstimates.payloadEvaluation_lift A p Z (origin.evaluation i)).trans
      (funext fun sign => funext fun band => origin.lifts i sign band)
  · exact fun J hJ => PayloadPlannedEstimates.payloadGrowth A p Z (origin.growth J hJ)

#print axioms framePolyPayload_of_seededFamily
#print axioms framePolyPayload_of_seededFamily_cuts

end Hilbert16.FramePolynomial
