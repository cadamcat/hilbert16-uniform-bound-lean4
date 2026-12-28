import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutFamilyOrigin
import Hilbert16.FramePolynomial.CutRequestFamilyCertificate
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Geometry and growth from whole cut origins

Source: 03-separation.tex:78–112,1335–1354; 04-calculus.tex:34–77,95–127,288–304.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private lemma evaluation_lift_eq_of_heq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2)
    {E1 : ∀ i, PacketEvaluation C (A1.test i)} {E2 : ∀ i, PacketEvaluation C (A2.test i)}
    (hE : HEq E1 E2) (q : ℕ) :
    (E1 q).lift = (E2 q).lift := by
  subst hR
  cases hA
  cases hE
  rfl

private lemma packetLabelGrowth_of_heq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2)
    {E1 : ∀ i, PacketEvaluation C (A1.test i)} {E2 : ∀ i, PacketEvaluation C (A2.test i)}
    (hE : HEq E1 E2)
    (J : PacketRequest m n k b) (c : ℝ)
    (h : PacketLabelGrowth A2 E2 J c) :
    PacketLabelGrowth A1 E1 J c := by
  subst hR
  cases hA
  cases hE
  exact h

private lemma packetLabelGrowth_of_state_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {fam : ControlledPacketTests F b R Unit} {ev : ∀ i, PacketEvaluation C (fam.test i)}
    {bds : DifferentiatedPacketBounds fam ev}
    (s : PacketPathState C) (hs : s = { request := R, family := fam, evaluation := ev, bounds := bds })
    (J : PacketRequest m n k b) (c : ℝ)
    (h : PacketLabelGrowth fam ev J c) :
    PacketLabelGrowth s.family s.evaluation J c := by
  subst hs
  exact h

variable {C : PacketCore Tag F n b} (D : PacketData C)
  (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
    (D.availability.state h).request = (D.plan R₀).working)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s)

local notation "Q" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "g" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "V" => framePolyRequestAvailability D hstates Src prepare refines W L
  A index hindex p Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

/- Unpack the given whole cut-origin witness. Transport the entire evaluation
along its family and evaluation equalities before reading its lift and growth
bounds. Reindex the same common growth through the full member-state identity. -/
/-- The given common cut origin supplies the source family, lifts and growth
of the request family and all its exact members.
Source: 03-separation.tex:78–112,1335–1354; 04-calculus.tex:95–127,288–304. -/
theorem framePolyCutRequestFamilyOriginOn_geometry (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant
      ((framePolyControlPlan A p D K).working.frameOverlay O))
    (horigin : FramePolyCutRequestFamilyOriginOn D hstates Src prepare refines W L prepareWords
      A index hindex p K O S S') :
    ∃ hRO : (framePolyControlPlan A p D K).working.Refines O,
      S'.family = S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl ∧
      (∀ q, (S'.evaluation q).lift = (S.evaluation q).lift) ∧
      ∀ J : PacketRequest m n k b,
        J.Refines ((framePolyControlPlan A p D K).working.frameOverlay O) →
        PacketLabelGrowth S'.family S'.evaluation J
          (framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound J) ∧
        ∀ q, PacketLabelGrowth (S'.history q).state.family (S'.history q).state.evaluation J
          (framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound J) := by
  obtain ⟨hPO, hRO, E₀, hE₀, H, hR', hjoins, hfam, heval, hbounds, selected, hinput, hworking, hcontext, hselectedstate, himage, hstate⟩ := horigin
  have hfam_eq : S'.family = S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl :=
    eq_of_heq hfam
  refine ⟨hRO, hfam_eq, ?_, ?_⟩
  · intro q
    exact (evaluation_lift_eq_of_heq rfl hfam heval q).trans
      (funext fun sign => funext fun j => H.lifts q sign j)
  · intro J hJ
    have hgrowth : PacketLabelGrowth S'.family S'.evaluation J
        (framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound J) :=
      packetLabelGrowth_of_heq rfl hfam heval J _ (H.growth J hJ)
    refine ⟨hgrowth, ?_⟩
    intro q
    exact packetLabelGrowth_of_state_eq (S'.history q).state (hstate q) J _
      (framePolyLabelGrowth_reindex S'.family S'.evaluation (fun _ : Unit => q) J _ hgrowth)


end Hilbert16.FramePolynomial
