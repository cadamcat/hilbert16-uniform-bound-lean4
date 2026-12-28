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
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutRequestFamilyAt
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Certified common cut images at actual finite requests

Source: 03-separation.tex:78–112,149–204,1335–1354;
04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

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

/-- An initial fitted origin is also an origin at its actual working
request. Keep the same common preparation, source histories and bound.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127. -/
theorem framePolyCutRequestOriginOn_at (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    {Rout : PacketRequest m n k b}
    (T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant Rout)
    (horigin : FramePolyCutRequestFamilyOriginOn D hstates Src prepare refines W L prepareWords
      A index hindex p K O S T) :
    FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords A index hindex p
      (framePolyControlPlan A p D K).working O S T := by
  obtain ⟨hPO, hRO, E₀, hE₀, H, hRout, hjoins, hfam, heval, hbounds,
    selected, hinput, hworking, hcontext, hselected, himage, hstate⟩ := horigin
  exact ⟨hPO, hRO, E₀, hE₀, H, hRout, hjoins, hfam, heval, hbounds,
    fun q => ⟨hworking q, himage.1 q⟩, himage, hstate⟩

/-- Initial strong certification embeds into certification at actual
requests without selecting another source family or common bound.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,288–304. -/
theorem framePolyCutRequestFamilyCertified_at (Rout : PacketRequest m n k b)
    (T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant Rout)
    (hcert : framePolyCutRequestFamilyCertified D hstates Src prepare refines W L prepareWords
      A index hindex p Rout T) :
    framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Rout T := by
  obtain ⟨K, O, S, hS, horigin, hgrowth⟩ := hcert
  exact ⟨(framePolyControlPlan A p D K).working, O, S, hS,
    framePolyCutRequestOriginOn_at D hstates Src prepare refines W L prepareWords
      A index hindex p K O S T horigin, hgrowth⟩

/-- Construct one certified common cut image at the supplied working
request itself. Its entire evaluation and bound, exact member states,
source correspondence and growth come from that same common origin.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutRequestOriginAtImage_exists (R O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (zeros : ListsFixedZeros C R) (hPO : (prepare (Q R)).Refines O)
    (hjoins : O.retainedJoins = R.retainedJoins) :
    ∃ T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R.frameOverlay O),
      FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords A index hindex p R O S T ∧
      T.Exact ∧
      (∀ q, (T.evaluation q).lift = (S.evaluation q).lift) ∧
      T.LabelGrowth g ∧ T.GrowthAt R g ∧
      (D.uniform_forward_anchors.certified O S →
        framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords
          A index hindex p (R.frameOverlay O) T) := by
  obtain ⟨hRO, E₀, hE₀, H, T, hfam, heval, hbounds, hhistory, hstate,
      hexact, himage, hlifts, hlabel, hgrowth⟩ :=
    framePolyCutRequestFamilyAt_exists D hstates Src prepare refines W L prepareWords
      A index hindex p R O S zeros hPO hjoins
  have horigin : FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords
      A index hindex p R O S T :=
    ⟨hPO, hRO, E₀, hE₀, H, rfl, hjoins, hfam, heval, hbounds, hhistory, himage, hstate⟩
  exact ⟨T, horigin, hexact, hlifts, hlabel, hgrowth,
    fun hS => ⟨R, O, S, hS, horigin, hlabel⟩⟩

end Hilbert16.FramePolynomial
