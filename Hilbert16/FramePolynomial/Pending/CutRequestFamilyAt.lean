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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutCommonFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Common polynomial images at actual finite requests

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private theorem overlay_weaken_test_heq
    {R O₁ O₂ : PacketRequest m n k b} (hO : O₁ = O₂)
    (T₁ : PacketTest F n b O₁) (T₂ : PacketTest F n b O₂)
    (hT : HEq T₁ T₂) (h₁ : R.Refines O₁) (h₂ : R.Refines O₂) :
    HEq (T₁.weaken (PacketRequest.frameOverlay_refines_right h₁))
      (T₂.weaken (PacketRequest.frameOverlay_refines_right h₂)) := by
  cases hO
  cases eq_of_heq hT
  rfl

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

/-- At the supplied finite request itself, choose one common cut origin on
one given source family and attach its exact members to the same histories.
The whole evaluation, differentiated bound, source correspondence and growth
are retained; no further control-room fitting is performed.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutRequestFamilyAt_exists (R O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (zeros : ListsFixedZeros C R) (hPO : (prepare (Q R)).Refines O)
    (hjoins : O.retainedJoins = R.retainedJoins) :
    ∃ (hRO : R.Refines O)
      (E₀ : ∀ e x q, PacketEvaluation (Src ((SeedRecipe.withContext
        (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
        (framePolyCanonicalFamilyIndex index e)).source x)).core (S.family.test q))
      (hE₀ : ∀ e x q sign j, (E₀ e x q).lift sign j = (S.evaluation q).lift sign j)
      (H : FramePolyCutFamilyOrigin D Src prepare refines W L A index hindex p
        R (Q R) O hPO hRO S.family S.evaluation E₀ hE₀)
      (T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R.frameOverlay O)),
      HEq T.family (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) ∧
      HEq T.evaluation H.evaluation ∧ HEq T.bounds H.bounds ∧
      (∀ q, (T.history q).working = R ∧ (T.history q).context = S.history q) ∧
      (∀ q, (T.history q).state = {
        request := R.frameOverlay O
        family := T.family.reindex (fun _ : Unit => q)
        evaluation := fun _ => T.evaluation q
        bounds := T.bounds.reindex (fun _ : Unit => q) }) ∧
      T.Exact ∧ S.ImageAlong (fun Hs : FramePolyRequestHistory D A p prepare Q g => Hs.context) T ∧
      (∀ q, (T.evaluation q).lift = (S.evaluation q).lift) ∧ T.LabelGrowth g ∧ T.GrowthAt R g := by
  obtain ⟨base, hbase⟩ := hstates (S.history 0)
  have hplanned : ∃ R₀ : PacketRequest m n k b, O = (D.plan R₀).working :=
    ⟨base, (S.request 0).symm.trans hbase⟩
  obtain ⟨hRO, E₀, hE₀, ⟨H⟩⟩ := framePolyCutCommonFamilyOrigin_exists
    D Src prepare refines W L A index hindex p R O hPO hplanned
      S.family S.evaluation S.history S.request S.tests S.lifts
  let Tfam := S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
  have start_eq (q : ℕ) :
      (Tfam.test q).geometry.commonStart = (S.family.test q).geometry.commonStart :=
    (S.family.test q).weaken_commonStart_of_backstep
      (PacketRequest.frameOverlay_refines_right hRO) rfl
  let state (q : ℕ) : PacketPathState (framePolyCore A p) := {
    request := R.frameOverlay O
    family := Tfam.reindex (fun _ : Unit => q)
    evaluation := fun _ => H.evaluation q
    bounds := H.bounds.reindex (fun _ : Unit => q) }
  have hRq (q : ℕ) : R.Refines (D.availability.state (S.history q)).request := by
    rw [S.request q]
    exact hRO
  let history (q : ℕ) : FramePolyRequestHistory D A p prepare Q g := {
    working := R
    zeros := zeros
    context := S.history q
    prepared := by rw [S.request q]; exact hPO
    refines := hRq q
    joins := by rw [S.request q]; exact hjoins
    state := state q
    request := by change R.frameOverlay O = _; rw [S.request q]
    tests := (overlay_weaken_test_heq (S.request q)
      ((D.availability.state (S.history q)).family.test ()) (S.family.test q)
      (S.tests q) (hRq q) hRO).symm
    lifts := (funext fun sign => funext fun j => H.lifts q sign j).trans (S.lifts q).symm
    growth := fun J hJ => framePolyLabelGrowth_reindex Tfam H.evaluation
      (fun _ : Unit => q) J (g J) (H.growth J hJ) }
  let T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R.frameOverlay O) := {
    family := Tfam
    evaluation := H.evaluation
    bounds := H.bounds
    history := history
    request := fun _ => rfl
    tests := fun _ => HEq.rfl
    lifts := fun _ => rfl
    forward := S.forward
    clock_split := S.clock_split
    controls := {
      start := S.controls.start
      start_bound := fun q => by
        rw [start_eq q]
        exact S.controls.start_bound q
      path_bound := S.controls.path_bound
      polylogPower := S.controls.polylogPower
      polylog_bound := S.controls.polylog_bound
      bufferPower := S.controls.bufferPower
      buffer_bound := S.controls.buffer_bound
      sideWeight := S.controls.sideWeight
      side_weight_bound := S.controls.side_weight_bound
      epsilon := S.controls.epsilon
      epsilon_positive := S.controls.epsilon_positive
      epsilon_fixed := S.controls.epsilon_fixed }
    anchors_far := S.anchors_far
    rate := fun q i u hu => S.rate q i u ((start_eq q) ▸ hu) }
  refine ⟨hRO, E₀, hE₀, H, T, HEq.rfl, HEq.rfl, HEq.rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q => ⟨H.bounds.reindex (fun _ : Unit => q), rfl⟩
  · exact ⟨fun _ => rfl, (fun e he => ⟨e, he, rfl⟩), fun e he => ⟨e, he, rfl⟩⟩
  · exact fun q => funext fun sign => funext fun j => H.lifts q sign j
  · exact fun J hJ => H.growth J hJ.refines
  · intro J hJ
    have hJO : J.Refines (R.frameOverlay O) :=
      frameOverlay_refines_of hJ.refines hRO
    exact ⟨H.growth J hJO, fun q => (history q).growth J hJO⟩

end Hilbert16.FramePolynomial
