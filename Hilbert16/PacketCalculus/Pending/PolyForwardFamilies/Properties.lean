import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Growth
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Certificates and exact states of polynomial families -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

variable {K Y Z : PacketRequest m n k b} (zeros : ListsFixedZeros C K)
  (hPY : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
    (polyDemand A evalMap p D K)).Refines Y)
  (hPZ : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
    (polyDemand A evalMap p D K)).Refines Z)
  (hjoins : Y.retainedJoins = K.retainedJoins)
  (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
  (hg : S.GrowthAt Z D.uniform_forward_anchors.growthBound)

include zeros hPY hPZ hjoins S hg

theorem image : S.ImageAlong PolyHistory.baseHistory (family reads zeros hPY hPZ hjoins S hg) :=
  ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩

theorem certificate (hc : D.uniform_forward_anchors.certified Y S) :
    certified reads _ (family reads zeros hPY hPZ hjoins S hg) := by
  refine ⟨⟨Y, S, image reads zeros hPY hPZ hjoins S hg, hc⟩, ?_⟩
  intro L hL
  exact overlayWorkingGrowth D.availability D.uniform_forward_anchors
    (map (A := A) (evalMap := evalMap) (p := p)) (polyDemand A evalMap p D)
    hPY S.family S.evaluation hL (D.uniform_forward_anchors.certified_growth Y S hc)

theorem growthAt {R : PacketRequest m n k b}
    (hR : R.GrowthExtension (polyDemand A evalMap p D K)) :
    (family reads zeros hPY hPZ hjoins S hg).GrowthAt R
      (growth (A := A) (evalMap := evalMap) (p := p) (D := D)) := by
  intro L hL
  refine ⟨?_, fun q => ?_⟩
  · exact growth_transport D.uniform_forward_anchors
      (map (A := A) (evalMap := evalMap) (p := p)) hPY hPZ
      S.family S.evaluation (hL.trans hR) (fun L₀ h => (hg L₀ h).1)
  · exact growth_transport D.uniform_forward_anchors
      (map (A := A) (evalMap := evalMap) (p := p)) ((S.request q).symm ▸ hPY) hPZ
      (D.availability.state (S.history q)).family (D.availability.state (S.history q)).evaluation
      (hL.trans hR) (fun L₀ h => (hg L₀ h).2 q)

private theorem familyRooms (q : ℕ) (sign : Bool) (j : Fin m) :
    ((family reads zeros hPY hPZ hjoins S hg).family.test q).geometry.room sign j =
      (S.family.test q).geometry.room sign j :=
  (S.family.test q).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right
      (((map (A := A) (evalMap := evalMap) (p := p)).refines _).trans hPY)) rfl sign j

private theorem familyStart (q : ℕ) :
    ((family reads zeros hPY hPZ hjoins S hg).family.test q).geometry.commonStart =
      (S.family.test q).geometry.commonStart :=
  (S.family.test q).weaken_commonStart_of_backstep
    (PacketRequest.overlay_refines_right
      (((map (A := A) (evalMap := evalMap) (p := p)).refines _).trans hPY)) rfl

theorem startFloor (hf : S.StartFloor) :
    (family reads zeros hPY hPZ hjoins S hg).StartFloor := by
  unfold SelectedHistoryFamily.StartFloor
  simp only [familyStart reads zeros hPY hPZ hjoins S hg]
  exact hf

theorem slowStrips (hf : S.SlowStrips) :
    (family reads zeros hPY hPZ hjoins S hg).SlowStrips := hf

theorem valueOffsetProfile (x : ℕ → Space n) (center : ℕ → ℝ)
    (hf : S.ValueOffsetProfile x center) :
    (family reads zeros hPY hPZ hjoins S hg).ValueOffsetProfile x center := by
  unfold SelectedHistoryFamily.ValueOffsetProfile
  simp only [familyRooms reads zeros hPY hPZ hjoins S hg, familyStart reads zeros hPY hPZ hjoins S hg]
  exact hf

theorem slowValueOffsetProfile (x : ℕ → Space n) (center : ℕ → ℝ)
    (hf : S.SlowValueOffsetProfile x center) :
    (family reads zeros hPY hPZ hjoins S hg).SlowValueOffsetProfile x center := by
  unfold SelectedHistoryFamily.SlowValueOffsetProfile
  simp only [familyRooms reads zeros hPY hPZ hjoins S hg, familyStart reads zeros hPY hPZ hjoins S hg]
  exact hf

omit zeros hPY hPZ hjoins S hg in
private theorem overlay_exact
    {C Q : PacketCore Tag F n b} (M : LooseEvaluationMap C Q)
    (K Y : PacketRequest m n k b) (hPY : (M.prepare K).Refines Y)
    (B : ControlledPacketTests F b Y Unit) (E : ∀ u, PacketEvaluation C (B.test u))
    (bounds : DifferentiatedPacketBounds B E) (st : PacketPathState C)
    (hb : st = {request := Y, family := B, evaluation := E, bounds := bounds})
    (hprep : (M.prepare K).Refines st.request)
    (bo : DifferentiatedPacketBounds
      (st.family.weaken (PacketRequest.overlay_refines_right ((M.refines K).trans hprep)) rfl)
      (fun u => M.evaluateOverlay hprep (st.evaluation u))) :
    ∃ bounds', (show PacketPathState Q from {
      request := K.overlay st.request
      family := st.family.weaken (PacketRequest.overlay_refines_right ((M.refines K).trans hprep)) rfl
      evaluation := fun u => M.evaluateOverlay hprep (st.evaluation u)
      bounds := bo
    }) = {
      request := K.overlay Y
      family := B.weaken (PacketRequest.overlay_refines_right ((M.refines K).trans hPY)) rfl
      evaluation := fun u => M.evaluateOverlay hPY (E u)
      bounds := bounds'
    } := by
  subst st
  exact ⟨bo, rfl⟩

theorem exactFamily (he : S.Exact) : (family reads zeros hPY hPZ hjoins S hg).Exact := by
  intro q
  obtain ⟨B, hb⟩ := he q
  exact overlay_exact (map (A := A) (evalMap := evalMap) (p := p))
    (polyDemand A evalMap p D K) Y hPY (S.family.reindex (fun _ => q))
    (fun _ => S.evaluation q) B (D.availability.state (S.history q)) hb
    ((S.request q).symm ▸ hPY)
    ((polyOrdinaryAvailability A evalMap p D reads).state
      ((family reads zeros hPY hPZ hjoins S hg).history q)).bounds

end Hilbert16.PacketCalculus.PolyForwardFamilies
