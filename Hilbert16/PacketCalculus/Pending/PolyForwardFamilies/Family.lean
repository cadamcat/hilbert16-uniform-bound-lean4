import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Growth
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Selected polynomial history families -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

abbrev map := polyOrdinaryFullMap (polySourceTuple A evalMap) p
abbrev growth (L : PacketRequest m n k b) : ℝ :=
  polyGrowthTransport (polySourceTuple A evalMap) p L
    (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p L))
abbrev certified := D.uniform_forward_anchors.TransportCertificate
  (V' := polyOrdinaryAvailability A evalMap p D reads) PolyHistory.baseHistory
  D.uniform_forward_anchors.rateConstant (growth (A := A) (evalMap := evalMap) (p := p) (D := D))

theorem prepared_growth_bound (K : PacketRequest m n k b) :
    D.uniform_forward_anchors.growthBound
      ((map (A := A) (evalMap := evalMap) (p := p)).prepare (polyDemand A evalMap p D K)) =
    D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p K) := by
  rw [polyDemandPrep_eq]
  exact D.uniform_forward_anchors.growthBound_sameShape _ _ ⟨rfl, rfl, rfl, rfl⟩

theorem base_growth {ι : Type} {K Y Z : PacketRequest m n k b}
    (hPZ : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
      (polyDemand A evalMap p D K)).Refines Z)
    (B : ControlledPacketTests F b Y ι) (E : ∀ i, PacketEvaluation C (B.test i))
    (hg : ∀ L, L.GrowthExtension Z → PacketLabelGrowth B E L
      (D.uniform_forward_anchors.growthBound L)) :
    PacketLabelGrowth B E
      ((map (A := A) (evalMap := evalMap) (p := p)).prepare (polyDemand A evalMap p D K))
      (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p K)) := by
  rw [← prepared_growth_bound K]
  exact growth_from_refines D.uniform_forward_anchors B E hPZ hg

def family {K Y Z : PacketRequest m n k b} (zeros : ListsFixedZeros C K)
    (hPY : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
      (polyDemand A evalMap p D K)).Refines Y)
    (hPZ : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
      (polyDemand A evalMap p D K)).Refines Z)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (hg : S.GrowthAt Z D.uniform_forward_anchors.growthBound) :
    SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant ((polyDemand A evalMap p D K).overlay Y) := by
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let history : ℕ → PolyHistory A evalMap p D := fun q => {
    request := K
    zeros := zeros
    baseHistory := S.history q
    prep_refines := (S.request q).symm ▸ hPY
    joins_eq := (congrArg PacketRequest.retainedJoins (S.request q)).trans hjoins
    growth := base_growth hPZ _ _ (fun L hL => (hg L hL).2 q)
  }
  have hside : M.sideNeed (polyDemand A evalMap p D K)
      (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p K)) ≤
      (polyDemand A evalMap p D K).minimumSideWeight := PolyHistory.side (history 0)
  exact {
    family := S.family.weaken (PacketRequest.overlay_refines_right ((M.refines _).trans hPY)) rfl
    evaluation := fun q => M.evaluateOverlay hPY (S.evaluation q)
    bounds := (M.boundsOfBase ℕ _ _ hPY S.family S.evaluation _ S.bounds
      (base_growth hPZ _ _ (fun L hL => (hg L hL).1)) hside).choose
    history := history
    request := fun q => by
      change (polyDemand A evalMap p D K).overlay
        (D.availability.state (S.history q)).request = _
      rw [S.request q]
    tests := fun q => PacketTest.weaken_heq (S.request q)
      (by
        change (polyDemand A evalMap p D K).overlay
          (D.availability.state (S.history q)).request = _
        rw [S.request q])
      (S.tests q)
      (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
      (PacketRequest.overlay_refines_right ((M.refines _).trans hPY))
    lifts := fun q => by
      change (M.evaluateOverlay (history q).prep_refines
        ((D.availability.state (S.history q)).evaluation ())).lift =
        (M.evaluateOverlay hPY (S.evaluation q)).lift
      rw [M.evaluateOverlay_lift, M.evaluateOverlay_lift, S.lifts q]
    forward := S.forward
    clock_split := S.clock_split
    controls := {
      start := S.controls.start
      start_bound := fun q =>
        ((S.family.test q).weaken_commonStart_of_backstep
          (PacketRequest.overlay_refines_right ((M.refines _).trans hPY)) rfl).le.trans
          (S.controls.start_bound q)
      path_bound := S.controls.path_bound
      polylogPower := S.controls.polylogPower
      polylog_bound := S.controls.polylog_bound
      bufferPower := S.controls.bufferPower
      buffer_bound := S.controls.buffer_bound
      sideWeight := S.controls.sideWeight
      side_weight_bound := S.controls.side_weight_bound
      epsilon := S.controls.epsilon
      epsilon_positive := S.controls.epsilon_positive
      epsilon_fixed := S.controls.epsilon_fixed
    }
    anchors_far := S.anchors_far
    rate := fun q i u hu => S.rate q i u
      (((S.family.test q).commonStart_le_weakenCut
        (PacketRequest.overlay_refines_right ((M.refines _).trans hPY))).trans_lt hu)
  }

end Hilbert16.PacketCalculus.PolyForwardFamilies
