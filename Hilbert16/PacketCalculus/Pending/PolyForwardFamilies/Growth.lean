import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.PolyAvailability
/-! # Growth transport for polynomial history families -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem growthExtension_overlay_base
    {C Q : PacketCore Tag F n b}
    (M : LooseEvaluationMap C Q)
    {S Y L : PacketRequest m n k b}
    (hPY : (M.prepare S).Refines Y)
    (hL : L.GrowthExtension (S.overlay Y)) :
    ((M.prepare (L.overlay S)).overlay Y).GrowthExtension Y := by
  let L' := L.overlay S
  have hL' : L'.GrowthExtension S := growthExtension_overlay_left hL
  have hprep : (M.prepare L').GrowthExtension (M.prepare S) :=
    M.prepare_growthExtension L' S hL'
  have hprep_ref : (M.prepare L').Refines Y := hprep.refines.trans hPY
  let L₀ := (M.prepare L').overlay Y
  have href : L₀.Refines Y := by
    refine ⟨hprep_ref.1, Subset.rfl, hprep_ref.2.2.1, hprep_ref.2.2.2.1, le_rfl,
      fun _ => le_rfl, hprep_ref.2.2.2.2.2.2.1, Subset.rfl, le_rfl, le_rfl, le_rfl,
      Subset.rfl, Subset.rfl, fun _ h => h⟩
  refine ⟨href, rfl, hprep_ref.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem overlayGrowthAt
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (M : LooseEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    {ι : Type} {K Y Y₁ L : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hPY₁ : (M.prepare (src K)).Refines Y₁)
    (A_base : ControlledPacketTests F b Y ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (hL : L.GrowthExtension ((src K).overlay Y₁))
    (hbase : ∀ L₀ : PacketRequest m n k b, L₀.GrowthExtension Y₁ →
      PacketLabelGrowth A_base E_base L₀ (U.growthBound L₀)) :
    PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl)
      (fun i => M.evaluateOverlay hPY (E_base i))
      L (M.growthTransport L (U.growthBound (M.prepare L))) := by
  let L' := L.overlay (src K)
  have hL' : L'.GrowthExtension (src K) := growthExtension_overlay_left hL
  let L₀ := (M.prepare L').overlay Y₁
  have hL₀ : L₀.GrowthExtension Y₁ := growthExtension_overlay_base M hPY₁ hL
  have hbaseL₀ := hbase L₀ hL₀
  have hshape₀ : L₀.SameGrowthShape (M.prepare L') := overlay_sameGrowthShape
  have hbound₀ : U.growthBound L₀ = U.growthBound (M.prepare L') :=
    U.growthBound_sameShape L₀ (M.prepare L') hshape₀
  have hbasePrep : PacketLabelGrowth A_base E_base (M.prepare L') (U.growthBound (M.prepare L')) := by
    rw [← hbound₀]
    exact PacketLabelGrowth.of_sameShape (PacketRequest.SameGrowthShape.symm hshape₀) hbaseL₀
  have hgrowthL' : PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl)
      (fun i => M.evaluateOverlay hPY (E_base i))
      L' (M.growthTransport L' (U.growthBound (M.prepare L'))) :=
    M.growthOfBase ι (src K) Y hPY A_base E_base L' (U.growthBound (M.prepare L')) hL' hbasePrep
  have hshapeL : L.SameGrowthShape L' := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hgt, hprepShape⟩ := M.growthControlInvariant L L' hshapeL
  have hgb_prep : U.growthBound (M.prepare L) = U.growthBound (M.prepare L') :=
    U.growthBound_sameShape (M.prepare L) (M.prepare L') hprepShape
  have hgt_eq : M.growthTransport L (U.growthBound (M.prepare L)) =
      M.growthTransport L' (U.growthBound (M.prepare L')) := by
    rw [hgb_prep, hgt (U.growthBound (M.prepare L'))]
  rw [hgt_eq]
  exact PacketLabelGrowth.of_sameShape hshapeL hgrowthL'

theorem overlayWorkingGrowth
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (M : LooseEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    {ι : Type} {K Y L : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (A_base : ControlledPacketTests F b Y ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (hL : L.GrowthExtension ((src K).overlay Y))
    (hbase : ∀ L₀ : PacketRequest m n k b, L₀.GrowthExtension Y →
      PacketLabelGrowth A_base E_base L₀ (U.growthBound L₀)) :
    PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl)
      (fun i => M.evaluateOverlay hPY (E_base i))
      L (M.growthTransport L (U.growthBound (M.prepare L))) :=
  overlayGrowthAt V U M src hPY hPY A_base E_base hL hbase


theorem overlay_growthExtension {L R : PacketRequest m n k b}
    (h : L.Refines R) : (L.overlay R).GrowthExtension R := by
  refine ⟨⟨h.1, Subset.rfl, h.2.2.1, h.2.2.2.1, le_rfl, fun _ => le_rfl,
    h.2.2.2.2.2.2.1, Subset.rfl, le_rfl, le_rfl, le_rfl,
    Subset.rfl, Subset.rfl, fun _ hu => hu⟩,
    rfl, h.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem growth_from_refines
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {ι : Type} {Y Z L : PacketRequest m n k b}
    (A : ControlledPacketTests F b Y ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (h : L.Refines Z)
    (hg : ∀ Q, Q.GrowthExtension Z → PacketLabelGrowth A E Q (U.growthBound Q)) :
    PacketLabelGrowth A E L (U.growthBound L) := by
  have hshape : L.SameGrowthShape (L.overlay Z) := ⟨rfl, rfl, rfl, rfl⟩
  rw [U.growthBound_sameShape L (L.overlay Z) hshape]
  exact PacketLabelGrowth.of_sameShape hshape (hg _ (overlay_growthExtension h))

theorem growth_transport
    {C Q : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    (M : LooseEvaluationMap C Q)
    {ι : Type} {K Y Z L : PacketRequest m n k b}
    (hPY : (M.prepare K).Refines Y) (hPZ : (M.prepare K).Refines Z)
    (A : ControlledPacketTests F b Y ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (hL : L.GrowthExtension K)
    (hg : ∀ L₀, L₀.GrowthExtension Z → PacketLabelGrowth A E L₀ (U.growthBound L₀)) :
    PacketLabelGrowth
      (A.weaken (PacketRequest.overlay_refines_right ((M.refines K).trans hPY)) rfl)
      (fun i => M.evaluateOverlay hPY (E i))
      L (M.growthTransport L (U.growthBound (M.prepare L))) := by
  have href := (M.prepare_growthExtension L K hL).refines.trans hPZ
  exact M.growthOfBase ι K Y hPY A E L _ hL
    (growth_from_refines U A E href hg)

end Hilbert16.PacketCalculus.PolyForwardFamilies
