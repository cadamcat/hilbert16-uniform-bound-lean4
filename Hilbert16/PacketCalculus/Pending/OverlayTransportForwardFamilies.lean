import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthLaterWordJoin
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.LaterWordJoinSame
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.Pending.PreparationKeepsFittedRoomsOfSplit
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of a prepared-evaluation-map overlay with base bounds -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem PacketRequest.GrowthExtension.of_controlsSame_target
    {L R S : PacketRequest m n k b}
    (hL : L.GrowthExtension R) (hRS : R.Refines S) (hctrl : R.ControlsSame S) :
    L.GrowthExtension S := by
  refine ⟨hL.refines.trans hRS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hctrl.retainedJoins.symm.trans hL.retainedJoins
  · rw [← hctrl.derivatives]
    exact hL.derivatives
  · exact hctrl.maximumJoinEpsilon.symm.trans hL.maximumJoinEpsilon
  · exact hctrl.normalizations.symm.trans hL.normalizations
  · exact hctrl.jetOrder.symm.trans hL.jetOrder
  · exact hctrl.taylorOrder.symm.trans hL.taylorOrder
  · exact hctrl.backstep.symm.trans hL.backstep
  · exact hctrl.angularBufferPowers.symm.trans hL.angularBufferPowers
  · exact hctrl.safeIntervalLength.symm.trans hL.safeIntervalLength
  · exact hctrl.collarWindowConstant.symm.trans hL.collarWindowConstant

theorem overlay_sameGrowthShape {S Q : PacketRequest m n k b} :
    (S.overlay Q).SameGrowthShape S :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem growthExtension_overlay_left
    {S Y L : PacketRequest m n k b}
    (hL : L.GrowthExtension (S.overlay Y)) :
    (L.overlay S).GrowthExtension S := by
  let L' := L.overlay S
  have href : L'.Refines S := by
    refine ⟨?_, Subset.rfl, ?_, ?_, le_rfl, fun _ => le_rfl, ?_, Subset.rfl,
      le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩
    · change L.labels ⊆ S.labels
      exact hL.refines.1
    · change L.derivatives ⊆ S.derivatives
      exact hL.refines.2.2.1
    · change ∀ u ∈ L.domainUses, u ∈ S.domainUses
      exact hL.refines.2.2.2.1
    · change ∀ t ∈ L.transitions, t ∈ S.transitions
      exact hL.refines.2.2.2.2.2.2.1
  refine ⟨href, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change L.derivatives ⊆ S.derivatives
  exact hL.refines.2.2.1

theorem growthExtension_overlay_base
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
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
    (M : PreparedPacketEvaluationMap C Q)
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
    (M : PreparedPacketEvaluationMap C Q)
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

theorem growthExtension_overlay_prescribed
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {R₀ R₁_base : PacketRequest m n k b}
    (hGE : (M.prepare (src R₀)).GrowthExtension R₁_base) :
    R₀.GrowthExtension ((src R₀).overlay R₁_base) := by
  have hsrc_ref : R₀.Refines (src R₀) := src_refines R₀
  have hprep_ref : (src R₀).Refines (M.prepare (src R₀)) := M.refines (src R₀)
  have hbase_ref : (src R₀).Refines R₁_base := hprep_ref.trans hGE.refines
  have hR₀_base : R₀.Refines R₁_base := hsrc_ref.trans hbase_ref
  refine ⟨⟨hsrc_ref.1, ?_, hsrc_ref.2.2.1, hsrc_ref.2.2.2.1, ?_, ?_,
    hsrc_ref.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, hsrc_ref.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R₀.retainedJoins ⊆ R₁_base.retainedJoins
    rw [hGE.retainedJoins, (prep_controlsSame R₀).retainedJoins]
  · change R₀.minimumSideWeight ≤ R₁_base.minimumSideWeight
    rw [← (prep_controlsSame R₀).minimumSideWeight]
    exact hGE.refines.2.2.2.2.1
  · intro j
    change R₁_base.maximumJoinEpsilon j ≤ R₀.maximumJoinEpsilon j
    rw [hGE.maximumJoinEpsilon, (prep_controlsSame R₀).maximumJoinEpsilon]
  · change R₀.normalizations ⊆ R₁_base.normalizations
    exact hR₀_base.2.2.2.2.2.2.2.1
  · change R₀.jetOrder ≤ R₁_base.jetOrder
    rw [hGE.jetOrder, (prep_controlsSame R₀).jetOrder]
  · change R₀.taylorOrder ≤ R₁_base.taylorOrder
    rw [hGE.taylorOrder, (prep_controlsSame R₀).taylorOrder]
  · change R₀.backstep ≤ R₁_base.backstep
    rw [hGE.backstep, (prep_controlsSame R₀).backstep]
  · change R₁_base.ordinary.smaller ⊆ R₀.ordinary.smaller
    exact hR₀_base.2.2.2.2.2.2.2.2.2.2.2.1
  · change R₁_base.ordinary.larger ⊆ R₀.ordinary.larger
    exact hR₀_base.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro U hU
    change U ∈ R₁_base.ordinaryDomainRequirements
    exact hR₀_base.2.2.2.2.2.2.2.2.2.2.2.2.2 U hU
  · change R₁_base.retainedJoins = R₀.retainedJoins
    rw [hGE.retainedJoins, (prep_controlsSame R₀).retainedJoins]
  · change R₁_base.maximumJoinEpsilon = R₀.maximumJoinEpsilon
    rw [hGE.maximumJoinEpsilon, (prep_controlsSame R₀).maximumJoinEpsilon]
  · change R₁_base.normalizations = R₀.normalizations
    rw [hGE.normalizations, (prep_controlsSame R₀).normalizations]
  · change R₁_base.jetOrder = R₀.jetOrder
    rw [hGE.jetOrder, (prep_controlsSame R₀).jetOrder]
  · change R₁_base.taylorOrder = R₀.taylorOrder
    rw [hGE.taylorOrder, (prep_controlsSame R₀).taylorOrder]
  · change R₁_base.backstep = R₀.backstep
    rw [hGE.backstep, (prep_controlsSame R₀).backstep]
  · change R₁_base.angularBufferPowers = R₀.angularBufferPowers
    rw [hGE.angularBufferPowers, (prep_controlsSame R₀).angularBufferPowers]
  · change R₁_base.safeIntervalLength = R₀.safeIntervalLength
    rw [hGE.safeIntervalLength, (prep_controlsSame R₀).safeIntervalLength]
  · change R₁_base.collarWindowConstant = R₀.collarWindowConstant
    rw [hGE.collarWindowConstant, (prep_controlsSame R₀).collarWindowConstant]

theorem overlay_refines_overlay_of_refines
    {m n k : ℕ} {b : Space n}
    (S Y₁ Y : PacketRequest m n k b) (h : Y₁.Refines Y) :
    (S.overlay Y₁).Refines (S.overlay Y) := by
  refine ⟨Subset.rfl, h.2.1, Subset.rfl, fun _ h => h, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun _ h => h, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem overlayTransportGrowth
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {ι : Type} {R O L : PacketRequest m n k b}
    (hPO : (M.prepare (src R)).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ) (hL : L.GrowthExtension R)
    (hbase : PacketLabelGrowth A_base E_base (M.prepare L) K) :
    PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
      (fun i => M.evaluateOverlay hPO (E_base i))
      L (M.growthTransport L K) := by
  have hsrc : L.GrowthExtension (src R) :=
    PacketRequest.GrowthExtension.of_controlsSame_target hL (src_refines R)
      ((prep_controlsSame R).symm.trans (M.controlsSame (src R)))
  exact M.growthOfBase ι (src R) O hPO A_base E_base L K hsrc hbase

private theorem preparedGrowthExtension_of_src
    {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {L R : PacketRequest m n k b} (hL : L.GrowthExtension R) :
    (M.prepare L).GrowthExtension (M.prepare (src R)) :=
  M.prepare_growthExtension L (src R)
    (PacketRequest.GrowthExtension.of_controlsSame_target hL (src_refines R)
      ((prep_controlsSame R).symm.trans (M.controlsSame (src R))))

def packetRestriction_source_regime
    {C D : PacketCore Tag F n b} (H : PacketRestriction C D)
    (A : PacketRegimeWitness D) :
    PacketRegimeWitness C where
  point := A.point
  admissible := fun q => H.real_subset (A.admissible q)
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := fun q i => by
    have hband : D.firstBand = C.firstBand :=
      Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    have hlog : D.logarithm true D.firstBand i = C.logarithm true C.firstBand i := by
      rw [H.logarithm, hband]
    have hlift : D.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun H.lift (A.point q)
    have hq : A.point q ∈ C.realDomain := H.real_subset (A.admissible q)
    have heq : (D.realLogarithm (A.point q) (A.admissible q) i).value =
        (C.realLogarithm (A.point q) hq i).value := by
      obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.logarithm true C.firstBand i)
          (C.realLift (A.point q)) (fun j => (A.point q j : ℂ)),
          s.value = (D.realLogarithm (A.point q) (A.admissible q) i).value := by
        rw [← hlog, ← hlift]
        exact ⟨D.realLogarithm (A.point q) (A.admissible q) i, rfl⟩
      have hval := (C.logarithm true C.firstBand i).overlap s.representative
        (C.realLogarithm (A.point q) hq i).representative
        (s.same_lift.trans (C.realLogarithm (A.point q) hq i).same_lift.symm)
        ⟨s.contains, (C.realLogarithm (A.point q) hq i).contains⟩
      exact hs.symm.trans hval
    rw [A.flag_scale q i, congrArg (fun z : ℂ => Real.exp z.re) heq]
  flag_background := fun q i => by
    have hband : D.firstBand = C.firstBand :=
      Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    have hbg : D.background true D.firstBand i = C.background true C.firstBand i := by
      rw [H.background, hband]
    have hlift : D.realLift (A.point q) = C.realLift (A.point q) :=
      congrFun H.lift (A.point q)
    have hq : A.point q ∈ C.realDomain := H.real_subset (A.admissible q)
    have heq : (D.realBackground (A.point q) (A.admissible q) i).value =
        (C.realBackground (A.point q) hq i).value := by
      obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i)
          (C.realLift (A.point q)) (fun j => (A.point q j : ℂ)),
          s.value = (D.realBackground (A.point q) (A.admissible q) i).value := by
        rw [← hbg, ← hlift]
        exact ⟨D.realBackground (A.point q) (A.admissible q) i, rfl⟩
      have hval := (C.background true C.firstBand i).overlap s.representative
        (C.realBackground (A.point q) hq i).representative
        (s.same_lift.trans (C.realBackground (A.point q) hq i).same_lift.symm)
        ⟨s.contains, (C.realBackground (A.point q) hq i).contains⟩
      exact hs.symm.trans hval
    rw [A.flag_background q i, congrArg (fun z : ℂ => z.re) heq]

def SelectedHistoryFamily.ofEq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) :
    SelectedHistoryFamily V rateConstant R' :=
  h ▸ S

theorem SelectedHistoryFamily.ofEq_test_anchor
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) :
    ((S.ofEq h).family.test q).path.anchor = (S.family.test q).path.anchor := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_test_workingAnchor
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) :
    ((S.ofEq h).family.test q).workingAnchor = (S.family.test q).workingAnchor := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_test_input
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) (z : ℂ) :
    ((S.ofEq h).family.test q).input z = (S.family.test q).input z := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_test_ordinary_value
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) (z : ℂ) :
    ((S.ofEq h).family.test q).ordinary.value z = (S.family.test q).ordinary.value z := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_eval_lift
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) (sign : Bool) (j : Fin m) :
    ((S.ofEq h).evaluation q).lift sign j = (S.evaluation q).lift sign j := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_history
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R) (q : ℕ) :
    (S.ofEq h).history q = S.history q := by
  cases h
  rfl

theorem SelectedHistoryFamily.ofEq_growthAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R)
    (R₀ : PacketRequest m n k b) (GB : PacketRequest m n k b → ℝ)
    (hG : S.GrowthAt R₀ GB) :
    (S.ofEq h).GrowthAt R₀ GB := by
  cases h
  exact hG

theorem SelectedHistoryFamily.ofEq_slowStrips
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R)
    (hslow : S.SlowStrips) : (S.ofEq h).SlowStrips := by
  cases h
  exact hslow

theorem SelectedHistoryFamily.ofEq_transportCertificate
    {Tag Tag' : Type} {m n n' k k' : ℕ}
    {F : FlagSignature m k} {F' : FlagSignature m k'} {b : Space n} {b' : Space n'}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {U : UniformForwardAnchorProduction C plan V}
    {C' : PacketCore Tag' F' n' b'}
    {plan' : ∀ R, PlannedPacketRequest C' R}
    {V' : PacketAvailability C' plan'} {base : V'.History → V.History}
    {rateConstant' : ℝ} {growthBound' : PacketRequest m n' k' b' → ℝ}
    {R' R'' : PacketRequest m n' k' b'} (h : R' = R'')
    (S' : SelectedHistoryFamily V' rateConstant' R')
    (hcert : U.TransportCertificate base rateConstant' growthBound' R' S') :
    U.TransportCertificate base rateConstant' growthBound' R'' (S'.ofEq h) := by
  cases h
  exact hcert

theorem SelectedHistoryFamily.ofEq_valueOffsetProfile
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R)
    (x : ℕ → Space n) (center : ℕ → ℝ)
    (hprof : S.ValueOffsetProfile x center) :
    (S.ofEq h).ValueOffsetProfile x center := by
  cases h
  exact hprof

theorem SelectedHistoryFamily.ofEq_valueOffsetProfile_target
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R)
    (x : ℕ → Space n) (lead : ℕ → ℝ)
    (hprof : S.ValueOffsetProfile x (fun q => (S.family.test q).workingAnchor + lead q)) :
    (S.ofEq h).ValueOffsetProfile x (fun q => ((S.ofEq h).family.test q).workingAnchor + lead q) := by
  cases h
  exact hprof

theorem SelectedHistoryFamily.ofEq_slowValueOffsetProfile_target
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b} (h : R = R')
    (S : SelectedHistoryFamily V rateConstant R)
    (x : ℕ → Space n) (lead : ℕ → ℝ)
    (hprof : S.SlowValueOffsetProfile x (fun q => (S.family.test q).workingAnchor + lead q)) :
    (S.ofEq h).SlowValueOffsetProfile x (fun q => ((S.ofEq h).family.test q).workingAnchor + lead q) := by
  cases h
  exact hprof

def PacketTargets.ofEq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : PacketCore Tag F n b} {W W' : PacketRequest m n k b}
    (h : W = W') (T : PacketTargets D W) : PacketTargets D W' := by
  cases h
  exact T

theorem PacketTargets.ofEq_point {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : PacketCore Tag F n b} {W W' : PacketRequest m n k b}
    (h : W = W') (T : PacketTargets D W) :
    (PacketTargets.ofEq h T).point = T.point := by
  cases h
  rfl

theorem PacketTargets.ofEq_lift {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : PacketCore Tag F n b} {W W' : PacketRequest m n k b}
    (h : W = W') (T : PacketTargets D W) :
    (PacketTargets.ofEq h T).lift = T.lift := by
  cases h
  rfl

def packetTargets_of_restriction_targets
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C D : PacketCore Tag F n b} (P : PacketRestriction C D)
    {R : PacketRequest m n k b} (T : PacketTargets C R)
    (hadm : ∀ q, T.point q ∈ D.realDomain) :
    PacketTargets D R where
  firstBand := D.firstBand
  firstBand_zero := D.firstBand_zero
  point := T.point
  point_admissible := hadm
  lift := T.lift
  lift_real := fun q => (T.lift_real q).trans (congrFun P.lift (T.point q)).symm
  central := fun q => by
    have hlift : T.lift q = D.realLift (T.point q) :=
      (T.lift_real q).trans (congrFun P.lift (T.point q)).symm
    simpa only [hlift] using D.realCentral (T.point q) (hadm q)
  logarithm := fun q i =>
    have hband : D.firstBand = T.firstBand :=
      Fin.ext (D.firstBand_zero.trans T.firstBand_zero.symm)
    (T.logarithm q i).cast (by
      rw [hband]
      exact congrArg (fun L => L true T.firstBand i) P.logarithm.symm)
  background := fun q i =>
    have hband : D.firstBand = T.firstBand :=
      Fin.ext (D.firstBand_zero.trans T.firstBand_zero.symm)
    (T.background q i).cast (by
      rw [hband]
      exact congrArg (fun B => B true T.firstBand i) P.background.symm)
  logarithm_real := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.logarithm_real q i
  background_real := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.background_real q i
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.flag_scale q i
  flag_background := fun q i => by
    simpa only [RepresentativeAt.cast_value] using T.flag_background q i

def PacketTargets.withOverlayLeft
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (S : PacketRequest m n k b)
    {R : PacketRequest m n k b} (T : PacketTargets C R) :
    PacketTargets C (S.overlay R) where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := T.lift_real
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def overlaySelectedHistoryFamily
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y) :
    SelectedHistoryFamily
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant ((src K).overlay Y) where
  family := S.family.weaken (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl
  evaluation := fun q => M.evaluateOverlay hPY (S.evaluation q)
  bounds := (boundsOfBase ℕ hPY S.family S.evaluation S.bounds).some
  history := fun q => {
    request := K
    baseHistory := S.history q
    prep_refines := (S.request q).symm ▸ hPY
    joins_eq := (congrArg PacketRequest.retainedJoins (S.request q)).trans hjoins
  }
  request := fun q => by
    change (src K).overlay (V.state (S.history q)).request = (src K).overlay Y
    rw [S.request q]
  tests := fun q => by
    let hist : OverlayHistory V src (fun R => M.prepare (src R)) := {
      request := K
      baseHistory := S.history q
      prep_refines := (S.request q).symm ▸ hPY
      joins_eq := (congrArg PacketRequest.retainedJoins (S.request q)).trans hjoins
    }
    exact PacketTest.weaken_heq (S.request q)
      (by
        change (src K).overlay (V.state (S.history q)).request = (src K).overlay Y
        rw [S.request q])
      (S.tests q)
      (hist.workingRequest_refines_base (fun R => M.refines (src R)))
      (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY))
  lifts := fun q => by
    change (M.evaluateOverlay _ ((V.state (S.history q)).evaluation ())).lift =
      (M.evaluateOverlay hPY (S.evaluation q)).lift
    rw [M.evaluateOverlay_lift, M.evaluateOverlay_lift, S.lifts q]
  forward := S.forward
  clock_split := S.clock_split
  controls := {
    start := S.controls.start
    start_bound := fun q => by
      have hb : ((src K).overlay Y).backstep = Y.backstep := rfl
      rw [hb]
      change ((S.family.test q).weaken
        (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY))).geometry.commonStart ≤ _
      rw [(S.family.test q).weaken_commonStart_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl]
      exact S.controls.start_bound q
    path_bound := fun q => by
      have hb : ((src K).overlay Y).backstep = Y.backstep := rfl
      rw [hb]
      exact S.controls.path_bound q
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
  rate := fun q j u hu => S.rate q j u (by
    rw [(S.family.test q).geometry_backstep]
    exact hu)

theorem overlaySelectedHistoryFamily_slowStrips
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y)
    (hslow : S.SlowStrips) :
    (overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S).SlowStrips := hslow

theorem overlaySelectedHistoryFamily_valueOffsetProfile
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y)
    (x : ℕ → Space n) (center : ℕ → ℝ)
    (hprof : S.ValueOffsetProfile x center) :
    (overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S).ValueOffsetProfile x center := by
  let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons boundsOfBase hMcover hPY hjoins S
  have room (q : ℕ) (sign : Bool) (j : Fin m) :
      (S'.family.test q).geometry.room sign j = (S.family.test q).geometry.room sign j :=
    (S.family.test q).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl sign j
  have start (q : ℕ) : (S'.family.test q).geometry.commonStart =
      (S.family.test q).geometry.commonStart := (S.family.test q).geometry_backstep.symm
  change S'.ValueOffsetProfile x center
  unfold SelectedHistoryFamily.ValueOffsetProfile
  simp only [room, start]
  exact hprof

theorem overlaySelectedHistoryFamily_slowValueOffsetProfile
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y)
    (x : ℕ → Space n) (center : ℕ → ℝ)
    (hprof : S.SlowValueOffsetProfile x center) :
    (overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S).SlowValueOffsetProfile x center := by
  let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons boundsOfBase hMcover hPY hjoins S
  have room (q : ℕ) (sign : Bool) (j : Fin m) :
      (S'.family.test q).geometry.room sign j = (S.family.test q).geometry.room sign j :=
    (S.family.test q).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl sign j
  have start (q : ℕ) : (S'.family.test q).geometry.commonStart =
      (S.family.test q).geometry.commonStart := (S.family.test q).geometry_backstep.symm
  change S'.SlowValueOffsetProfile x center
  unfold SelectedHistoryFamily.SlowValueOffsetProfile
  simp only [room, start]
  exact hprof

theorem overlaySelectedHistoryFamily_imageAlong
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y) :
    S.ImageAlong OverlayHistory.baseHistory
      (overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY hjoins S) :=
  ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩

theorem CertifiedRebaseClause.toCertifiedSuccessorGrowthClause
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R, SelectedHistoryFamily V rateConstant R → Prop)
    (hrebase : CertifiedRebaseClause V rateConstant growthBound Certified) :
    CertifiedSuccessorGrowthClause V rateConstant growthBound Certified := by
  intro R S hS R' hext held hord hfits hbackground
  have hvals : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    intro q sign j z hz
    have hr := ((S.family.test q).room_ordinary_range hz).2
    rw [hord]
    exact hr
  have hwith : R.withRoom R'.ordinary = R := by
    cases R
    cases R'
    dsimp [PacketRequest.withRoom]
    congr
  have hfits' : OrdinaryRoomFits C (R.withRoom R'.ordinary) R' := by
    rw [hwith]
    exact hfits
  have hbackground' : BackgroundRoomFits C (R.withRoom R'.ordinary) R' := by
    rw [hwith]
    exact hbackground
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hminShift, hback, hshift⟩ :=
    hrebase R S hS R' hext held hvals hfits' hbackground'
  refine ⟨R'', href, hext'', ?_, hjoins, hcollar, minShift, hminShift, hback, hshift⟩
  rw [hwith] at hfits''
  exact hfits''

section RebaseHelpers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (regime_Q : PacketRegimeWitness Q)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R)))

theorem selectedRoomDomain_mem_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (t₂.geometry.room sign j).domain) :
    z ∈ (t₁.geometry.room sign j).domain := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  exact hz

theorem selectedOrdinaryValue_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (z : ℂ) :
    t₁.ordinary.value z = t₂.ordinary.value z := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedOrdinaryValue_fn_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂) :
    t₁.ordinary.value = t₂.ordinary.value := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedPath_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂) :
    t₁.path = t₂.path := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedWorkingAnchor_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂) :
    t₁.workingAnchor = t₂.workingAnchor := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedEpsilon_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (j : Fin m) :
    t₁.geometry.epsilon j = t₂.geometry.epsilon j := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedRoomStart_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (sign : Bool) (j : Fin m) :
    (t₁.geometry.room sign j).start = (t₂.geometry.room sign j).start := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedRoomGood_eq_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (sign : Bool) (j : Fin m) (u : ℝ) :
    (t₁.geometry.room sign j).good u = (t₂.geometry.room sign j).good u := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem selectedRoomCollar_iff_of_heq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {req₁ req₂ : PacketRequest m n k b} (hreq : req₁ = req₂)
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂} (h : HEq t₁ t₂)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    z ∈ (t₁.geometry.room sign j).collar ↔ z ∈ (t₂.geometry.room sign j).collar := by
  subst hreq
  have heq : t₁ = t₂ := eq_of_heq h
  subst heq
  rfl

theorem samePacketPath_of_path_and_val {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {req₁ req₂ req₃ req₄ : PacketRequest m n k b}
    {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂}
    {t₃ : PacketTest F n b req₃} {t₄ : PacketTest F n b req₄}
    (hp13 : t₁.path = t₃.path) (hp24 : t₂.path = t₄.path)
    (hv13 : t₁.ordinary.value = t₃.ordinary.value) (hv24 : t₂.ordinary.value = t₄.ordinary.value)
    (h : SamePacketPath t₃ t₄) :
    SamePacketPath t₁ t₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp13, hp24]; exact h1
  · rw [hp13, hp24]; exact h2
  · rw [hp13, hp24]; exact h3
  · rw [hp13, hp24]; exact h4
  · rw [hp13, hp24]; exact h5
  · rw [hv13, hv24]; exact h6

def joinWithRoomFull (Q S' R' : PacketRequest m n k b) (O : OrdinaryRoom n b) : PacketRequest m n k b :=
  { laterWordRequestJoin Q S' with
    ordinary := O
    ordinaryDomainRequirements := (laterWordRequestJoin Q S').ordinaryDomainRequirements ++ R'.ordinaryDomainRequirements }

theorem joinWithRoomFull_retainedJoins (Q S' R' : PacketRequest m n k b) (O : OrdinaryRoom n b) :
    (joinWithRoomFull Q S' R' O).retainedJoins = S'.retainedJoins := rfl

theorem joinWithRoomFull_ordinary (Q S' R' : PacketRequest m n k b) (O : OrdinaryRoom n b) :
    (joinWithRoomFull Q S' R' O).ordinary = O := rfl

theorem joinWithRoomFull_refines_right (Q S' R' : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hsmall : O.smaller ⊆ S'.ordinary.smaller)
    (hlarge : O.larger ⊆ S'.ordinary.larger) :
    S'.Refines (joinWithRoomFull Q S' R' O) := by
  have href := laterWordRequestJoin_refines_right Q S'
  rcases href with
    ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, _, _, hreq⟩
  refine ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, ?_, ?_, ?_⟩
  · change O.smaller ⊆ S'.ordinary.smaller; exact hsmall
  · change O.larger ⊆ S'.ordinary.larger; exact hlarge
  · intro U hU
    change U ∈ (laterWordRequestJoin Q S').ordinaryDomainRequirements ++ R'.ordinaryDomainRequirements
    exact List.mem_append_left _ (hreq U hU)

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem laterRequestExtension_joinWithRoomFull
    {W Q R' S' : PacketRequest m n k b} (O : OrdinaryRoom n b)
    (hWQ : W.NumericalControlsSame Q) (hR'S' : R'.ControlsSame S')
    (hr : LaterRequestExtension W R')
    (hsmall : O.smaller ⊆ Q.ordinary.smaller)
    (hlarge : O.larger ⊆ Q.ordinary.larger) (kept : Q.KeepsJoinedTransitions S') :
    LaterRequestExtension Q (joinWithRoomFull Q S' R' O) := by
  have hjoin := LaterRequestExtension.of_controlsSame hWQ hR'S' hr kept
  rcases hjoin with ⟨hRef, hmax, hbuf, hsafe, hcol, hnorm⟩
  rcases hRef with
    ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, _, _, hreq⟩
  refine ⟨⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, ?_, ?_, ?_⟩,
    hmax, hbuf, hsafe, hcol, hnorm⟩
  · change O.smaller ⊆ Q.ordinary.smaller; exact hsmall
  · change O.larger ⊆ Q.ordinary.larger; exact hlarge
  · intro U hU
    change U ∈ (laterWordRequestJoin Q S').ordinaryDomainRequirements ++ R'.ordinaryDomainRequirements
    exact List.mem_append_left _ (hreq U hU)

theorem prep_k_double_prime_refines
    (hsplit : PreparationRoomSplit (fun R => M.prepare (src R)))
    (K R R' R_base : PacketRequest m n k b)
    (hR : R = (src K).overlay R_base)
    (hPK : (M.prepare (src K)).Refines R_base)
    (hext : LaterRequestExtension R R') :
    let K'' := R'.withRoom K.ordinary
    let prepK'' := M.prepare (src K'')
    let O := R'.ordinary
    prepK''.Refines (joinWithRoomFull R_base prepK'' R' O) := by
  intro K'' prepK'' O
  rcases hsplit with ⟨ρ, hρ⟩
  have hprep_room : prepK''.ordinary = (M.prepare (src K)).ordinary := by
    dsimp [prepK'', K'']
    have h1 : M.prepare (src (R'.withRoom K.ordinary)) = (M.prepare (src R')).withRoom (ρ K.ordinary) :=
      hρ R' K.ordinary
    have h2 : M.prepare (src (K.withRoom K.ordinary)) = (M.prepare (src K)).withRoom (ρ K.ordinary) :=
      hρ K K.ordinary
    have hK_with : K.withRoom K.ordinary = K := by cases K; rfl
    rw [hK_with] at h2
    have hord1 : (M.prepare (src (R'.withRoom K.ordinary))).ordinary = ρ K.ordinary := by rw [h1]; rfl
    have hord2 : (M.prepare (src K)).ordinary = ρ K.ordinary := by rw [h2]; rfl
    rw [hord1, hord2]
  have hPK_small := hPK.2.2.2.2.2.2.2.2.2.2.2.1
  have hPK_large := hPK.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hext_small := hext.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hext_large := hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR_ord : R.ordinary = R_base.ordinary := by rw [hR]; rfl
  have hsmall : O.smaller ⊆ prepK''.ordinary.smaller := by
    rw [hprep_room]
    intro x hx
    have h1 := hext_small hx
    rw [hR_ord] at h1
    exact hPK_small h1
  have hlarge : O.larger ⊆ prepK''.ordinary.larger := by
    rw [hprep_room]
    intro x hx
    have h1 := hext_large hx
    rw [hR_ord] at h1
    exact hPK_large h1
  exact joinWithRoomFull_refines_right R_base prepK'' R' O hsmall hlarge

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem prep_k_double_prime_refines_of_fittedRooms
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (K R' R_base : PacketRequest m n k b)
    (hK_ref : K.Refines (R'.withRoom K.ordinary))
    (hPO : (M.prepare (src K)).Refines (R_base.withRoom R'.ordinary))
    (hfit : OrdinaryRoomFits Q (K.overlay (R_base.withRoom R'.ordinary))
      (R'.withRoom K.ordinary)) :
    let K'' := R'.withRoom K.ordinary
    let prepK'' := M.prepare (src K'')
    let O := R'.ordinary
    prepK''.Refines (joinWithRoomFull R_base prepK'' R' O) := by
  intro K'' prepK'' O
  have hsub := hkept K K'' (R_base.withRoom R'.ordinary) hK_ref rfl hfit hPO
  exact joinWithRoomFull_refines_right R_base prepK'' R' O hsub.1 hsub.2

theorem k_refines_k_double_prime
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (K R_base R R' : PacketRequest m n k b)
    (hPK : (M.prepare (src K)).Refines R_base)
    (hjoins : R_base.retainedJoins = K.retainedJoins)
    (hR : R = (src K).overlay R_base)
    (hext : LaterRequestExtension R R') :
    let K'' := R'.withRoom K.ordinary
    K.Refines K'' := by
  intro K''
  have hK_src := src_refines K
  have hR_ref := hext.1
  have hC := prep_controlsSame K
  rcases hK_src with ⟨hlab_src, -, hder_src, huse_src, -, -, htr_src, -, -, -, -, -, -, hreq_src⟩
  rcases hR_ref with ⟨hlab_R, hjoin_R, hder_R, huse_R, hweight_R, heps_R, htr_R,
    hnorm_R, hjet_R, htay_R, hback_R, -, -, hreq_R⟩
  have hPK_ref := hPK
  rcases hPK_ref with ⟨-, -, -, -, hweight_PK, heps_PK, -, hnorm_PK, hjet_PK, htay_PK, hback_PK, -, -, hreq_PK⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ (src K).labels := hlab_src hx
    have h2 : x ∈ R.labels := by rw [hR]; exact h1
    exact hlab_R h2
  · intro j hj
    have hj_R : j ∈ R.retainedJoins := by
      rw [hR]
      change j ∈ R_base.retainedJoins
      rw [hjoins]
      exact hj
    exact hjoin_R hj_R
  · intro d hd
    have h1 : d ∈ (src K).derivatives := hder_src hd
    have h2 : d ∈ R.derivatives := by rw [hR]; exact h1
    exact hder_R h2
  · intro u hu
    have h1 : u ∈ (src K).domainUses := huse_src u hu
    have h2 : u ∈ R.domainUses := by rw [hR]; exact h1
    exact huse_R u h2
  · dsimp [K'', PacketRequest.withRoom]
    have h1 : K.minimumSideWeight = (M.prepare (src K)).minimumSideWeight := hC.minimumSideWeight.symm
    rw [h1]
    have h2 : (M.prepare (src K)).minimumSideWeight ≤ R_base.minimumSideWeight := hweight_PK
    have h3 : R_base.minimumSideWeight = R.minimumSideWeight := by rw [hR]; rfl
    have h4 : R.minimumSideWeight ≤ R'.minimumSideWeight := hweight_R
    linarith
  · intro j
    dsimp [K'', PacketRequest.withRoom]
    have h1 : (M.prepare (src K)).maximumJoinEpsilon j = K.maximumJoinEpsilon j := congr_fun hC.maximumJoinEpsilon j
    rw [← h1]
    have h2 : R_base.maximumJoinEpsilon j ≤ (M.prepare (src K)).maximumJoinEpsilon j := heps_PK j
    have h3 : R.maximumJoinEpsilon j = R_base.maximumJoinEpsilon j := by rw [hR]; rfl
    have h4 : R'.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := heps_R j
    linarith
  · intro t ht
    have h1 : t ∈ (src K).transitions := htr_src t ht
    have h2 : t ∈ R.transitions := by rw [hR]; exact h1
    exact htr_R t h2
  · intro n hn
    have h1 : n ∈ (M.prepare (src K)).normalizations := by
      have hnorm := hC.normalizations
      rw [hnorm]
      exact hn
    have h2 : n ∈ R_base.normalizations := hnorm_PK h1
    have h3 : n ∈ R.normalizations := by rw [hR]; exact h2
    exact hnorm_R h3
  · dsimp [K'', PacketRequest.withRoom]
    have h1 : K.jetOrder = (M.prepare (src K)).jetOrder := hC.jetOrder.symm
    rw [h1]
    have h2 : (M.prepare (src K)).jetOrder ≤ R_base.jetOrder := hjet_PK
    have h3 : R_base.jetOrder = R.jetOrder := by rw [hR]; rfl
    have h4 : R.jetOrder ≤ R'.jetOrder := hjet_R
    omega
  · dsimp [K'', PacketRequest.withRoom]
    have h1 : K.taylorOrder = (M.prepare (src K)).taylorOrder := hC.taylorOrder.symm
    rw [h1]
    have h2 : (M.prepare (src K)).taylorOrder ≤ R_base.taylorOrder := htay_PK
    have h3 : R_base.taylorOrder = R.taylorOrder := by rw [hR]; rfl
    have h4 : R.taylorOrder ≤ R'.taylorOrder := htay_R
    omega
  · dsimp [K'', PacketRequest.withRoom]
    have h1 : K.backstep = (M.prepare (src K)).backstep := hC.backstep.symm
    rw [h1]
    have h2 : (M.prepare (src K)).backstep ≤ R_base.backstep := hback_PK
    have h3 : R_base.backstep = R.backstep := by rw [hR]; rfl
    have h4 : R.backstep ≤ R'.backstep := hback_R
    linarith
  · change K.ordinary.smaller ⊆ K.ordinary.smaller
    exact Set.Subset.rfl
  · change K.ordinary.larger ⊆ K.ordinary.larger
    exact Set.Subset.rfl
  · intro U hU
    have hK_PK : K.Refines (M.prepare (src K)) :=
      (src_refines K).trans (M.refines (src K))
    have hK_Rbase : K.Refines R_base := hK_PK.trans hPK
    have h1 : U ∈ R_base.ordinaryDomainRequirements := hK_Rbase.2.2.2.2.2.2.2.2.2.2.2.2.2 U hU
    have h2 : U ∈ R.ordinaryDomainRequirements := by rw [hR]; exact h1
    exact hreq_R U h2

theorem prep_refines_withRoom
    (K R_base R R' : PacketRequest m n k b)
    (hPK : (M.prepare (src K)).Refines R_base)
    (hR : R = (src K).overlay R_base)
    (hext : LaterRequestExtension R R') :
    (M.prepare (src K)).Refines (R_base.withRoom R'.ordinary) := by
  rcases hPK with
    ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, hsmall_PK, hlarge_PK, hreq⟩
  have hext_small := hext.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hext_large := hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR_ord : R.ordinary = R_base.ordinary := by rw [hR]; rfl
  refine ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, ?_, ?_, hreq⟩
  · intro x hx
    have h1 := hext_small hx
    rw [hR_ord] at h1
    exact hsmall_PK h1
  · intro x hx
    have h1 := hext_large hx
    rw [hR_ord] at h1
    exact hlarge_PK h1

theorem roomFits_src_overlay
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R)))
    (K R_base R' : PacketRequest m n k b)
    (hPO : (M.prepare (src K)).Refines (R_base.withRoom R'.ordinary)) :
    OrdinaryRoomFits Q (K.overlay (R_base.withRoom R'.ordinary))
      ((src K).overlay (R_base.withRoom R'.ordinary)) := by
  have hfit := hsrc K (R_base.withRoom R'.ordinary) hPO
  obtain ⟨hlab, -, hitem⟩ := hfit
  refine ⟨hlab, ?_, hitem⟩
  intro U hU hnot
  exact (hnot hU).elim

theorem roomFits_k_double_prime_of_R'
    (R R' : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hfits : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R') :
    OrdinaryRoomFits Q (R.withRoom R'.ordinary) (R'.withRoom O) := by
  obtain ⟨hlab, hreq, hitem⟩ := hfits
  exact ⟨hlab, hreq, hitem⟩

theorem roomFits_trans_items
    {R₁ R₂ R₃ : PacketRequest m n k b}
    (hord : R₁.ordinary = R₂.ordinary)
    (hfit1 : OrdinaryRoomFits Q R₁ R₂)
    (hfit2 : OrdinaryRoomFits Q R₂ R₃) :
    OrdinaryRoomFits Q R₁ R₃ := by
  obtain ⟨hlab1, hreq1, hitem1⟩ := hfit1
  obtain ⟨hlab2, hreq2, hitem2⟩ := hfit2
  have hroom : closure R₁.ordinary.larger = closure R₂.ordinary.larger := by rw [hord]
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with (⟨h1, h2⟩ | ⟨u, hu, hnot, hsign, hlabel⟩ | ⟨t, ht, hnot, a, ha, hcases⟩)
    · by_cases hR₂ : (sign, α) ∈ R₂.labels
      · exact hlab1 sign α hα (Or.inl ⟨hR₂, h2⟩)
      · rw [hroom]; exact hlab2 sign α hα (Or.inl ⟨h1, hR₂⟩)
    · by_cases hR₂ : u ∈ R₂.domainUses
      · exact hlab1 sign α hα (Or.inr (Or.inl ⟨u, hR₂, hnot, hsign, hlabel⟩))
      · rw [hroom]; exact hlab2 sign α hα (Or.inr (Or.inl ⟨u, hu, hR₂, hsign, hlabel⟩))
    · by_cases hR₂ : t ∈ R₂.transitions
      · exact hlab1 sign α hα (Or.inr (Or.inr ⟨t, hR₂, hnot, a, ha, hcases⟩))
      · rw [hroom]; exact hlab2 sign α hα (Or.inr (Or.inr ⟨t, ht, hR₂, a, ha, hcases⟩))
  · intro U hU hnot
    by_cases hR₂ : U ∈ R₂.ordinaryDomainRequirements
    · exact hreq1 U hR₂ hnot
    · rw [hroom]; exact hreq2 U hU hR₂
  · intro U hnew
    rcases hnew with (⟨t, ht, hnot, hdom⟩ | ⟨x, hx, hnot, hdom⟩ | ⟨u, hu, hnot, hdom⟩)
    · by_cases hR₂ : t ∈ R₂.transitions
      · exact hitem1 U (Or.inl ⟨t, hR₂, hnot, hdom⟩)
      · rw [hroom]; exact hitem2 U (Or.inl ⟨t, ht, hR₂, hdom⟩)
    · by_cases hR₂ : x ∈ R₂.labels
      · exact hitem1 U (Or.inr (Or.inl ⟨x, hR₂, hnot, hdom⟩))
      · rw [hroom]; exact hitem2 U (Or.inr (Or.inl ⟨x, hx, hR₂, hdom⟩))
    · by_cases hR₂ : u ∈ R₂.domainUses
      · exact hitem1 U (Or.inr (Or.inr ⟨u, hR₂, hnot, hdom⟩))
      · rw [hroom]; exact hitem2 U (Or.inr (Or.inr ⟨u, hu, hR₂, hdom⟩))

theorem roomFits_K_K_double_prime
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R)))
    (K R_base R R' : PacketRequest m n k b)
    (hR : R = (src K).overlay R_base)
    (hPO : (M.prepare (src K)).Refines (R_base.withRoom R'.ordinary))
    (hfits : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R') :
    let K'' := R'.withRoom K.ordinary
    OrdinaryRoomFits Q (K.overlay (R_base.withRoom R'.ordinary)) K'' := by
  intro K''
  have h1 : OrdinaryRoomFits Q (K.overlay (R_base.withRoom R'.ordinary))
    ((src K).overlay (R_base.withRoom R'.ordinary)) :=
    roomFits_src_overlay M src hsrc K R_base R' hPO
  have h2 : ((src K).overlay (R_base.withRoom R'.ordinary)) = R.withRoom R'.ordinary := by
    rw [hR]
    rfl
  rw [h2] at h1
  have h3 : OrdinaryRoomFits Q (R.withRoom R'.ordinary) K'' :=
    roomFits_k_double_prime_of_R' R R' K.ordinary hfits
  have hord : (K.overlay (R_base.withRoom R'.ordinary)).ordinary = (R.withRoom R'.ordinary).ordinary := rfl
  exact roomFits_trans_items hord h1 h3

theorem roomFits_joinWithRoomFull_of_prep
    {R_base prepK'' R R' : PacketRequest m n k b} (O : OrdinaryRoom n b)
    (hfit : OrdinaryRoomFits C (R_base.withRoom O) prepK'')
    (hfit_R' : OrdinaryRoomFits Q (R.withRoom O) R')
    (hreq_eq : R_base.ordinaryDomainRequirements = R.ordinaryDomainRequirements) :
    OrdinaryRoomFits C (R_base.withRoom O) (joinWithRoomFull R_base prepK'' R' O) := by
  obtain ⟨hlab, hreq, hitem⟩ := hfit
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with (⟨h1, h2⟩ | ⟨u, hu, hnot, hsign, hlabel⟩ | ⟨t, ht, hnot, a, ha, hcases⟩)
    · change (sign, α) ∈ R_base.labels ∪ prepK''.labels at h1
      rw [Finset.mem_union] at h1
      rcases h1 with hR | hprep
      · exact (h2 hR).elim
      · exact hlab sign α hα (Or.inl ⟨hprep, h2⟩)
    · change u ∈ R_base.domainUses ++ prepK''.domainUses at hu
      rw [List.mem_append] at hu
      rcases hu with hR | hprep
      · exact (hnot hR).elim
      · exact hlab sign α hα (Or.inr (Or.inl ⟨u, hprep, hnot, hsign, hlabel⟩))
    · change t ∈ R_base.transitions ++ prepK''.transitions at ht
      rw [List.mem_append] at ht
      rcases ht with hR | hprep
      · exact (hnot hR).elim
      · exact hlab sign α hα (Or.inr (Or.inr ⟨t, hprep, hnot, a, ha, hcases⟩))
  · intro U hU hnot
    change U ∈ (laterWordRequestJoin R_base prepK'').ordinaryDomainRequirements ++ R'.ordinaryDomainRequirements at hU
    rw [List.mem_append] at hU
    rcases hU with hword | hR'
    · change U ∈ R_base.ordinaryDomainRequirements ++ prepK''.ordinaryDomainRequirements at hword
      rw [List.mem_append] at hword
      rcases hword with hR | hprep
      · exact (hnot hR).elim
      · exact hreq U hprep hnot
    · have hnot_R : U ∉ (R.withRoom O).ordinaryDomainRequirements := by
        change U ∉ R.ordinaryDomainRequirements
        rw [← hreq_eq]
        exact hnot
      have hfit_U := hfit_R'.2.1 U hR' hnot_R
      have hroom_eq : closure (R_base.withRoom O).ordinary.larger = closure (R.withRoom O).ordinary.larger := rfl
      rw [hroom_eq]
      exact hfit_U
  · intro U hnew
    rcases hnew with (⟨t, ht, hnot, hdom⟩ | ⟨x, hx, hnot, hdom⟩ | ⟨u, hu, hnot, hdom⟩)
    · change t ∈ R_base.transitions ++ prepK''.transitions at ht
      rw [List.mem_append] at ht
      rcases ht with hR | hprep
      · exact (hnot hR).elim
      · exact hitem U (Or.inl ⟨t, hprep, hnot, hdom⟩)
    · change x ∈ R_base.labels ∪ prepK''.labels at hx
      rw [Finset.mem_union] at hx
      rcases hx with hR | hprep
      · exact (hnot hR).elim
      · exact hitem U (Or.inr (Or.inl ⟨x, hprep, hnot, hdom⟩))
    · change u ∈ R_base.domainUses ++ prepK''.domainUses at hu
      rw [List.mem_append] at hu
      rcases hu with hR | hprep
      · exact (hnot hR).elim
      · exact hitem U (Or.inr (Or.inr ⟨u, hprep, hnot, hdom⟩))

/-- The joined base request keeps the held demands of the old base request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem heldDemandsKept_joinWithRoomFull
    (V : PacketAvailability C plan_C)
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hroom : PreparationRoomOnly (fun R => M.prepare (src R)))
    (h : OverlayHistory V src (fun R => M.prepare (src R)))
    {R_base R R' : PacketRequest m n k b}
    (hR_base : (V.state h.baseHistory).request = R_base)
    (hR : R = (src h.request).overlay R_base)
    (hext : LaterRequestExtension R R') (held : HeldDemandsKept R R') :
    HeldDemandsKept R_base
      (joinWithRoomFull R_base (M.prepare (src (R'.withRoom h.request.ordinary))) R' R'.ordinary) := by
  subst hR_base hR
  obtain ⟨O', room⟩ := hroom R' h.request.ordinary
  have kept := h.step_demandsKept (fun R => M.refines (src R)) prep_controlsSame origins hext held
  dsimp only at room
  rw [room]
  obtain ⟨words, ⟨labels, uses, normals, parents, transitions⟩, entries⟩ := kept
  exact ⟨words, ⟨labels, uses, normals, parents, transitions⟩, entries⟩

theorem test_R'_refines_overlay_full
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (K R' R_base R''_base : PacketRequest m n k b)
    (href_base : (joinWithRoomFull R_base (M.prepare (src (R'.withRoom K.ordinary))) R' R'.ordinary).Refines R''_base) :
    let K'' := R'.withRoom K.ordinary
    R'.Refines ((src K'').overlay R''_base) := by
  intro K''
  have hsrc_ref := src_refines K''
  rcases hsrc_ref with
    ⟨hlabels, -, hderivatives, huses, -, -, htransitions, -, -, -, -, -, -, -⟩
  rcases href_base with
    ⟨-, hjoins, -, -, hsideWeight, hjoinEpsilon, -, hnormalizations,
      hjetOrder, htaylorOrder, hbackstep, hsmaller, hlarger, hreq⟩
  have hC : (M.prepare (src K'')).ControlsSame K'' := prep_controlsSame K''
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ K''.labels := hx
    exact hlabels h1
  · intro j hj
    have h1 : j ∈ (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).retainedJoins := by
      change j ∈ (M.prepare (src K'')).retainedJoins
      rw [hC.retainedJoins]
      exact hj
    exact hjoins h1
  · intro d hd
    have h1 : d ∈ K''.derivatives := hd
    exact hderivatives h1
  · intro u hu
    have h1 : u ∈ K''.domainUses := hu
    exact huses u h1
  · have h1 : R'.minimumSideWeight = (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).minimumSideWeight := by
      change R'.minimumSideWeight = (M.prepare (src K'')).minimumSideWeight
      rw [hC.minimumSideWeight]
      rfl
    rw [h1]
    exact hsideWeight
  · intro j
    have h1 : R'.maximumJoinEpsilon j = (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).maximumJoinEpsilon j := by
      change R'.maximumJoinEpsilon j = (M.prepare (src K'')).maximumJoinEpsilon j
      rw [congr_fun hC.maximumJoinEpsilon j]
      rfl
    rw [h1]
    exact hjoinEpsilon j
  · intro t ht
    have h1 : t ∈ K''.transitions := ht
    exact htransitions t h1
  · intro n hn
    have h1 : n ∈ (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).normalizations := by
      change n ∈ (M.prepare (src K'')).normalizations
      rw [hC.normalizations]
      exact hn
    exact hnormalizations h1
  · have h1 : R'.jetOrder = (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).jetOrder := by
      change R'.jetOrder = (M.prepare (src K'')).jetOrder
      rw [hC.jetOrder]
      rfl
    rw [h1]
    exact hjetOrder
  · have h1 : R'.taylorOrder = (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).taylorOrder := by
      change R'.taylorOrder = (M.prepare (src K'')).taylorOrder
      rw [hC.taylorOrder]
      rfl
    rw [h1]
    exact htaylorOrder
  · have h1 : R'.backstep = (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).backstep := by
      change R'.backstep = (M.prepare (src K'')).backstep
      rw [hC.backstep]
      rfl
    rw [h1]
    exact hbackstep
  · change R''_base.ordinary.smaller ⊆ R'.ordinary.smaller
    exact hsmaller
  · change R''_base.ordinary.larger ⊆ R'.ordinary.larger
    exact hlarger
  · intro U hU
    have h1 : U ∈ (joinWithRoomFull R_base (M.prepare (src K'')) R' R'.ordinary).ordinaryDomainRequirements := by
      change U ∈ (laterWordRequestJoin R_base (M.prepare (src K''))).ordinaryDomainRequirements ++ R'.ordinaryDomainRequirements
      exact List.mem_append_right _ hU
    exact hreq U h1

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem test_overlay_values
    (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ)
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant R)
    (R_base : PacketRequest m n k b)
    (S_base : SelectedHistoryFamily V U.rateConstant R_base)
    (himage : S_base.ImageAlong OverlayHistory.baseHistory S)
    (R' : PacketRequest m n k b)
    (hvals : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hz : z ∈ ((S_base.family.test q).geometry.room sign j).domain) :
    (S_base.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
  let V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons
    (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
      (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover
  let hq : V'.History := S.history q
  have hbase_eq : hq.baseHistory = S_base.history q := himage.1 q
  have hmem1 : z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).domain :=
    selectedRoomDomain_mem_of_heq (S_base.request q) (S_base.tests q) sign j z hz
  have hstate_test : (V'.state hq).family.test () =
    ((V.state hq.baseHistory).family.test ()).weaken
      (hq.workingRequest_refines_base (fun R => M.refines (src R))) := rfl
  have hmem2 : z ∈ (((V'.state hq).family.test ()).geometry.room sign j).domain := by
    rw [hstate_test]
    rw [((V.state hq.baseHistory).family.test ()).weaken_room_of_backstep
        (hq.workingRequest_refines_base (fun R => M.refines (src R))) rfl, hbase_eq]
    exact hmem1
  have hmem3 : z ∈ ((S.family.test q).geometry.room sign j).domain :=
    selectedRoomDomain_mem_of_heq (S.request q).symm (S.tests q).symm sign j z hmem2
  have hval_in := hvals q sign j z hmem3
  have hval_eq1 : ((V'.state hq).family.test ()).ordinary.value z =
      (S.family.test q).ordinary.value z :=
    selectedOrdinaryValue_eq_of_heq (S.request q) (S.tests q) z
  have hval_eq2 : ((V'.state hq).family.test ()).ordinary.value z =
      ((V.state hq.baseHistory).family.test ()).ordinary.value z := by
    rw [hstate_test]
    rfl
  have hval_eq3 : ((V.state (S_base.history q)).family.test ()).ordinary.value z =
      (S_base.family.test q).ordinary.value z :=
    selectedOrdinaryValue_eq_of_heq (S_base.request q) (S_base.tests q) z
  rw [hbase_eq] at hval_eq2
  rw [← hval_eq3, ← hval_eq2, hval_eq1]
  exact hval_in

theorem roomFits_output
    (K R_base R R' R''_base : PacketRequest m n k b)
    (hR : R = (src K).overlay R_base)
    (hfits_R' : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R')
    (hfit_base : OrdinaryRoomFits C (R_base.withRoom R'.ordinary) R''_base)
    (O_base : PacketRequest m n k b)
    (hO_ord : O_base.ordinary = R'.ordinary)
    (hfit_src : OrdinaryRoomFits Q ((R'.withRoom K.ordinary).overlay O_base) (src (R'.withRoom K.ordinary))) :
    let K'' := R'.withRoom K.ordinary
    let R'' := (src K'').overlay R''_base
    OrdinaryRoomFits Q (R.withRoom R'.ordinary) R'' := by
  intro K'' R''
  obtain ⟨hlab_R', -, hitem_R'⟩ := hfits_R'
  obtain ⟨-, hreq_base, -⟩ := hfit_base
  obtain ⟨hlab_src, -, hitem_src⟩ := hfit_src
  have hroom_src : ((R'.withRoom K.ordinary).overlay O_base).ordinary = (R.withRoom R'.ordinary).ordinary := by
    change O_base.ordinary = R'.ordinary
    exact hO_ord
  have hroom_base : (R_base.withRoom R'.ordinary).ordinary = (R.withRoom R'.ordinary).ordinary := rfl
  have hreq_eq : (R.withRoom R'.ordinary).ordinaryDomainRequirements = (R_base.withRoom R'.ordinary).ordinaryDomainRequirements := by
    rw [hR]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with (⟨h1, h2⟩ | ⟨u, hu, hnot, hsign, hlabel⟩ | ⟨t, ht, hnot, a, ha, hcases⟩)
    · change (sign, α) ∈ (src K'').labels at h1
      by_cases hK'' : (sign, α) ∈ K''.labels
      · have hR' : (sign, α) ∈ R'.labels := hK''
        have hnot_A : (sign, α) ∉ (R.withRoom R'.ordinary).labels := h2
        exact hlab_R' sign α hα (Or.inl ⟨hR', hnot_A⟩)
      · have hfit := hlab_src sign α hα (Or.inl ⟨h1, hK''⟩)
        rw [hroom_src] at hfit
        exact hfit
    · change u ∈ (src K'').domainUses at hu
      by_cases hK'' : u ∈ K''.domainUses
      · have hR' : u ∈ R'.domainUses := hK''
        have hnot_A : u ∉ (R.withRoom R'.ordinary).domainUses := hnot
        exact hlab_R' sign α hα (Or.inr (Or.inl ⟨u, hR', hnot_A, hsign, hlabel⟩))
      · have hfit := hlab_src sign α hα (Or.inr (Or.inl ⟨u, hu, hK'', hsign, hlabel⟩))
        rw [hroom_src] at hfit
        exact hfit
    · change t ∈ (src K'').transitions at ht
      by_cases hK'' : t ∈ K''.transitions
      · have hR' : t ∈ R'.transitions := hK''
        have hnot_A : t ∉ (R.withRoom R'.ordinary).transitions := hnot
        exact hlab_R' sign α hα (Or.inr (Or.inr ⟨t, hR', hnot_A, a, ha, hcases⟩))
      · have hfit := hlab_src sign α hα (Or.inr (Or.inr ⟨t, ht, hK'', a, ha, hcases⟩))
        rw [hroom_src] at hfit
        exact hfit
  · intro U hU hnot
    change U ∈ R''_base.ordinaryDomainRequirements at hU
    have hnot_base : U ∉ (R_base.withRoom R'.ordinary).ordinaryDomainRequirements := by
      rw [← hreq_eq]
      exact hnot
    have hfit := hreq_base U hU hnot_base
    rw [hroom_base] at hfit
    exact hfit
  · intro U hnew
    rcases hnew with (⟨t, ht, hnot, hdom⟩ | ⟨x, hx, hnot, hdom⟩ | ⟨u, hu, hnot, hdom⟩)
    · change t ∈ (src K'').transitions at ht
      by_cases hK'' : t ∈ K''.transitions
      · have hR' : t ∈ R'.transitions := hK''
        have hnot_A : t ∉ (R.withRoom R'.ordinary).transitions := hnot
        exact hitem_R' U (Or.inl ⟨t, hR', hnot_A, hdom⟩)
      · have hfit := hitem_src U (Or.inl ⟨t, ht, hK'', hdom⟩)
        rw [hroom_src] at hfit
        exact hfit
    · change x ∈ (src K'').labels at hx
      by_cases hK'' : x ∈ K''.labels
      · have hR' : x ∈ R'.labels := hK''
        have hnot_A : x ∉ (R.withRoom R'.ordinary).labels := hnot
        exact hitem_R' U (Or.inr (Or.inl ⟨x, hR', hnot_A, hdom⟩))
      · have hfit := hitem_src U (Or.inr (Or.inl ⟨x, hx, hK'', hdom⟩))
        rw [hroom_src] at hfit
        exact hfit
    · change u ∈ (src K'').domainUses at hu
      by_cases hK'' : u ∈ K''.domainUses
      · have hR' : u ∈ R'.domainUses := hK''
        have hnot_A : u ∉ (R.withRoom R'.ordinary).domainUses := hnot
        exact hitem_R' U (Or.inr (Or.inr ⟨u, hR', hnot_A, hdom⟩))
      · have hfit := hitem_src U (Or.inr (Or.inr ⟨u, hu, hK'', hdom⟩))
        rw [hroom_src] at hfit
        exact hfit

theorem roomFits_output_complete
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R)))
    (K R_base R R' R''_base : PacketRequest m n k b)
    (hR : R = (src K).overlay R_base)
    (hfits_R' : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R')
    (hfit_base : OrdinaryRoomFits C (R_base.withRoom R'.ordinary) R''_base)
    (hprep_ref : (M.prepare (src (R'.withRoom K.ordinary))).Refines
      (joinWithRoomFull R_base (M.prepare (src (R'.withRoom K.ordinary))) R' R'.ordinary)) :
    let K'' := R'.withRoom K.ordinary
    let R'' := (src K'').overlay R''_base
    OrdinaryRoomFits Q (R.withRoom R'.ordinary) R'' := by
  intro K'' R''
  let prepK'' := M.prepare (src K'')
  let O_base := joinWithRoomFull R_base prepK'' R' R'.ordinary
  have hfit_src : OrdinaryRoomFits Q (K''.overlay O_base) (src K'') :=
    hsrc K'' O_base hprep_ref
  exact roomFits_output src K R_base R R' R''_base hR hfits_R' hfit_base O_base rfl hfit_src

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem laterRequestExtension_overlay_out
    (K R_base R R' R''_base : PacketRequest m n k b)
    (hR : R = (src K).overlay R_base)
    (hext : LaterRequestExtension R R')
    (hext_base : LaterRequestExtension R_base R''_base)
    (href_out : R'.Refines ((src (R'.withRoom K.ordinary)).overlay R''_base))
    (kept : R'.KeepsJoinedTransitions (src (R'.withRoom K.ordinary))) :
    let K'' := R'.withRoom K.ordinary
    let R'' := (src K'').overlay R''_base
    LaterRequestExtension R R'' := by
  intro K'' R''
  rcases hext with ⟨hR_ref, -, -, -, -, -, htrans⟩
  rcases hext_base with ⟨-, hbase_eps, hbase_buf, hbase_safe, hbase_col, hbase_norm, -⟩
  have href : R.Refines R'' := hR_ref.trans href_out
  refine ⟨href, ?_, ?_, ?_, ?_, ?_, fun t ht hj => htrans t (kept t ht (hR_ref.2.1 hj)) hj⟩
  · intro j hj
    have hj_base : j ∈ R_base.retainedJoins := by rw [hR] at hj; exact hj
    have h1 := hbase_eps j hj_base
    have h2 : R.maximumJoinEpsilon j = R_base.maximumJoinEpsilon j := by rw [hR]; rfl
    have h3 : R''.maximumJoinEpsilon j = R''_base.maximumJoinEpsilon j := rfl
    rw [h2, h3]
    exact h1
  · intro p hp
    have hp_base : p ∈ R_base.angularBufferPowers := by rw [hR] at hp; exact hp
    have h1 := hbase_buf p hp_base
    exact h1
  · have h1 : R''.safeIntervalLength = R''_base.safeIntervalLength := rfl
    have h2 : R.safeIntervalLength = R_base.safeIntervalLength := by rw [hR]; rfl
    rw [h1, h2]
    exact hbase_safe
  · have h1 : R.collarWindowConstant = R_base.collarWindowConstant := by rw [hR]; rfl
    have h2 : R''.collarWindowConstant = R''_base.collarWindowConstant := rfl
    rw [h1, h2]
    exact hbase_col
  · intro r hr hr_not j hj l hlj
    have hr_base : r ∈ R''_base.normalizations := hr
    have hr_not_base : r ∉ R_base.normalizations := by rw [hR] at hr_not; exact hr_not
    have hj_base : j ∈ R_base.retainedJoins := by rw [hR] at hj; exact hj
    exact hbase_norm r hr_base hr_not_base j hj_base l hlj

theorem overlay_exact_lemma
    (K Y : PacketRequest m n k b)
    (hPY : (M.prepare (src K)).Refines Y)
    (A : ControlledPacketTests F b Y Unit)
    (E : ∀ u, PacketEvaluation C (A.test u))
    (B : DifferentiatedPacketBounds A E)
    (st : PacketPathState C)
    (hb : st = { request := Y, family := A, evaluation := E, bounds := B })
    (h_prep : (M.prepare (src K)).Refines st.request) :
    let st_out : PacketPathState Q := {
      request := (src K).overlay st.request,
      family := st.family.weaken (PacketRequest.overlay_refines_right ((M.refines (src K)).trans h_prep)) rfl,
      evaluation := fun u => M.evaluateOverlay h_prep (st.evaluation u),
      bounds := (boundsOfBase Unit h_prep st.family st.evaluation st.bounds).some
    }
    ∃ bounds', st_out = {
      request := (src K).overlay Y,
      family := A.weaken (PacketRequest.overlay_refines_right ((M.refines (src K)).trans hPY)) rfl,
      evaluation := fun u => M.evaluateOverlay hPY (E u),
      bounds := bounds'
    } := by
  subst hb
  have h_prep_eq : h_prep = hPY := Subsingleton.elim _ _
  subst h_prep_eq
  refine ⟨_, rfl⟩

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem overlay_exact_of_base_exact
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y)
    (hExact : S.Exact) :
    let S_out := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S
    S_out.Exact := by
  intro S_out q
  obtain ⟨bounds, hb⟩ := hExact q
  have hlem := overlay_exact_lemma M src boundsOfBase K Y hPY
    (S.family.reindex (fun _ => q)) (fun _ => S.evaluation q) bounds
    (V.state (S.history q)) hb ((S.request q).symm ▸ hPY)
  obtain ⟨bounds', hb'⟩ := hlem
  exact ⟨bounds', hb'⟩

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem overlay_startFloor
    {K Y : PacketRequest m n k b}
    (hPY : (M.prepare (src K)).Refines Y)
    (hjoins : Y.retainedJoins = K.retainedJoins)
    (S : SelectedHistoryFamily V U.rateConstant Y)
    (hfloor : S.StartFloor) :
    let S_out := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S
    S_out.StartFloor := by
  intro S_out
  exact Eventually.of_forall fun q => by
    rw [(S_out.family.test q).geometry_backstep]
    exact sub_le_self _ (by norm_num)

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem overlay_expressionsKept
    {Y : PacketRequest m n k b}
    (S_base : SelectedHistoryFamily V U.rateConstant Y)
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant R)
    (himage : S_base.ImageAlong OverlayHistory.baseHistory S)
    {K' Y' : PacketRequest m n k b}
    (hPY' : (M.prepare (src K')).Refines Y')
    (hjoins' : Y'.retainedJoins = K'.retainedJoins)
    (S'_base : SelectedHistoryFamily V U.rateConstant Y')
    (hexpr : ExpressionsKept S_base.family S'_base.family) :
    let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY' hjoins' S'_base
    ExpressionsKept S.family S'.family := by
  intro S' e he
  obtain ⟨t, ht, het⟩ := himage.2.2 e he
  obtain ⟨u, hu, htu⟩ := hexpr t ht
  exact ⟨u, hu, het.trans htu⟩

theorem overlay_sinceAnchor
    {K' Y' : PacketRequest m n k b}
    (hPY' : (M.prepare (src K')).Refines Y')
    (hjoins' : Y'.retainedJoins = K'.retainedJoins)
    (S'_base : SelectedHistoryFamily V U.rateConstant Y')
    (hthresh : ∃ t ∈ S'_base.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY' hjoins' S'_base
    ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor :=
  hthresh

theorem overlay_horizontalPhase
    {K' Y' : PacketRequest m n k b}
    (hPY' : (M.prepare (src K')).Refines Y')
    (hjoins' : Y'.retainedJoins = K'.retainedJoins)
    (S'_base : SelectedHistoryFamily V U.rateConstant Y')
    (hphase : UniformHorizontalPhase S'_base.family) :
    let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY' hjoins' S'_base
    UniformHorizontalPhase S'.family := by
  obtain ⟨c, u, hc⟩ :=
  hphase
  refine ⟨c, u, fun q sign j z hz => hc q sign j z ?_⟩
  exact (S'_base.family.test q).weaken_domain_subset
    (PacketRequest.overlay_refines_right ((M.refines (src K')).trans hPY')) hz

/-- The output plan keeps the transition entries at earlier joins.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem overlay_successor
    (shift : ℝ)
    {K Y : PacketRequest m n k b}
    (S_base : SelectedHistoryFamily V U.rateConstant Y)
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant R)
    (himage : S_base.ImageAlong OverlayHistory.baseHistory S)
    (hR : R = (src K).overlay Y)
    {K' Y' : PacketRequest m n k b}
    (hPY' : (M.prepare (src K')).Refines Y')
    (hjoins' : Y'.retainedJoins = K'.retainedJoins)
    (S'_base : SelectedHistoryFamily V U.rateConstant Y')
    (hsucc : S_base.Successor shift S'_base) :
    let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY' hjoins' S'_base
    S.Successor shift S' := by
  intro S' q
  obtain ⟨hpath_base, hanchor_base, hlift_base, hjoins_base⟩ := hsucc q
  let V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
    hworking hcomparisons
    (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
      (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover
  let hq : V'.History := S.history q
  have hbase_eq : hq.baseHistory = S_base.history q := himage.1 q

  have hpath1 : (S.family.test q).path = ((V'.state hq).family.test ()).path :=
    (selectedPath_eq_of_heq (S.request q) (S.tests q)).symm
  have hpath2 : ((V'.state hq).family.test ()).path =
      ((V.state (S_base.history q)).family.test ()).path :=
    congr_arg (fun h => ((V.state h).family.test ()).path) hbase_eq
  have hpath3 : ((V.state (S_base.history q)).family.test ()).path =
      (S_base.family.test q).path :=
    selectedPath_eq_of_heq (S_base.request q) (S_base.tests q)
  have hpath_S : (S.family.test q).path = (S_base.family.test q).path :=
    hpath1.trans (hpath2.trans hpath3)
  have hpath_S' : (S'.family.test q).path = (S'_base.family.test q).path := rfl

  have hval1 : (S.family.test q).ordinary.value = ((V'.state hq).family.test ()).ordinary.value :=
    (selectedOrdinaryValue_fn_eq_of_heq (S.request q) (S.tests q)).symm
  have hval2 : ((V'.state hq).family.test ()).ordinary.value =
      ((V.state (S_base.history q)).family.test ()).ordinary.value :=
    congr_arg (fun h => ((V.state h).family.test ()).ordinary.value) hbase_eq
  have hval3 : ((V.state (S_base.history q)).family.test ()).ordinary.value =
      (S_base.family.test q).ordinary.value :=
    selectedOrdinaryValue_fn_eq_of_heq (S_base.request q) (S_base.tests q)
  have hval_S : (S.family.test q).ordinary.value = (S_base.family.test q).ordinary.value :=
    hval1.trans (hval2.trans hval3)
  have hval_S' : (S'.family.test q).ordinary.value = (S'_base.family.test q).ordinary.value := rfl

  have hanchor1 : (S.family.test q).workingAnchor = ((V'.state hq).family.test ()).workingAnchor :=
    (selectedWorkingAnchor_eq_of_heq (S.request q) (S.tests q)).symm
  have hanchor2 : ((V'.state hq).family.test ()).workingAnchor =
      ((V.state (S_base.history q)).family.test ()).workingAnchor :=
    congr_arg (fun h => ((V.state h).family.test ()).workingAnchor) hbase_eq
  have hanchor3 : ((V.state (S_base.history q)).family.test ()).workingAnchor =
      (S_base.family.test q).workingAnchor :=
    selectedWorkingAnchor_eq_of_heq (S_base.request q) (S_base.tests q)
  have hanchor_S : (S.family.test q).workingAnchor = (S_base.family.test q).workingAnchor :=
    hanchor1.trans (hanchor2.trans hanchor3)
  have hanchor_S' : (S'.family.test q).workingAnchor = (S'_base.family.test q).workingAnchor := rfl

  have heps_S : ∀ j, (S.family.test q).geometry.epsilon j = (S_base.family.test q).geometry.epsilon j := by
    intro j
    have h1 : (S.family.test q).geometry.epsilon j = ((V'.state hq).family.test ()).geometry.epsilon j :=
      (selectedEpsilon_eq_of_heq (S.request q) (S.tests q) j).symm
    have h2 : ((V'.state hq).family.test ()).geometry.epsilon j =
        ((V.state (S_base.history q)).family.test ()).geometry.epsilon j :=
      congr_arg (fun h => ((V.state h).family.test ()).geometry.epsilon j) hbase_eq
    have h3 : ((V.state (S_base.history q)).family.test ()).geometry.epsilon j =
        (S_base.family.test q).geometry.epsilon j :=
      selectedEpsilon_eq_of_heq (S_base.request q) (S_base.tests q) j
    exact h1.trans (h2.trans h3)
  have heps_S' : ∀ j, (S'.family.test q).geometry.epsilon j = (S'_base.family.test q).geometry.epsilon j := fun _ => rfl

  have hstart_S : ∀ sign j, ((S.family.test q).geometry.room sign j).start =
      ((S_base.family.test q).geometry.room sign j).start := by
    intro sign j
    rw [(S.family.test q).geometry.common_start, (S_base.family.test q).geometry.common_start,
      (S.family.test q).geometry_backstep, (S_base.family.test q).geometry_backstep, hanchor_S,
      show R.backstep = Y.backstep by rw [hR]; rfl]
  have hroom_S' : ∀ sign j, (S'.family.test q).geometry.room sign j =
      (S'_base.family.test q).geometry.room sign j :=
    (S'_base.family.test q).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines (src K')).trans hPY')) rfl
  have hstart_S' : ∀ sign j, ((S'.family.test q).geometry.room sign j).start =
      ((S'_base.family.test q).geometry.room sign j).start :=
    fun sign j => congrArg BandRoom.start (hroom_S' sign j)

  have hgood_S : ∀ sign j u, ((S.family.test q).geometry.room sign j).good u = ((S_base.family.test q).geometry.room sign j).good u := by
    intro sign j u
    have h1 : ((S.family.test q).geometry.room sign j).good u = (((V'.state hq).family.test ()).geometry.room sign j).good u :=
      (selectedRoomGood_eq_of_heq (S.request q) (S.tests q) sign j u).symm
    have h2 : (((V'.state hq).family.test ()).geometry.room sign j).good u =
        (((V.state (S_base.history q)).family.test ()).geometry.room sign j).good u :=
      congr_arg (fun h => (((V.state h).family.test ()).geometry.room sign j).good u) hbase_eq
    have h3 : (((V.state (S_base.history q)).family.test ()).geometry.room sign j).good u =
        ((S_base.family.test q).geometry.room sign j).good u :=
      selectedRoomGood_eq_of_heq (S_base.request q) (S_base.tests q) sign j u
    exact h1.trans (h2.trans h3)
  have hgood_S' : ∀ sign j u, ((S'.family.test q).geometry.room sign j).good u = ((S'_base.family.test q).geometry.room sign j).good u := fun _ _ _ => rfl

  have hcollar_S : ∀ sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar ↔ z ∈ ((S_base.family.test q).geometry.room sign j).collar := by
    intro sign j z
    have h1 : z ∈ ((S.family.test q).geometry.room sign j).collar ↔ z ∈ (((V'.state hq).family.test ()).geometry.room sign j).collar :=
      (selectedRoomCollar_iff_of_heq (S.request q) (S.tests q) sign j z).symm
    have h2 : z ∈ (((V'.state hq).family.test ()).geometry.room sign j).collar ↔
        z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).collar := by
      change z ∈ ((((V.state hq.baseHistory).family.test ()).weaken
        (hq.workingRequest_refines_base (fun R => M.refines (src R)))).geometry.room sign j).collar ↔ _
      rw [((V.state hq.baseHistory).family.test ()).weaken_room_of_backstep
        (hq.workingRequest_refines_base (fun R => M.refines (src R))) rfl, hbase_eq]
    have h3 : z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).collar ↔
        z ∈ ((S_base.family.test q).geometry.room sign j).collar :=
      selectedRoomCollar_iff_of_heq (S_base.request q) (S_base.tests q) sign j z
    exact h1.trans (h2.trans h3)
  have hcollar_S' : ∀ sign j z, z ∈ ((S'.family.test q).geometry.room sign j).collar ↔ z ∈ ((S'_base.family.test q).geometry.room sign j).collar := by
    intro sign j z
    rw [hroom_S']

  have hlift1 : (S.evaluation q).lift = ((V'.state hq).evaluation ()).lift := (S.lifts q).symm
  have hlift2 : ((V'.state hq).evaluation ()).lift =
      ((V.state (S_base.history q)).evaluation ()).lift := by
    change (M.evaluateOverlay _ ((V.state hq.baseHistory).evaluation ())).lift = _
    rw [M.evaluateOverlay_lift]
    exact congr_arg (fun h => ((V.state h).evaluation ()).lift) hbase_eq
  have hlift3 : ((V.state (S_base.history q)).evaluation ()).lift =
      (S_base.evaluation q).lift := S_base.lifts q
  have hlift_S : (S.evaluation q).lift = (S_base.evaluation q).lift :=
    hlift1.trans (hlift2.trans hlift3)
  have hlift_S' : (S'.evaluation q).lift = (S'_base.evaluation q).lift := by
    change (M.evaluateOverlay _ (S'_base.evaluation q)).lift = _
    rw [M.evaluateOverlay_lift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact samePacketPath_of_path_and_val hpath_S hpath_S' hval_S hval_S' hpath_base
  · rw [hanchor_S', hanchor_S]
    exact hanchor_base
  · rw [hlift_S', hlift_S]
    exact hlift_base
  · intro sign j hj
    have hj_base : j ∈ Y.retainedJoins := by
      rw [hR] at hj
      exact hj
    obtain ⟨heps, hgood, hcollar⟩ := hjoins_base sign j hj_base
    refine ⟨?_, ?_, ?_⟩
    · rw [heps_S' j, heps_S j]
      exact heps
    · intro u hu' hu
      rw [hstart_S' sign j] at hu'
      rw [hstart_S sign j] at hu
      rw [hgood_S' sign j u, hgood_S sign j u]
      exact hgood u hu' hu
    · intro z hz hstart
      rw [hcollar_S' sign j z] at hz
      rw [hstart_S sign j] at hstart
      rw [hcollar_S sign j z]
      exact hcollar z hz hstart

theorem growthExtension_withRoom
    (L R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hL : L.GrowthExtension R) :
    (L.withRoom O).GrowthExtension (R.withRoom O) := by
  rcases hL with ⟨href, hjoins, hderivs, heps, hnorm, hjet, htay, hback, hbuf, hsafe, hcol⟩
  rcases href with
    ⟨hlabels, -, -, huses, hweight, -, htrans, -, -, -, -, _, _, hreq⟩
  refine ⟨⟨hlabels, ?_, hderivs, huses, hweight, ?_, htrans, ?_, ?_, ?_, ?_,
    Set.Subset.rfl, Set.Subset.rfl, hreq⟩, hjoins, hderivs, heps, hnorm, hjet, htay, hback, hbuf, hsafe, hcol⟩
  · change L.retainedJoins ⊆ R.retainedJoins
    rw [hjoins]
  · intro j
    have h1 : (R.withRoom O).maximumJoinEpsilon j = R.maximumJoinEpsilon j := rfl
    have h2 : (L.withRoom O).maximumJoinEpsilon j = L.maximumJoinEpsilon j := rfl
    rw [h1, h2, heps]
  · change L.normalizations ⊆ R.normalizations
    rw [hnorm]
  · change L.jetOrder ≤ R.jetOrder
    rw [hjet]
  · change L.taylorOrder ≤ R.taylorOrder
    rw [htay]
  · change L.backstep ≤ R.backstep
    rw [hback]

theorem sameGrowthShape_withRoom
    (L : PacketRequest m n k b) (O : OrdinaryRoom n b) :
    (L.withRoom O).SameGrowthShape L :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem growthExtension_trans_joinWithRoomFull
    (Q S' R' L : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (hLS' : L.GrowthExtension S')
    (hS'ref : S'.Refines (joinWithRoomFull Q S' R' O)) :
    L.GrowthExtension (joinWithRoomFull Q S' R' O) := by
  let R'_base := joinWithRoomFull Q S' R' O
  have href : L.Refines R'_base := hLS'.refines.trans hS'ref
  refine ⟨href, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : R'_base.retainedJoins = S'.retainedJoins := rfl
    rw [h1]
    exact hLS'.retainedJoins
  · exact hLS'.derivatives.trans hS'ref.2.2.1
  · have h1 : R'_base.maximumJoinEpsilon = S'.maximumJoinEpsilon := rfl
    rw [h1]
    exact hLS'.maximumJoinEpsilon
  · have h1 : R'_base.normalizations = S'.normalizations := rfl
    rw [h1]
    exact hLS'.normalizations
  · have h1 : R'_base.jetOrder = S'.jetOrder := rfl
    rw [h1]
    exact hLS'.jetOrder
  · have h1 : R'_base.taylorOrder = S'.taylorOrder := rfl
    rw [h1]
    exact hLS'.taylorOrder
  · have h1 : R'_base.backstep = S'.backstep := rfl
    rw [h1]
    exact hLS'.backstep
  · have h1 : R'_base.angularBufferPowers = S'.angularBufferPowers := rfl
    rw [h1]
    exact hLS'.angularBufferPowers
  · have h1 : R'_base.safeIntervalLength = S'.safeIntervalLength := rfl
    rw [h1]
    exact hLS'.safeIntervalLength
  · have h1 : R'_base.collarWindowConstant = S'.collarWindowConstant := rfl
    rw [h1]
    exact hLS'.collarWindowConstant

theorem growthAt_overlay_step
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    {ι : Type} {K'' R''_base L : PacketRequest m n k b}
    (hPY'' : (M.prepare (src K'')).Refines R''_base)
    (A_base : ControlledPacketTests F b R''_base ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (hL_K : (L.withRoom K''.ordinary).GrowthExtension K'')
    (hbase : PacketLabelGrowth A_base E_base (M.prepare (L.withRoom K''.ordinary)) (U.growthBound (M.prepare (L.withRoom K''.ordinary)))) :
    PacketLabelGrowth
      (A_base.weaken
        (PacketRequest.overlay_refines_right ((M.refines (src K'')).trans hPY'')) rfl)
      (fun i => M.evaluateOverlay hPY'' (E_base i))
      L (M.growthTransport L (U.growthBound (M.prepare L))) := by
  let L_K := L.withRoom K''.ordinary
  have hgrow_LK := overlayTransportGrowth M src src_refines prep_controlsSame hPY'' A_base E_base
    (U.growthBound (M.prepare L_K)) hL_K hbase
  have hshape : L_K.SameGrowthShape L := sameGrowthShape_withRoom L K''.ordinary
  have hshape_prep : (M.prepare L_K).SameGrowthShape (M.prepare L) :=
    (M.growthControlInvariant L_K L hshape).2
  have hbound : U.growthBound (M.prepare L_K) = U.growthBound (M.prepare L) :=
    U.growthBound_sameShape (M.prepare L_K) (M.prepare L) hshape_prep
  have htrans : M.growthTransport L_K (U.growthBound (M.prepare L_K)) =
      M.growthTransport L (U.growthBound (M.prepare L)) := by
    rw [hbound]
    exact (M.growthControlInvariant L_K L hshape).1 (U.growthBound (M.prepare L))
  rw [htrans] at hgrow_LK
  exact PacketLabelGrowth.of_sameShape (PacketRequest.SameGrowthShape.symm hshape) hgrow_LK


end RebaseHelpers

/-- The family clauses of the overlay availability of a prepared evaluation map whose output
bounds come from the base bounds.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem PacketAvailability.ofPreparedEvaluationMap_forwardFamilies_of_transport_of_fittedRooms
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (regime_Q : PacketRegimeWitness Q)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hkept : PreparationKeepsFittedRooms Q (fun R => M.prepare (src R)))
    (hroom : PreparationRoomOnly (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R))) :
    ForwardFamilyClauses
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
      (U.TransportCertificate
        (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        OverlayHistory.baseHistory U.rateConstant
        (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) := by
  have _ := regime_Q
  have aimed_clause : CertifiedAimedGrowthClause
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
      (U.TransportCertificate
        (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        OverlayHistory.baseHistory U.rateConstant
        (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) := by
    intro p Mc R T hT
    have hw := hworking R
    let S_src := src R
    let prepR := M.prepare S_src
    have hsmall : ((src R).overlay (plan_C prepR).working).ordinary.smaller ⊆
        (plan_C prepR).working.ordinary.smaller := Set.Subset.rfl
    let T' := PacketTargets.ofEq hw T
    let T_base := T'.ofRestrictionSmaller P hsmall
    have hpoint_eq : T_base.point = T.point := PacketTargets.ofEq_point hw T
    have hlift_eq : T_base.lift = T.lift := PacketTargets.ofEq_lift hw T
    have hT_base : ∀ q, OrdinaryConstraint b Mc (fun j => (T_base.point q (Fin.castAdd k j) : ℂ)) := by
      intro q
      rw [congrFun hpoint_eq q]
      exact hT q
    obtain ⟨σ, lead, S_base, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hordinaryConstraint, hcert, hgrowth, hprof⟩ :=
      U.forward_families.aimed p Mc prepR T_base hT_base
    have hPY : prepR.Refines (plan_C prepR).working := (plan_C prepR).refines
    have hjoins : (plan_C prepR).working.retainedJoins = R.retainedJoins :=
      (V.initial_joins prepR).trans (prep_controlsSame R).retainedJoins
    let S_out := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base
    let S_final := S_out.ofEq hw.symm
    refine ⟨σ, lead, S_final, hσ, hlead, hleadTendsto, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      have h1 : (S_final.family.test q).path.anchor = (S_base.family.test q).path.anchor := by
        rw [SelectedHistoryFamily.ofEq_test_anchor hw.symm]
        rfl
      have h2 : (S_final.family.test q).workingAnchor = (S_base.family.test q).workingAnchor := by
        rw [SelectedHistoryFamily.ofEq_test_workingAnchor hw.symm]
        rfl
      rw [h1, h2]
      exact hanchor q
    · intro q
      have h1 : ((S_final.family.test q).input (((S_final.family.test q).workingAnchor + lead q : ℝ) : ℂ)) =
          ((S_base.family.test q).input (((S_base.family.test q).workingAnchor + lead q : ℝ) : ℂ)) := by
        rw [SelectedHistoryFamily.ofEq_test_input hw.symm,
          SelectedHistoryFamily.ofEq_test_workingAnchor hw.symm]
        rfl
      have h2 : ((S_base.family.test q).input (((S_base.family.test q).workingAnchor + lead q : ℝ) : ℂ)) =
          fun j => (T.point (σ q) j : ℂ) := by
        rw [hinput q, congrFun hpoint_eq (σ q)]
      exact h1.trans h2
    · intro q
      have h1 : ((S_final.evaluation q).lift true Q.firstBand) =
          (S_out.evaluation q).lift true Q.firstBand :=
        SelectedHistoryFamily.ofEq_eval_lift hw.symm S_out q true Q.firstBand
      have hband : Q.firstBand = C.firstBand :=
        Fin.ext (Q.firstBand_zero.trans C.firstBand_zero.symm)
      have h2 : (S_out.evaluation q).lift true Q.firstBand =
          (S_base.evaluation q).lift true C.firstBand := by
        change (M.evaluateOverlay hPY (S_base.evaluation q)).lift true Q.firstBand = _
        rw [M.evaluateOverlay_lift, hband]
      have h3 : (S_base.evaluation q).lift true C.firstBand = T.lift (σ q) := by
        rw [hlift q, congrFun hlift_eq (σ q)]
      exact h1.trans (h2.trans h3)
    · apply SelectedHistoryFamily.ofEq_slowStrips hw.symm S_out
      exact overlaySelectedHistoryFamily_slowStrips V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base hslow
    · intro q z
      have h1 : (S_final.family.test q).ordinary.value z = (S_base.family.test q).ordinary.value z := by
        rw [SelectedHistoryFamily.ofEq_test_ordinary_value hw.symm]
        rfl
      rw [h1]
      exact hordinaryConstraint q z
    · apply SelectedHistoryFamily.ofEq_transportCertificate hw.symm S_out
      refine ⟨⟨(plan_C prepR).working, S_base,
        overlaySelectedHistoryFamily_imageAlong V U P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base,
        hcert⟩, ?_⟩
      intro L hL
      exact overlayWorkingGrowth V U M src hPY S_base.family S_base.evaluation hL
        (U.certified_growth (plan_C prepR).working S_base hcert)
    · apply SelectedHistoryFamily.ofEq_growthAt
      intro L hL
      have hprepL : (M.prepare L).GrowthExtension prepR :=
        preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL
      have hbase := hgrowth (M.prepare L) hprepL
      refine ⟨?_, ?_⟩
      · exact overlayTransportGrowth M src src_refines prep_controlsSame hPY S_base.family
          S_base.evaluation (U.growthBound (M.prepare L)) hL hbase.1
      · intro q
        exact overlayTransportGrowth M src src_refines prep_controlsSame ((S_base.request q).symm ▸ hPY)
          (V.state (S_base.history q)).family (V.state (S_base.history q)).evaluation
          (U.growthBound (M.prepare L)) hL (hbase.2 q)
    · apply SelectedHistoryFamily.ofEq_slowValueOffsetProfile_target hw.symm S_out
      exact overlaySelectedHistoryFamily_slowValueOffsetProfile V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base _ _ (hpoint_eq ▸ hprof)
  have probes_clause : ∀ K : Set (ComplexSpace n), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
      CertifiedRequestProbeGrowthClause
        (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        U.rateConstant (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
        (U.TransportCertificate
          (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
            hworking hcomparisons
            (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
              (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
          OverlayHistory.baseHistory U.rateConstant
          (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) K := by
    intro K hK hKb A p Mc R₀ hR₀
    let prepR₀ := M.prepare (src R₀)
    have h_prep_joins : prepR₀.retainedJoins = ∅ := by
      rw [(prep_controlsSame R₀).retainedJoins, hR₀]
    let A_base := packetRestriction_source_regime P A
    obtain ⟨room, hro, hbr, hroom⟩ :=
      U.forward_families.probes K hK hKb A_base p Mc prepR₀ h_prep_joins
    refine ⟨room ∩ Q.ordinaryDomain, hro.inter Q.ordinaryDomain_open, ⟨hbr, Q.ordinary_contains⟩, ?_⟩
    intro t ht hM
    obtain ⟨R₁_base, R_base, S_base, targets_base, lead, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      c12, c13, c14, c15, c16, index, hindex, hpt⟩ := hroom t ht.1 hM
    have htarg_adm : ∀ q, targets_base.point q ∈ Q.realDomain := by
      intro q
      rw [Q.real_domain_product]
      refine ⟨?_, ?_⟩
      · have hord : (fun j => targets_base.point q (Fin.castAdd k j)) = t :=
          funext fun j => c9 q j
        rw [hord]
        exact ht.2
      · have hA : (fun j => A.point (index q) (Fin.natAdd n j)) ∈ Q.freeDomain := by
          have hadm := A.admissible (index q)
          rw [Q.real_domain_product] at hadm
          exact hadm.2
        rw [hpt q]
        exact hA
    let targets_Q := (packetTargets_of_restriction_targets P targets_base htarg_adm).withOverlayLeft (src R₀)
    have hPY : (M.prepare (src R₀)).Refines R_base :=
      c1.refines.trans c2
    have hPY₁ : (M.prepare (src R₀)).Refines R₁_base :=
      c1.refines
    have hjoins : R_base.retainedJoins = R₀.retainedJoins := by
      rw [c3, hR₀]
    let S_out := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base
    let R₁ := (src R₀).overlay R₁_base
    let R_out := (src R₀).overlay R_base
    refine ⟨R₁, R_out, S_out, targets_Q, lead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, index, hindex, ?_⟩
    · exact growthExtension_overlay_prescribed M src src_refines prep_controlsSame c1
    · exact overlay_refines_overlay_of_refines (src R₀) R₁_base R_base c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · intro q
      exact c8 q
    · intro q j
      exact c9 q j
    · intro q
      exact c10 q
    · intro q
      have hband : Q.firstBand = C.firstBand :=
        Fin.ext (Q.firstBand_zero.trans C.firstBand_zero.symm)
      have h1 : (S_out.evaluation q).lift true Q.firstBand =
          (S_base.evaluation q).lift true C.firstBand := by
        change (M.evaluateOverlay hPY (S_base.evaluation q)).lift true Q.firstBand = _
        rw [M.evaluateOverlay_lift, hband]
      rw [h1]
      exact c11 q
    · intro r ε hr hε
      exact c12 r ε hr hε
    · intro q z
      exact c13 q z
    · refine ⟨⟨R_base, S_base,
        overlaySelectedHistoryFamily_imageAlong V U P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base,
        c14⟩, ?_⟩
      intro L hL
      exact overlayWorkingGrowth V U M src hPY S_base.family S_base.evaluation hL
        (U.certified_growth R_base S_base c14)
    · intro L hL
      refine ⟨?_, ?_⟩
      · exact overlayGrowthAt V U M src hPY hPY₁ S_base.family S_base.evaluation hL
          (fun L₀ hL₀ => (c15 L₀ hL₀).1)
      · intro q
        exact overlayGrowthAt V U M src ((S_base.request q).symm ▸ hPY)
          hPY₁ (V.state (S_base.history q)).family
          (V.state (S_base.history q)).evaluation hL (fun L₀ hL₀ => (c15 L₀ hL₀).2 q)
    · exact overlaySelectedHistoryFamily_valueOffsetProfile V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY hjoins S_base _ _ c16
    · intro q
      exact hpt q
  have rebase_clause : CertifiedRebaseClause
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
      (U.TransportCertificate
        (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        OverlayHistory.baseHistory U.rateConstant
        (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) := by
    intro R S hcert R' hext held hvals hfits _
    let V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons
      (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
        (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover
    obtain ⟨⟨R_base, S_base, himage, hcert_base⟩, -⟩ := hcert
    let h₀ : V'.History := S.history 0
    let K := h₀.request
    have hbase₀_eq : h₀.baseHistory = S_base.history 0 := himage.1 0
    have hR_base : (V.state h₀.baseHistory).request = R_base := by
      rw [hbase₀_eq]
      exact S_base.request 0
    have hR : R = (src K).overlay R_base := by
      have h1 : (V'.state h₀).request = R := S.request 0
      have h2 : (V'.state h₀).request = (src K).overlay (V.state h₀.baseHistory).request := rfl
      rw [← h1, h2, hR_base]
    have hPK : (M.prepare (src K)).Refines R_base := by
      have h1 := h₀.prep_refines
      rw [hR_base] at h1
      exact h1
    have hjoins : R_base.retainedJoins = K.retainedJoins := by
      have h1 := h₀.joins_eq
      rw [hR_base] at h1
      exact h1
    let K'' := R'.withRoom K.ordinary
    let prepK'' := M.prepare (src K'')
    let O := R'.ordinary
    let R'_base := joinWithRoomFull R_base prepK'' R' O
    have hext_base : LaterRequestExtension R_base R'_base := by
      have hWQ : R.NumericalControlsSame R_base := by
        rw [hR]
        exact PacketRequest.overlay_controls (src K) R_base
      have hR'K'' : R'.ControlsSame K'' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hR'S' : R'.ControlsSame prepK'' := hR'K''.trans (prep_controlsSame K'').symm
      have hsmall : O.smaller ⊆ R_base.ordinary.smaller := by
        have h1 := hext.1.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : R.ordinary = R_base.ordinary := by rw [hR]; rfl
        rw [h2] at h1
        exact h1
      have hlarge : O.larger ⊆ R_base.ordinary.larger := by
        have h1 := hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : R.ordinary = R_base.ordinary := by rw [hR]; rfl
        rw [h2] at h1
        exact h1
      refine laterRequestExtension_joinWithRoomFull O hWQ hR'S' hext hsmall hlarge ?_
      intro t ht hj
      obtain ⟨u, hu, eq, use⟩ := M.prepare_transitions (src K'') (src K) t ht
      rw [hR] at hext
      have held : u.band ∈ R_base.retainedJoins := eq.symm ▸ hj
      have previous := src_transitions K'' u hu (hext.1.2.1 held)
      exact hPK.2.2.2.2.2.2.1 t (use (hext.2.2.2.2.2.2 u previous held))
    have hvals_base : ∀ q sign (j : Fin m) z, z ∈ ((S_base.family.test q).geometry.room sign j).domain →
        (S_base.family.test q).ordinary.value z ∈ R'_base.ordinary.larger := by
      intro q sign j z hz
      change (S_base.family.test q).ordinary.value z ∈ O.larger
      exact test_overlay_values V U P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase hMcover
        q sign j z R S R_base S_base himage R' hvals hz
    have hK_ref_K'' : K.Refines K'' :=
      k_refines_k_double_prime M src src_refines prep_controlsSame K R_base R R' hPK hjoins hR hext
    have hPO : (M.prepare (src K)).Refines (R_base.withRoom O) :=
      prep_refines_withRoom M src K R_base R R' hPK hR hext
    have hfit_K_K'' : OrdinaryRoomFits Q (K.overlay (R_base.withRoom O)) K'' :=
      roomFits_K_K_double_prime M src hsrc K R_base R R' hR hPO hfits
    have hprep_roomFits : OrdinaryRoomFits C (R_base.withRoom O) prepK'' :=
      hprep.prepare_roomFits K K'' (R_base.withRoom O) hK_ref_K'' hfit_K_K'' hPO
    have hfits_base : OrdinaryRoomFits C (R_base.withRoom R'_base.ordinary) R'_base := by
      change OrdinaryRoomFits C (R_base.withRoom O) (joinWithRoomFull R_base prepK'' R' O)
      have hreq_eq : R_base.ordinaryDomainRequirements = R.ordinaryDomainRequirements := by rw [hR]; rfl
      exact roomFits_joinWithRoomFull_of_prep O hprep_roomFits hfits hreq_eq
    have hheld_base : HeldDemandsKept R_base R'_base :=
      heldDemandsKept_joinWithRoomFull M src V prep_controlsSame origins hroom h₀ hR_base hR hext held
    have hbackground_base : BackgroundRoomFits C (R_base.withRoom R'_base.ordinary) R'_base :=
      U.certified_background_later R_base S_base hcert_base R'_base hext_base hheld_base hfits_base
    obtain ⟨R''_base, href_base, hext''_base, hfits''_base, hjoins_base, hcollar_base, minShift, hminShift, hback_base, hshift_base⟩ :=
      U.forward_families.rebase R_base S_base hcert_base R'_base hext_base hheld_base hvals_base hfits_base
        hbackground_base
    let R'' := (src K'').overlay R''_base
    have href_out : R'.Refines R'' :=
      test_R'_refines_overlay_full M src src_refines prep_controlsSame K R' R_base R''_base href_base
    have hext_out : LaterRequestExtension R R'' :=
      laterRequestExtension_overlay_out src K R_base R R' R''_base hR hext hext''_base href_out (src_transitions K'')
    have hprep_ref : prepK''.Refines (joinWithRoomFull R_base prepK'' R' R'.ordinary) :=
      prep_k_double_prime_refines_of_fittedRooms M src hkept K R' R_base
        hK_ref_K'' hPO hfit_K_K''
    have hfit_out : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R'' :=
      roomFits_output_complete M src hsrc K R_base R R' R''_base hR hfits hfits''_base hprep_ref
    have hjoins_out : R''.retainedJoins = R'.retainedJoins := by
      change R''_base.retainedJoins = R'.retainedJoins
      rw [hjoins_base]
      change (joinWithRoomFull R_base prepK'' R' O).retainedJoins = R'.retainedJoins
      rw [joinWithRoomFull_retainedJoins]
      have hC := prep_controlsSame K''
      rw [hC.retainedJoins]
      rfl
    have hcollar_out : R'.collarWindowConstant ≤ R''.collarWindowConstant := by
      change R'.collarWindowConstant ≤ R''_base.collarWindowConstant
      have h1 : R'.collarWindowConstant = prepK''.collarWindowConstant :=
        (prep_controlsSame K'').collarWindowConstant.symm
      have h2 : prepK''.collarWindowConstant = (joinWithRoomFull R_base prepK'' R' O).collarWindowConstant := rfl
      rw [h1, h2]
      exact hcollar_base
    have hback_out : R''.backstep ≤ R.backstep + minShift := by
      change R''_base.backstep ≤ R.backstep + minShift
      have hR_back : R.backstep = R_base.backstep := by rw [hR]; rfl
      rw [hR_back]
      exact hback_base
    refine ⟨R'', href_out, hext_out, hfit_out, hjoins_out, hcollar_out, minShift, hminShift, hback_out, ?_⟩
    intro shift hshift
    obtain ⟨S'_base, hexact_base, hfloor_base, hsucc_base, hexpr_base, hthresh_base, hphase_base, hcert_base', hgrowth_base⟩ :=
      hshift_base shift hshift
    have hPY'' : prepK''.Refines R''_base := hprep_ref.trans href_base
    have hjoins'' : R''_base.retainedJoins = K''.retainedJoins := by
      rw [hjoins_base]
      change (joinWithRoomFull R_base prepK'' R' O).retainedJoins = K''.retainedJoins
      rw [joinWithRoomFull_retainedJoins]
      exact (prep_controlsSame K'').retainedJoins
    let S' := overlaySelectedHistoryFamily V U P M src src_refines prep_controlsSame src_transitions origins
      hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base
    have hexact' : S'.Exact :=
      overlay_exact_of_base_exact V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base hexact_base
    have hfloor' : S'.StartFloor :=
      overlay_startFloor V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base hfloor_base
    have hsucc' : S.Successor shift S' :=
      overlay_successor V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover shift S_base R S himage hR hPY'' hjoins'' S'_base hsucc_base
    have hexpr' : ExpressionsKept S.family S'.family :=
      overlay_expressionsKept V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover S_base R S himage hPY'' hjoins'' S'_base hexpr_base
    have hthresh' : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor :=
      overlay_sinceAnchor V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base hthresh_base
    have hphase' : UniformHorizontalPhase S'.family :=
      overlay_horizontalPhase V U P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base hphase_base
    have hcert' : (U.TransportCertificate OverlayHistory.baseHistory U.rateConstant
        (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) R'' S' := by
      refine ⟨⟨R''_base, S'_base,
        overlaySelectedHistoryFamily_imageAlong V U P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons boundsOfBase hMcover hPY'' hjoins'' S'_base,
        hcert_base'⟩, ?_⟩
      intro L hL
      exact overlayWorkingGrowth V U M src hPY'' S'_base.family S'_base.evaluation hL
        (U.certified_growth R''_base S'_base hcert_base')
    have hgrowth' : S'.GrowthAt R' (fun L => M.growthTransport L (U.growthBound (M.prepare L))) := by
      intro L hL
      let L_K := L.withRoom K.ordinary
      have hL_K : L_K.GrowthExtension K'' := growthExtension_withRoom L R' K.ordinary hL
      have hprepL_K : (M.prepare L_K).GrowthExtension prepK'' :=
        preparedGrowthExtension_of_src M src src_refines prep_controlsSame hL_K
      have hprepL_R'_base : (M.prepare L_K).GrowthExtension R'_base :=
        growthExtension_trans_joinWithRoomFull R_base prepK'' R' (M.prepare L_K) O hprepL_K hprep_ref
      have hbase := hgrowth_base (M.prepare L_K) hprepL_R'_base
      refine ⟨?_, ?_⟩
      · exact growthAt_overlay_step V U M src src_refines prep_controlsSame hPY'' S'_base.family
          S'_base.evaluation hL_K hbase.1
      · intro q
        exact growthAt_overlay_step V U M src src_refines prep_controlsSame ((S'_base.request q).symm ▸ hPY'')
          (V.state (S'_base.history q)).family (V.state (S'_base.history q)).evaluation hL_K (hbase.2 q)
    exact ⟨S', hexact', hfloor', hsucc', hexpr', hthresh', hphase', hcert', hgrowth'⟩
  refine ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ rebase_clause,
    probes_clause, aimed_clause, rebase_clause⟩

/-- The room-split form of the fitted-room transport.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem PacketAvailability.ofPreparedEvaluationMap_forwardFamilies_of_transport
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (U : UniformForwardAnchorProduction C plan_C V)
    (regime_Q : PacketRegimeWitness Q)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (src R)).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines (src R)).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hMcover : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (hprep : PreparationRoomFit C Q (fun R => M.prepare (src R)))
    (hsplit : PreparationRoomSplit (fun R => M.prepare (src R)))
    (hsrc : SourceRoomFit Q src (fun R => M.prepare (src R))) :
    ForwardFamilyClauses
      (PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
        hworking hcomparisons
        (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
          (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
      U.rateConstant (fun L => M.growthTransport L (U.growthBound (M.prepare L)))
      (U.TransportCertificate
        (V' := PacketAvailability.ofPreparedEvaluationMap V P M src src_refines prep_controlsSame src_transitions origins
          hworking hcomparisons
          (fun h => (boundsOfBase Unit h.prep_refines (V.state h.baseHistory).family
            (V.state h.baseHistory).evaluation (V.state h.baseHistory).bounds).some) hMcover)
        OverlayHistory.baseHistory U.rateConstant
        (fun L => M.growthTransport L (U.growthBound (M.prepare L)))) := by
  exact PacketAvailability.ofPreparedEvaluationMap_forwardFamilies_of_transport_of_fittedRooms
    V U regime_Q P M src src_refines prep_controlsSame src_transitions origins hworking hcomparisons boundsOfBase hMcover hprep
    (preparationKeepsFittedRooms_of_split Q (fun R => M.prepare (src R)) hsplit) hsplit.roomOnly hsrc

end Hilbert16.Blueprint
