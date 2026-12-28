import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolGrowth
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.WordSymbolGrowth
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailSide
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # Bounds for the owning symbols along a derivative word

Compose the evaluation maps of the kept derivatives. A demand of an owning symbol at the end of the word
has both growth and uniform coverage on the resulting evaluation, once the working side weight pays the
maps and the symbol. The side needs read the finite items and orders before the angular ceiling.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:245–313,356–402,513–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)

/-- The composite map from a packet to the packet of a derivative word. -/
def wordEvaluationMap : (w : List (ComplexDerivativeSlot (n + k))) →
    LooseEvaluationMap C (retainedWordPacket hm C D w).1
  | [] => LooseEvaluationMap.identity C
  | slot :: w => (wordEvaluationMap w).comp (wordKept hm C D w slot).evaluationMap
      (retainedKept_readsWords hm _ _ slot)

theorem wordEvaluationMap_prepare (w : List (ComplexDerivativeSlot (n + k))) (R : PacketRequest m n k b) :
    (wordEvaluationMap hm C D w).prepare R = wordPrepared hm C D w R := by
  induction w generalizing R with
  | nil => rfl
  | cons slot w ih =>
    exact ih ((wordKept hm C D w slot).evaluationMap.prepare R)

theorem wordEvaluationMap_growth (w : List (ComplexDerivativeSlot (n + k))) (R : PacketRequest m n k b) (K : ℝ) :
    (wordEvaluationMap hm C D w).growthTransport R K = wordGrowth hm C D w R K := by
  induction w generalizing R with
  | nil => rfl
  | cons slot w ih =>
    exact congrArg ((wordKept hm C D w slot).evaluationMap.growthTransport R)
      (ih ((wordKept hm C D w slot).evaluationMap.prepare R))

/-- The fringe enrichment adds only labels and uses read from the transitions. -/
private theorem fringeTailSourceRequest_beforeCeiling (V : PacketAtlas Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') :
    (fringeTailSourceRequest V R).SameBeforeCeiling (fringeTailSourceRequest V R') :=
  ⟨congrArg₂ (fun (L : Finset (Bool × PacketLabel m)) (t : List (TransitionRequest m)) =>
      L ∪ (t.flatMap (transitionLabels V)).toFinset) h.labels h.transitions, h.retainedJoins,
    congrArg₂ (fun (U : List (PacketDomainUse m)) (t : List (TransitionRequest m)) =>
      U ++ t.flatMap (transitionChildUses V)) h.domainUses h.transitions, h.derivatives,
    h.transitions, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩

/-- The retained derivative's side need reads only the request before the ceiling. -/
theorem retainedKept_sideBeforeCeiling (slot : ComplexDerivativeSlot (n + k)) :
    NeedBeforeCeiling (retainedKept hm C D slot).evaluationMap.sideNeed := by
  intro R R' same K
  let S := retainedSymbols C D
  let src := retainedSymbolSources C D slot
  have side : (derivativeTail C D hm S slot src).SideBeforeCeiling :=
    derivativeTailCoreOf_sideBeforeCeiling _ _ _ _ _ (fun _ _ _ _ => rfl)
      (fun q _ => retainedSymbols_sideBeforeCeiling C D q slot)
  exact side _ _
    (fringeTailSourceRequest_beforeCeiling _ (guardedPart_sameBeforeCeiling same)) K

/-- The side needs used to transport bounds along the word read only the request before the ceiling. -/
theorem wordEvaluationMap_sideBeforeCeiling (w : List (ComplexDerivativeSlot (n + k))) :
    NeedBeforeCeiling (wordEvaluationMap hm C D w).sideNeed := by
  induction w with
  | nil =>
    intro R R' same K
    rfl
  | cons slot w ih =>
    intro R R' same K
    let M := wordEvaluationMap hm C D w
    let N := (wordKept hm C D w slot).evaluationMap
    have prepar : (N.prepare R).SameBeforeCeiling (N.prepare R') := (exists_derivativeConstruction_items (retainedWordPacket hm C D w).1
      (retainedWordPacket hm C D w).2 hm (retainedSymbols (retainedWordPacket hm C D w).1
      (retainedWordPacket hm C D w).2) slot
      (retainedSymbolSources (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot)
      (IndependentDerivatives.retainedSymbols_derivativeTailHeld (retainedWordPacket hm C D w).1
        (retainedWordPacket hm C D w).2 slot)
      (fun q => retainedSymbols_itemsRead _ _ q slot) (fun q => retainedSymbols_ceilingRead _ _ q slot)).2 R R' same
    have growth : M.growthTransport (N.prepare R) K = M.growthTransport (N.prepare R') K :=
      (M.growthControlInvariant _ _ prepar.sameGrowthShape).1 K
    have sideM : M.sideNeed (N.prepare R) K = M.sideNeed (N.prepare R') K := ih _ _ prepar K
    have sideN : N.sideNeed R (M.growthTransport (N.prepare R') K) =
        N.sideNeed R' (M.growthTransport (N.prepare R') K) :=
      retainedKept_sideBeforeCeiling hm (retainedWordPacket hm C D w).1
        (retainedWordPacket hm C D w).2 slot R R' same _
    change max (M.sideNeed (N.prepare R) K) (N.sideNeed R (M.growthTransport (N.prepare R) K)) =
      max (M.sideNeed (N.prepare R') K) (N.sideNeed R' (M.growthTransport (N.prepare R') K))
    rw [sideM, growth, sideN]

section Symbol

/-- Transport the bounds and label growth along the same word evaluation. The owning symbol's uniform
coverage then identifies its evaluated jet with the germ at the original lift. -/
theorem wordSymbol_germ_bound_on_preceding_fringe_at_rate
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (R : PacketRequest m n k b) (tail : TailRequest l R) (guarded : TailUsesGuarded R)
    (backstep : R.backstep = W.backstep) (sideEq : R.minimumSideWeight = W.minimumSideWeight)
    (hW : (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R tail)).Refines W)
    {K : ℝ} (growth : PacketLabelGrowth A E (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R tail)) K)
    (sideWord : (wordEvaluationMap hm C D w).sideNeed ((wordSymbol hm C D w slot l).demand R tail) K ≤
      W.minimumSideWeight)
    (sideSymbol : (wordSymbol hm C D w slot l).sideNeed R
      (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand R tail) K) ≤ W.minimumSideWeight)
    {η : ℝ} (hη : 0 < η)
    (sideFringe : 2 * ((wordSymbol hm C D w slot l).growth R
      (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand R tail) K) + 1) / η ≤ W.minimumSideWeight) :
    ∃ (H : RateThreshold m) (M : ℝ), 0 ≤ M ∧ CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
        ∀ u ∈ R.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet ((wordSymbol hm C D w slot l).atlas.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) u‖ ≤
          M * Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re) := by
  let s := wordSymbol hm C D w slot l
  let R' := s.demand R tail
  let M := wordEvaluationMap hm C D w
  have hPrep : M.prepare R' = wordPrepared hm C D w R' := wordEvaluationMap_prepare hm C D w R'
  have prepares : (M.prepare R').Refines W := hPrep.symm ▸ hW
  have inputGrowth : PacketLabelGrowth A E (M.prepare R') K := hPrep.symm ▸ growth
  have sideMap : M.sideNeed R' K ≤ R'.minimumSideWeight := by
    rw [(s.demand_loose R tail).minimumSideWeight, sideEq]
    exact sideWord
  let U := R'.overlay W
  let weak := PacketRequest.overlay_refines_right ((M.refines R').trans prepares)
  let A' := A.weaken weak rfl
  let E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 (A'.test i) :=
    fun i => M.evaluateOverlay prepares (E i)
  have covers : R'.Refines U := PacketRequest.overlay_refines_left R'.refines_refl ((M.refines R').trans prepares)
  obtain ⟨B', _⟩ := M.boundsOfBase ι R' W prepares A E K B inputGrowth sideMap
  have grows := M.growthOfBase ι R' W prepares A E R' K (PacketRequest.GrowthExtension.refl _) inputGrowth
  have hK : M.growthTransport R' K = wordGrowth hm C D w R' K := wordEvaluationMap_growth hm C D w R' K
  have sideTail : s.sideNeed R (M.growthTransport R' K) ≤ R.minimumSideWeight := by
    rw [hK, sideEq]
    exact sideSymbol
  have ⟨X⟩ := s.bounds R tail guarded U covers ι A' E' B' (M.growthTransport R' K) grows sideTail
  have tailGrowth := s.growthOfBase R tail U covers ι A' E' R tail (M.growthTransport R' K)
    (PacketRequest.GrowthExtension.refl _) grows
  have hside : 2 * (s.growth R (M.growthTransport R' K) + 1) / η ≤ U.minimumSideWeight := by
    rw [hK]
    exact sideFringe
  obtain ⟨H, common, bound⟩ := tail_germJet_bound_on_preceding_fringe_at_rate X backstep
    (by exact Finset.subset_union_left) rates tailGrowth hη hside
  refine ⟨H, Real.exp (max (s.growth R (M.growthTransport R' K)) 0), (Real.exp_pos _).le, common, ?_⟩
  intro i sign j hj α label u word z fringe target
  have geometry : (A'.test i).geometry = (A.test i).geometry :=
    (A.test i).weaken_geometry_of_backstep weak rfl
  have lifts : (E' i).lift = (E i).lift := M.evaluateOverlay_lift prepares (E i)
  have fringe' : z ∈ ((A'.test i).geometry.room sign j).fringe := by rwa [geometry]
  have estimate := bound i sign j hj α label u word z fringe' target
  rw [lifts, geometry] at estimate
  exact estimate

/-- The unit exponent specializes the same owning-symbol read. -/
theorem wordSymbol_germ_bound_on_preceding_fringe
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (R : PacketRequest m n k b) (tail : TailRequest l R) (guarded : TailUsesGuarded R)
    (backstep : R.backstep = W.backstep) (sideEq : R.minimumSideWeight = W.minimumSideWeight)
    (hW : (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R tail)).Refines W)
    {K : ℝ} (growth : PacketLabelGrowth A E (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R tail)) K)
    (sideWord : (wordEvaluationMap hm C D w).sideNeed ((wordSymbol hm C D w slot l).demand R tail) K ≤
      W.minimumSideWeight)
    (sideSymbol : (wordSymbol hm C D w slot l).sideNeed R
      (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand R tail) K) ≤ W.minimumSideWeight)
    (sideFringe : 2 * ((wordSymbol hm C D w slot l).growth R
      (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand R tail) K) + 1) ≤ W.minimumSideWeight) :
    ∃ (H : RateThreshold m) (M : ℝ), 0 ≤ M ∧ CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
        ∀ u ∈ R.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet ((wordSymbol hm C D w slot l).atlas.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) u‖ ≤
          M * Real.exp ((((A.test i).geometry.determination sign j).scale j z).re) := by
  simpa only [one_mul] using
    wordSymbol_germ_bound_on_preceding_fringe_at_rate hm C D w slot l A E B rates R tail guarded backstep sideEq
      hW growth sideWord sideSymbol one_pos (by simpa only [div_one] using sideFringe)

end Symbol

#print axioms wordEvaluationMap_prepare
#print axioms wordEvaluationMap_growth
#print axioms retainedKept_sideBeforeCeiling
#print axioms wordEvaluationMap_sideBeforeCeiling
#print axioms wordSymbol_germ_bound_on_preceding_fringe_at_rate
#print axioms wordSymbol_germ_bound_on_preceding_fringe

end Hilbert16.CleanRoom.JointGrowth
