import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PreparedTailBandGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WeakenSame
/-! # Prepared word symbols below the side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16
open Blueprint OwningSymbols CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}

/-- The selected word symbol has the tail estimate on its band, at the
original lift and with the entering exceptional term.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:245–313,356–402`. -/
theorem Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_belowSide
    (M : LooseEvaluationMap C Q) {slot : ComplexDerivativeSlot (n + k)} {l : Fin m}
    (s : OwningDerivativeSymbol Q l slot)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (R : PacketRequest m n k b) (tail : TailRequest l R) (guarded : TailUsesGuarded R)
    (backstep : R.backstep = W.backstep) (sideEq : R.minimumSideWeight = W.minimumSideWeight)
    (hW : (M.prepare (s.demand R tail)).Refines W) {K : ℝ}
    (growth : PacketLabelGrowth A E (M.prepare (s.demand R tail)) K)
    (sideWord : M.sideNeed (s.demand R tail) K ≤ W.minimumSideWeight)
    (sideSymbol : s.sideNeed R (M.growthTransport (s.demand R tail) K) ≤ W.minimumSideWeight) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
        ∀ u ∈ R.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).belowSide →
        (A.test i).InWindow H z.re →
        ‖germJet (s.atlas.raw sign ⟨j.castSucc, α⟩) ((E i).lift sign j) ((A.test i).input z) u‖ ≤
          Real.exp (s.growth R (M.growthTransport (s.demand R tail) K) *
            (((A.test i).geometry.determination sign j).scale j z).re +
            s.growth R (M.growthTransport (s.demand R tail) K) * (A.test i).path.enteringExceptional j) := by
  let R' := s.demand R tail
  have prepares : (M.prepare R').Refines W := hW
  have inputGrowth : PacketLabelGrowth A E (M.prepare R') K := growth
  have sideMap : M.sideNeed R' K ≤ R'.minimumSideWeight := by
    rw [(s.demand_loose R tail).minimumSideWeight, sideEq]
    exact sideWord
  let U := R'.overlay W
  let weak := PacketRequest.overlay_refines_right ((M.refines R').trans prepares)
  let A' := A.weaken weak rfl
  let E' : ∀ i, PacketEvaluation Q (A'.test i) :=
    fun i => M.evaluateOverlay prepares (E i)
  have covers : R'.Refines U := PacketRequest.overlay_refines_left R'.refines_refl ((M.refines R').trans prepares)
  obtain ⟨B', _⟩ := M.boundsOfBase ι R' W prepares A E K B inputGrowth sideMap
  have grows := M.growthOfBase ι R' W prepares A E R' K (PacketRequest.GrowthExtension.refl _) inputGrowth
  have sideTail : s.sideNeed R (M.growthTransport R' K) ≤ R.minimumSideWeight := by
    rw [sideEq]
    exact sideSymbol
  have ⟨X⟩ := s.bounds R tail guarded U covers ι A' E' B' (M.growthTransport R' K) grows sideTail
  have tailGrowth := s.growthOfBase R tail U covers ι A' E' R tail (M.growthTransport R' K)
    (PacketRequest.GrowthExtension.refl _) grows
  obtain ⟨H, common, bound⟩ := tail_germJet_bound_belowSide X backstep
    Finset.subset_union_left rates tailGrowth
  refine ⟨H, common, ?_⟩
  intro i sign j α label u word z below target
  have geometry : (A'.test i).geometry = (A.test i).geometry :=
    (A.test i).weaken_geometry_of_backstep weak rfl
  have lifts : (E' i).lift = (E i).lift := M.evaluateOverlay_lift prepares (E i)
  have below' : z ∈ ((A'.test i).geometry.room sign j).belowSide := by rwa [geometry]
  have estimate := bound i sign j α label u word z below' target
  rw [lifts, geometry] at estimate
  exact estimate

#print axioms Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_belowSide

end Hilbert16
