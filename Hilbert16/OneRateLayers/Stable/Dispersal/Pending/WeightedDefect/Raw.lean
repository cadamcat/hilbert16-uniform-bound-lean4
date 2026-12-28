import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Independent
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Stable raw representatives and their independent defects -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

theorem stableRawFun_prefix_eq (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) (hprefix : stableLabelPrefix X C A word sign j α) :
    stableRawFun X C A word sign ⟨j.castSucc, α⟩ =
      stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α := by
  dsimp [stableRawFun]
  obtain ⟨hj0, habs, hlead⟩ := hprefix
  have h0 : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := by
    intro h
    have : j.castSucc.val = 0 := congrArg Fin.val h
    exact hj0 this
  have hlast : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have : j.castSucc.val = m := congrArg Fin.val h
    have hjlt : j.castSucc.val < m := j.isLt
    omega
  have hle : ¬ j.val ≤ (stableLeadNode A).val := by omega
  rw [if_neg h0, if_neg habs, dif_neg hlast, if_neg hle]

theorem chartReevaluation_raw_liftedDefect
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word' : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z =
      liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' direction z := by
  cases direction with
  | independent l =>
    dsimp [liftedDefect]
    rw [(hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, true) :: word') z hz_dom,
        (hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, false) :: word') z hz_dom]
  | path =>
    dsimp [liftedDefect]
    have hopen := (seed i).domain_open sign ⟨j.castSucc, α⟩
    have heq : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' =ᶠ[nhds z]
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' := by
      filter_upwards [hopen.mem_nhds hz_dom] with w hw
      exact (hE i).raw_jet sign ⟨j.castSucc, α⟩ word' w hw
    rw [heq.fderiv_eq]

theorem liftedDefect_independent_eq
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hprefix : stableLabelPrefix X C A word sign j α)
    (word' : List (ComplexDerivativeSlot (n + k))) (l : Fin (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z =
      inputDefect l (complexIndependentJet word'
        (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)) ((T.test i).input z) := by
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    ((seed i).raw sign ⟨j.castSucc, α⟩).locally_represented z hz_dom
  have hzU : z ∈ W ∩ (seed i).domain sign ⟨j.castSucc, α⟩ := ⟨hzW, hz_dom⟩
  have hjet1 := (hloc z hzU).2 ((l, true) :: word')
  have hjet2 := (hloc z hzU).2 ((l, false) :: word')
  have hval := stableCore_raw_value X C hC A word sign ⟨j.castSucc, α⟩ r
  have hpre := stableRawFun_prefix_eq X C A word sign j α hprefix
  have hval_eq : ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α := by
    ext x
    rw [hval, hpre]
  dsimp [liftedDefect, inputDefect]
  rw [hjet1, hjet2, hval_eq]
  rfl


end Hilbert16.OneRateLayers.StableWeightedDefect
