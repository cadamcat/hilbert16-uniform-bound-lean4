import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailEvaluation
/-! # Retaining the original background-tail safe column -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem tailSafeColumn (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i))
    (H : RateThreshold m) (K : ℝ) (i : ι) (u : ℝ)
    (hSafe : SafeColumn (E i) H K u) :
    SafeColumn (I.overlayEvaluation P hPO (E i))
      ⟨H.comparisons ++
        (Hilbert16.ExponentialMonomial.displayedGrowthThreshold A).comparisons⟩
      (max K (I.growthConst (R.overlay O) + 1)) u := by
  let S := R.overlay O
  let hSO : S.Refines O :=
    PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  let E' := I.overlayEvaluation P hPO (E i)
  let c : ℝ := I.growthConst (R.overlay O)
  let C₀ : ℝ := max K (c + 1)
  let Hd := Hilbert16.ExponentialMonomial.displayedGrowthThreshold A
  let H' : RateThreshold m := ⟨H.comparisons ++ Hd.comparisons⟩
  change SafeColumn E' H' C₀ u
  have hKconst : K ≤ C₀ := le_max_left _ _
  have hcconst : c + 1 ≤ C₀ := le_max_right _ _
  have hc_nn : 0 ≤ c := I.growthConst_nonneg _
  have hReadyH {v : ℝ} (hr : H'.Ready (A.test i).path v) : H.Ready (A.test i).path v :=
    fun e he => hr e (List.mem_append_left _ he)
  have hReadyD {v : ℝ} (hr : H'.Ready (A.test i).path v) : Hd.Ready (A.test i).path v :=
    fun e he => hr e (List.mem_append_right _ he)
  have hcScaled (x : ℝ) (hx : 1 ≤ x) : c ≤ C₀ * x := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    calc
      c ≤ c + 1 := by linarith
      _ = (c + 1) * 1 := by ring
      _ ≤ (c + 1) * x := mul_le_mul_of_nonneg_left hx (by linarith [hc_nn])
      _ ≤ C₀ * x := mul_le_mul_of_nonneg_right hcconst hx0
  have hcoordLog (sign : Bool) (α : PacketLabel m)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ S.derivatives)
      (roomSign : Bool) (band : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room roomSign band).domain) :
      logPlusNorm ((E'.raw sign α).jet word z) ≤ c :=
    I.raw_log_le P hPO (E i) S sign α word hw roomSign band z hz
  have hReqBg {sign : Bool} {band : Fin m} {α : Space band.val} {node : Fin m}
      (h : RequestedBackgroundLabel S sign band α node) :
      RequestedBackgroundLabel O sign band α node := RequestedBackgroundLabel.mono hSO h
  have hRaw (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ S.derivatives)
      (roomSign : Bool) (band : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room roomSign band).belowSide)
      (hr : H'.Ready (A.test i).path z.re) :
      logPlusNorm ((E'.raw sign α).jet word z) ≤
        C₀ * (((A.test i).geometry.determination roomSign band).scale band z).re :=
    (hcoordLog sign α word hw roomSign band z hz.1).trans
      (hcScaled _ (Hilbert16.ExponentialMonomial.displayedGrowth_point A i hz (hReadyD hr)).1)
  have rooms := (A.test i).weaken_room_of_backstep hSO rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign band α word hw z hz _ hr _
    rw [rooms] at hz
    exact hRaw sign ⟨band.castSucc, α⟩ word hw sign band z hz hr.2
  · intro sign band hpos α _ word hw z hcollar hzdom hr _ _
    rw [rooms] at hcollar hzdom
    exact hRaw sign ⟨band.castSucc, α⟩ word hw sign band z
      (Hilbert16.ExponentialMonomial.entering_collar_belowSide (A.test i).geometry hpos hcollar hzdom) hr.2
  · intro sign band α node hreq word hw z hz hzu hr demand
    rw [rooms] at hz
    have h := hSafe.background_growth sign band α node (hReqBg hreq) word (hSO.2.2.1 hw) z
      hz hzu ⟨hr.1, hReadyH hr.2⟩
      (RequestBoundsRestriction.backgroundDemandAt_refines hSO ((A.test i).ownerRegion_weaken_subset hSO) demand)
    have hscale := (A.test i).geometry.scale_re_positive le_rfl
      (BandRoom.belowSide_subset_domain _ hz)
    exact h.trans (mul_le_mul_of_nonneg_right hKconst hscale.le)
  · intro sign band hpos α node hreq hEnter word hw z hcollar hzdom hr demand hwindow
    rw [rooms] at hcollar hzdom
    have hbelow := Hilbert16.ExponentialMonomial.entering_collar_belowSide
      (A.test i).geometry hpos hcollar hzdom
    have h := hSafe.background_entering sign band hpos α node (hReqBg hreq) hEnter word
      (hSO.2.2.1 hw) z hcollar hzdom ⟨hr.1, hReadyH hr.2⟩
      (RequestBoundsRestriction.backgroundDemandAt_refines hSO ((A.test i).ownerRegion_weaken_subset hSO) demand) hwindow
    have hscale := (A.test i).geometry.scale_re_positive le_rfl
      (BandRoom.belowSide_subset_domain _ hbelow)
    exact h.trans (mul_le_mul_of_nonneg_right hKconst hscale.le)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
