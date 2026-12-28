import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Evaluate
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Request-level growth of holomorphic ordinary function leaves -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem background_requested (I : Input n b) {L : PacketRequest m n k b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel L sign j α l) :
    RequestedBackgroundLabel (I.prepare L) sign j α l := by
  obtain ⟨u, hu, hs, hn, hl⟩ := h
  exact ⟨u, List.mem_append_left _ hu, hs, hn, hl⟩

/-- Fixed finite ordinary jets are bounded on the fixed argument room; the
copied background labels keep their original growth. No threshold or growth
constant depends on the controlled family.
Source: 04-calculus.tex:95–127,288–304,623–652. -/
theorem Input.growthOfBase (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparedGrowthTransport I.prepare I.refines (I.evaluateOn P)
      (fun L K => |K| + I.growthConst L) := by
  intro ι R O hPO A_base E_base L K _ hG
  obtain ⟨H_G, hH_G, g⟩ := hG
  set c : ℝ := I.growthConst L
  have hc0 : 0 ≤ c := I.growthConst_nonneg L
  let A := A_base.weaken
    (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) rfl
  let H : RateThreshold m := ⟨H_G.comparisons ++ (displayedGrowthThreshold A).comparisons⟩
  have rG : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → H_G.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ he)
  have rD : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u →
      (displayedGrowthThreshold A).Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ he)
  have hKc : c ≤ |K| + c := le_add_of_nonneg_left (abs_nonneg K)
  have hKc0 : 0 ≤ |K| + c := by linarith [abs_nonneg K, hc0]
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_G e he
    · exact displayedGrowthThreshold_expressions A e he
  · intro i sign band α word _hw z paid
    obtain ⟨⟨hz, _, hr⟩, _⟩ := paid
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hone := (displayedGrowth_point A i hz (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := I.raw_log_le P hPO (E_base i) L sign
      ⟨band.castSucc, α⟩ word _hw sign band z
        ((A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
      _ ≤ (|K| + c) * S + (|K| + c) * (A.test i).path.enteringExceptional band := by
          linarith [mul_nonneg hKc0 hent]
  · intro i sign band α word _hw z paid _
    obtain ⟨hz, _, hr⟩ := paid
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hone := (displayedGrowth_point A i hzb (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := I.raw_log_le P hPO (E_base i) L sign
      ⟨band.castSucc, α⟩ word _hw sign band z
        ((A_base.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
  · intro i sign band α l hreq word hw z hz hr demand
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
    have hS := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hbase := g.background_raw_growth i sign band α l
      (background_requested I hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))).geometry.room sign band).belowSide at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) rfl] at hz; exact hz) ⟨hr.1,rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) _ _ _ hvz⟩
    refine hbase.trans ?_
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    calc K * S + K * (A.test i).path.enteringExceptional band
        ≤ |K| * S + |K| * (A.test i).path.enteringExceptional band := by
          exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self K) hS.le)
            (mul_le_mul_of_nonneg_right (le_abs_self K) hent)
      _ ≤ (|K| + c) * S + (|K| + c) * (A.test i).path.enteringExceptional band := by
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hc0]) hS.le)
            (mul_le_mul_of_nonneg_right (by linarith [hc0]) hent)
  · intro i sign band α l hreq word hw z hz hr demand
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
    have hS := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have hbase := g.background_raw_side i sign band α l
      (background_requested I hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))).geometry.room sign band).fringe at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) rfl] at hz; exact hz) ⟨hr.1,rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) _ _ _ hvz⟩
    refine hbase.trans ?_
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    calc K * S ≤ |K| * S := mul_le_mul_of_nonneg_right (le_abs_self K) hS.le
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right (by linarith [hc0]) hS.le

end Hilbert16.OrdinaryPacketPackages.FunctionSource
