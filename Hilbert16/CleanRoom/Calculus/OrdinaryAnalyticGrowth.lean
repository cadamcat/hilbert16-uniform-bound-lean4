import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticJets
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
/-! # Request-level growth of an analytic function of the ordinary coordinates

The raw jets of the words of a finite set of words are bounded by the bound of the derivatives up to the longest
word, so they grow at the logarithm of that bound (`OrdinaryAnalytic.Datum.growthConst`). The requested background
raws are those of the frame. So on a family of the frame whose prepared labels grow at `K`, the function grows at
`|K|` plus that constant of the words of the request (`OrdinaryAnalytic.Datum.growthOfBase`).
Source: `03-separation.tex:93–103`; `04-calculus.tex:210–285,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Datum

variable (L : Datum n b)

/-- The growth constant of a finite set of words: the logarithm of the bound of the derivatives up to the longest
word, plus three. -/
def growthConst (D : Finset (List (ComplexDerivativeSlot (n + k)))) : ℝ :=
  Real.log (L.jetBound (D.sup List.length) + 3)

theorem growthConst_nonneg (D : Finset (List (ComplexDerivativeSlot (n + k)))) : 0 ≤ L.growthConst D :=
  Real.log_nonneg (by linarith [L.jetBound_nonneg (D.sup List.length)])

variable (K : PacketCore Tag F n b) (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- Every jet of a word of a set of words of a raw of the function, at a room point of a test of a request refined
by a prepared request, has logarithmic size at most the growth constant of the set. -/
theorem raw_logPlusNorm_le {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O) {T : PacketTest F n b O}
    (E : PacketEvaluation K T) (sign : Bool) (α : PacketLabel m) {D : Finset (List (ComplexDerivativeSlot (n + k)))}
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ D) {sign' : Bool} {i : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign' i).domain) :
    logPlusNorm (((L.overlayEvaluate K inside R O hPO T E).raw sign α).jet word z) ≤ L.growthConst D := by
  have hnorm := (L.evaluation_raw_jet_le K inside
    (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) (L.prepare_larger_of_refines hPO)
    (L.prepare_larger_ball hPO) E sign α word hz).trans (L.derivBound_le_jetBound (Finset.le_sup (f := List.length) hw))
  unfold logPlusNorm growthConst
  refine Real.log_le_log (lt_max_of_lt_left one_pos) ?_
  exact max_le (by linarith [L.jetBound_nonneg (D.sup List.length)]) (hnorm.trans (by linarith))

end Datum

/-- A requested background label of a request is requested by its preparation, which only appends uses. -/
theorem background_requested_prepare (L : Datum n b) {Q : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {l : Fin m} (h : RequestedBackgroundLabel Q sign j α l) :
    RequestedBackgroundLabel (L.prepare Q) sign j α l := by
  rcases h with ⟨u, hu, hs, hn, hl⟩
  exact ⟨u, List.mem_append_left _ hu, hs, hn, hl⟩

namespace Datum

variable (L : Datum n b) (Y : PacketCore Tag F n b)
  (inside : ∀ x ∈ Y.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- Growth transport: on a family of the frame whose prepared labels grow at `K`, the raws of the function grow at the
growth constant of the words of the request and the requested background raws at `K`, so all grow at `|K|` plus that
constant. Source: `03-separation.tex:93–103`; `04-calculus.tex:210–285,288–304`. -/
theorem growthOfBase :
    PreparedGrowthTransport L.prepare L.prepare_refines (L.overlayEvaluate Y inside)
      (fun Q K => |K| + L.growthConst Q.derivatives) := by
  intro ι R O hPO A_base E_base Q K _ hG
  obtain ⟨H_G, hH_G, g⟩ := hG
  set c : ℝ := L.growthConst Q.derivatives
  have hc0 : 0 ≤ c := L.growthConst_nonneg _
  let A := A_base.weaken (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) rfl
  let H : RateThreshold m := ⟨H_G.comparisons ++ (displayedGrowthThreshold A).comparisons⟩
  have rG : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → H_G.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ he)
  have rD : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → (displayedGrowthThreshold A).Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ he)
  have hKc : c ≤ |K| + c := le_add_of_nonneg_left (abs_nonneg K)
  have hKc0 : 0 ≤ |K| + c := by linarith [abs_nonneg K, hc0]
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_G e he
    · exact displayedGrowthThreshold_expressions A e he
  · intro i sign band α word hw z paid
    obtain ⟨⟨hz, _, hr⟩, _⟩ := paid
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hone := (displayedGrowth_point A i hz (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := L.raw_logPlusNorm_le Y inside hPO (E_base i) sign ⟨band.castSucc, α⟩ hw
      ((A_base.test i).weaken_domain_subset
        (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
      _ ≤ (|K| + c) * S + (|K| + c) * (A.test i).path.enteringExceptional band := by
          linarith [mul_nonneg hKc0 hent]
  · intro i sign band α word hw z paid _
    obtain ⟨hz, _, hr⟩ := paid
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hone := (displayedGrowth_point A i hzb (rD hr)).1
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    have hlog := L.raw_logPlusNorm_le Y inside hPO (E_base i) sign ⟨band.castSucc, α⟩ hw
      ((A_base.test i).weaken_domain_subset
        (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) hz.1)
    refine hlog.trans ?_
    calc c
        ≤ c * S := by nlinarith [hone, hc0]
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right hKc (by linarith)
  · intro i sign band α l hreq word hw z hz hr demand
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ := demand
    have hS := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A.test i).path.enteringExceptional_nonnegative band
    have hbase := g.background_raw_growth i sign band α l
      (background_requested_prepare L hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right
              ((L.prepare_refines R).trans hPO))).geometry.room sign band).belowSide at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right
            ((L.prepare_refines R).trans hPO)) rfl] at hz
          exact hz) ⟨hr.1, rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) _ _ _ hvz⟩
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
      (background_requested_prepare L hreq) word hw z
      (by change z ∈ (((A_base.test i).weaken (PacketRequest.overlay_refines_right
              ((L.prepare_refines R).trans hPO))).geometry.room sign band).fringe at hz
          rw [(A_base.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right
            ((L.prepare_refines R).trans hPO)) rfl] at hz
          exact hz) ⟨hr.1, rG hr.2⟩
      ⟨v, List.mem_append_left _ hv, hs, hb, he, ho,
        (A_base.test i).ownerRegion_weaken_subset
          (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO)) _ _ _ hvz⟩
    refine hbase.trans ?_
    set S := (((A.test i).geometry.determination sign band).scale band z).re
    calc K * S ≤ |K| * S := mul_le_mul_of_nonneg_right (le_abs_self K) hS.le
      _ ≤ (|K| + c) * S := mul_le_mul_of_nonneg_right (by linarith [hc0]) hS.le

end Datum

#print axioms Datum.raw_logPlusNorm_le
#print axioms Datum.growthOfBase

end Hilbert16.CleanRoom.OrdinaryAnalytic
