import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.FrameGrowth
/-! # Label growth for covered evaluations with the same lifts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open private jet_eq_at_same_lift from Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.FrameGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- At the joint numerical threshold of two covered evaluations with matching
lifts, both read the same independent jets at each actual label occurrence.
Source: `03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,288–304`. -/
theorem labelGrowth_of_covered_matching_lifts (P : PlannedPacketRequest C Q)
    (A : ControlledPacketTests F b P.working ι)
    (E E' : ∀ i, PacketEvaluation C (A.test i))
    (hlift : ∀ i, (E i).lift = (E' i).lift) (L : PacketRequest m n k b)
    (hL : L.GrowthDemandRefines P.working) {K : ℝ}
    (covered : PacketFamilyCoverage A E)
    (covered' : PacketFamilyCoverage A E')
    (growth : PacketLabelGrowth A E' L K) : PacketLabelGrowth A E L K := by
  obtain ⟨H, hH, G⟩ := growth
  obtain ⟨D, hD, cover⟩ := covered
  obtain ⟨D', hD', cover'⟩ := covered'
  let U : RateThreshold m := ⟨H.comparisons ++ (D.comparisons ++ D'.comparisons)⟩
  have original {i : ι} {u : ℝ} (h : (A.test i).InWindow U u) :
      (A.test i).InWindow H u :=
    ⟨h.1, fun e he => h.2 e (List.mem_append_left _ he)⟩
  have domains (i : ι) (z : ℂ) (h : (A.test i).InWindow U z.re) :
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z ∧
      (A.test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z := by
    refine ⟨cover i z ⟨h.1, ?_⟩, cover' i z ⟨h.1, ?_⟩⟩
    · exact fun e he => h.2 e (List.mem_append_right _ (List.mem_append_left _ he))
    · exact fun e he => h.2 e (List.mem_append_right _ (List.mem_append_right _ he))
  have hraw (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
      (hz : (A.test i).InWindow U z.re)
      (demand : (A.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z) :
      ((E i).raw sign ⟨j.castSucc, α⟩).jet word z =
        ((E' i).raw sign ⟨j.castSucc, α⟩).jet word z := by
    have paid : (A.test i).MainDemandAt P.working sign ⟨j.castSucc, α⟩ z := by
      rcases demand with ⟨l, p, hl, hα, inside⟩ | ⟨v, hv, rest⟩
      · exact Or.inl ⟨l, p, hl, hL.1 hα, inside⟩
      · exact Or.inr ⟨v, hL.2.1 v hv, rest⟩
    obtain ⟨old, new⟩ := domains i z hz
    apply jet_eq_at_same_lift _ _ _ (old.1 _ _ paid) (new.1 _ _ paid) word
    exact ((E i).raw_lift sign j α).trans
      ((congrFun (congrFun (hlift i) sign) j).trans ((E' i).raw_lift sign j α).symm)
  have hbackground (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
      (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
      (hz : (A.test i).InWindow U z.re)
      (demand : (A.test i).BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z) :
      ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
        ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
    obtain ⟨v, hv, side, node, label, own, mem⟩ := demand
    obtain ⟨old, new⟩ := domains i z hz
    have x := old.2 v (hL.2.1 v hv) l node own mem
    have y := new.2 v (hL.2.1 v hv) l node own mem
    rw [side, label] at x y
    apply jet_eq_at_same_lift _ _ _ x y word
    exact ((E i).backgroundRaw_lift l sign j α).trans
      ((congrFun (congrFun (hlift i) sign) j).trans
        ((E' i).backgroundRaw_lift l sign j α).symm)
  refine ⟨U, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH e he
    · exact (List.mem_append.mp he).elim (hD e) (hD' e)
  · intro i sign j α word hw z hz
    rw [hraw i sign j α word z hz.1.2 hz.2]
    exact G.raw_growth i sign j α word hw z ⟨⟨hz.1.1, original hz.1.2⟩, hz.2⟩
  · intro i sign j α word hw z hz paid
    rw [hraw i sign j α word z hz.2 paid]
    exact G.side_growth i sign j α word hw z ⟨hz.1, original hz.2⟩ paid
  · intro i sign j α l hreq word hw z hz hwin paid
    rw [hbackground i sign j α l word z hwin paid]
    exact G.background_raw_growth i sign j α l hreq word hw z hz (original hwin) paid
  · intro i sign j α l hreq word hw z hz hwin paid
    rw [hbackground i sign j α l word z hwin paid]
    exact G.background_raw_side i sign j α l hreq word hw z hz (original hwin) paid

#print axioms labelGrowth_of_covered_matching_lifts

end Hilbert16.InversePackets.DatumEstimates
