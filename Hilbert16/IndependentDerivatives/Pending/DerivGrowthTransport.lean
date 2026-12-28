import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWindow
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-!
# Growth transport of the derivative core

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The overlaid output background raw jet is the base evaluation's background raw jet at every point. -/
private theorem derivOverlayBackgroundRaw_jet_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (rootPrepare hm T' R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (i : ι) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T') ev hPO
        (E_base i)).backgroundRaw l sign α).jet w z =
      ((E_base i).backgroundRaw l sign α).jet w z :=
  (hspec.2.2.1 R O hPO (A_base.test i) (E_base i) l sign α).2 w z

/-- Growth of the derivative core's labels from the derivative tail's request-level growth and
the packet's growth. Both the smaller finite demand and its preparation
are evaluated on the interval of the original family. Outside the open
domain the zero extension can only decrease the logarithmic size.
Source: 03-separation.tex:93–103,1380–1392 and 04-calculus.tex:46–77,245–313,356–402. -/
theorem derivGrowthTransport {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (hspec : DerivEvaluateSpec hm T' core hcut ev)
    (hdom : DerivEvaluateDomains hm T' core ev)
    (hzero : ∀ R O h T E sign α word z, z ∉ (ev R O h T E).domain sign α →
      ((ev R O h T E).raw sign α).jet word z = 0)
    (stable : TailBackstepStable T') :
    PreparedGrowthTransport (rootPrepare hm T') (rootPrepare_refines hm T') ev
      (derivGrowthConst hm T') := by
  intro ι R O hPO A_base E_base L K hLR hgrowth
  have href := PacketRequest.overlay_refines_right ((rootPrepare_refines hm T' R).trans hPO)
  have orig (i : ι) := (A_base.test i).ownerRegion_weaken_subset href
  have hgrowth_L := PacketLabelGrowth.of_refines (rootPrepare_refines hm T' L) hgrowth
  have hgrowth_demand := PacketLabelGrowth.of_refines (rootPrepare_demand hm T' L) hgrowth
  have shape : (derivativeWindow L O).SameGrowthShape (guardedPart L) := ⟨rfl, rfl, rfl, rfl⟩
  have hdemand := T'.demand_sameShape _ _ (rootTailRequest hm _) (rootTailRequest hm _) shape
  have htail := T'.growthOfBase (derivativeWindow R O) (rootTailRequest hm _) O
    (derivativeWindow_demand hm T' stable hPO) ι A_base E_base (derivativeWindow L O)
    (rootTailRequest hm _) K (derivativeWindow_growth O hLR)
    (PacketLabelGrowth.of_sameShape hdemand hgrowth_demand)
  have size (i : ι) (sign : Bool) (α : PacketLabel m)
      (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
      logPlusNorm (((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
        ev hPO (E_base i)).raw sign α).jet w z) ≤
      logPlusNorm (((T'.evaluate (derivativeWindow R O) (rootTailRequest hm _) O
        (derivativeWindow_demand hm T' stable hPO) (A_base.test i) (E_base i)).raw sign α).jet w z) := by
    by_cases hz : z ∈ (preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
        ev hPO (E_base i)).domain sign α
    · exact le_of_eq (congrArg logPlusNorm (derivOutputRaw_jet_label hm T' core hcut ev hspec hdom
        stable hPO A_base E_base i sign α w z hz))
    · have h0 : ((preparedOverlayEvaluation (rootPrepare hm T') (rootPrepare_refines hm T')
          ev hPO (E_base i)).raw sign α).jet w z = 0 :=
        hzero R O hPO (A_base.test i) (E_base i) sign α w z hz
      rw [h0, show logPlusNorm (0 : ℂ) = 0 by simp [logPlusNorm]]
      exact Real.log_nonneg (le_max_left _ _)
  obtain ⟨H_b, hH_b, gb⟩ := hgrowth_L
  obtain ⟨H_t, hH_t, gt_below, gt_side⟩ := htail
  let H : RateThreshold m := ⟨H_t.comparisons ++ H_b.comparisons⟩
  have r_t : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → H_t.Ready Pth u :=
    fun h e he => h e (List.mem_append_left _ he)
  have r_b : ∀ {Pth : FreePath F} {u : ℝ}, H.Ready Pth u → H_b.Ready Pth u :=
    fun h e he => h e (List.mem_append_right _ he)
  have hK_le : K ≤ derivGrowthConst hm T' L K := le_max_left _ _
  have hG_le : T'.growth (derivativeWindow L O) K ≤ derivGrowthConst hm T' L K :=
    (T'.growth_sameShape _ _ shape K).le.trans (le_max_right _ _)
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_t e he
    · exact hH_b e he
  · intro i sign j α w hw z hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    have hd := hz.2
    have hgrow := gt_below i sign j α w hw z
      ⟨⟨hz.1.1, hz.1.2.1, r_t hz.1.2.2⟩, derivativeWindow_used O hd⟩
    exact (size i sign ⟨j.castSucc, α⟩ w z).trans (hgrow.trans (add_le_add
      (mul_le_mul_of_nonneg_right hG_le hS.le) (mul_le_mul_of_nonneg_right hG_le hent)))
  · intro i sign j α w hw z hz hd
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl (orig i sign j .fringe hz.1).1
    have used : (A_base.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z :=
      PacketTest.mainDemandAt_mono (orig i) hd
    have hgrow := gt_side i sign j α w hw z ⟨hz.1, hz.2.1, r_t hz.2.2⟩
      (derivativeWindow_used O used)
    exact (size i sign ⟨j.castSucc, α⟩ w z).trans
      (hgrow.trans (mul_le_mul_of_nonneg_right hG_le hS.le))
  · intro i sign j α l hα w hw z hz hr used
    have hz := orig i sign j .band hz
    have used := PacketTest.backgroundDemandAt_mono (orig i) used
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    rw [derivOverlayBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
      ⟨j.castSucc, α⟩ w z]
    have hgrow := gb.background_raw_growth i sign j α l hα w hw z hz ⟨hr.1, r_b hr.2⟩ used
    refine hgrow.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hK_le hS.le
    · exact mul_le_mul_of_nonneg_right hK_le hent
  · intro i sign j α l hα w hw z hz hr used
    have hz := orig i sign j .fringe hz
    have used := PacketTest.backgroundDemandAt_mono (orig i) used
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    rw [derivOverlayBackgroundRaw_jet_eq hm T' core hcut ev hspec hPO A_base E_base i l sign
      ⟨j.castSucc, α⟩ w z]
    have hgrow := gb.background_raw_side i sign j α l hα w hw z hz ⟨hr.1, r_b hr.2⟩ used
    exact hgrow.trans (mul_le_mul_of_nonneg_right hK_le hS.le)

end Hilbert16.IndependentDerivatives
