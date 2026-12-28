import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Transport of displayed losses after retaining a precision fraction -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Restrict each pointwise loss using hactive and the unchanged cost and
mechanism. For join_room, substitute the exact retained precision and cost
lower bound: (reserve/lambda) * ((lambda*p)*c) = reserve*(p*c).
All ten original loss fields and all-source cost largeness use the same extra
cut, including later join losses.
No further precision loss or fixed retained fraction is used.
Source: 03-separation.tex:187–205; 04-calculus.tex:407–452. -/
theorem displayedTermLosses_retained {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (i : ι)
    {sign : Bool} {band : Fin m} {H : RateThreshold m}
    {atom : PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)}
    (s t : PacketSource (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i))
      sign band H)
    {epsilon lossConstant joinWeight reserve : ℝ} {cut : RateThreshold m}
    (L : DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E i atom s
      epsilon lossConstant joinWeight reserve cut)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (hmechanism : t.mechanism = s.mechanism) (hcost : t.cost = s.cost)
    (hlower : t.costLower = s.costLower) (hprecision : t.precision = lambda * s.precision)
    (hactive : ∀ z ∈ ((A.test i).geometry.room sign band).domain,
      H.Ready (A.test i).path z.re → t.value z ≠ 0 → s.value z ≠ 0) :
    DisplayedTermLosses F C gamma scaleCoeff scaleRep h_src A E i atom t
      epsilon lossConstant joinWeight (reserve / lambda) cut := by
  have hWQ := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R Q h_src
  have sub : (((A.test i).weaken hWQ).geometry.room sign band).domain ⊆
      ((A.test i).geometry.room sign band).domain :=
      fun _ hz => (A.test i).weaken_domain_subset hWQ hz
  refine
    { cost_large := fun z hz hcut hv => by
        rw [hcost]
        exact L.cost_large z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv)
      raw_loss := fun hn sign' α' word hw z hz hcut hv demand hzD => by
        rw [hmechanism] at hn
        rw [hcost]
        exact L.raw_loss hn sign' α' word hw z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv) demand hzD
      background_raw_loss := fun hn sign' j' α' l hreq word hw z hz hcut hv demand hzD => by
        rw [hmechanism] at hn
        rw [hcost]
        exact L.background_raw_loss hn sign' j' α' l hreq word hw z hz hcut
          (hactive z (sub hz.1.1.1) hz.1.2.2 hv) demand hzD
      background_loss := fun hn l word hw z hz hcut hv => by
        rw [hmechanism] at hn
        rw [hcost]
        exact L.background_loss hn l word hw z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv)
      rule_loss := fun c r hr' hd hl cos hc hm word hw z hz hcut hv => by
        rw [hmechanism] at hm
        rw [hcost]
        exact L.rule_loss c r hr' hd hl cos hc hm word hw z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv)
      normalization_loss := fun hn r hr' hb word hw z hz hcut hv => by
        rw [hmechanism] at hn
        rw [hcost]
        exact L.normalization_loss hn r hr' hb word hw z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv)
      join_room := fun j' hj => by
        rw [hmechanism] at hj
        rw [hprecision, hlower]
        have hcancel :
            (reserve / lambda) * ((lambda * s.precision) * s.costLower) =
              reserve * (s.precision * s.costLower) := by
          field_simp [hlambda.ne']
        rw [hcancel]
        exact L.join_room j' hj
      join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hc => by
        rw [hmechanism] at hj
        exact L.join_normalization_loss j' hj r hr' hb word hw z hz hcut
          (hactive z (sub hz.1.1.1) hz.1.2.2 hv) hc
      later_join_normalization_loss := fun j' hj r hr' hb word hw z hz hcut hv hd => by
        rw [hmechanism] at hj
        exact L.later_join_normalization_loss j' hj r hr' hb word hw z hz hcut
          (hactive z (sub hz.1.1.1) hz.1.2.2 hv) hd
      scale_loss := fun hn sign' j' l hjl z hz hcut hv hd => by
        rw [hmechanism] at hn
        rw [hcost]
        exact L.scale_loss hn sign' j' l hjl z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv) hd
      join_factor_loss := fun j' hj z hz hcut hv => by
        rw [hmechanism] at hj
        exact L.join_factor_loss j' hj z hz hcut (hactive z (sub hz.1.1.1) hz.1.2.2 hv) }

end Hilbert16.ExponentialMonomial
