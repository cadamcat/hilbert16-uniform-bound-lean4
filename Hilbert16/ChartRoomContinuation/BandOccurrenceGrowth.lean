import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.BandOccurrenceResponse
/-! # Exact growth at covered band occurrences -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

private theorem jet_eq_at_matching_input_and_lift {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {S S' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g S input) (E' : LiftedEvaluation g S' input') {z : ℂ}
    (hz : z ∈ S) (hz' : z ∈ S') (same : input z = input' z) (lift : E.lift = E'.lift)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = E'.jet word z := by
  obtain ⟨r, hr⟩ := E.sample_representative hz
  obtain ⟨s, hs⟩ := E'.sample_representative hz'
  let s' : RepresentativeAt g E.lift (input z) :=
    ⟨s.representative, same.symm ▸ s.contains, s.same_lift.trans lift.symm⟩
  have localEq := complexIndependentJet_eventuallyEq (RepresentativeAt.same_germ_SourceTuples r s') word
  calc
    E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := hr word
    _ = complexIndependentJet word (g.value s.representative) (input z) := localEq.eq_of_nhds
    _ = complexIndependentJet word (g.value s.representative) (input' z) :=
      congrArg (complexIndependentJet word (g.value s.representative)) same
    _ = E'.jet word z := (hs word).symm

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R R' L : PacketRequest m n k b}
  {t : PacketTest F n b R} {E : PacketEvaluation C t}
  {ι : Type} {A : ControlledPacketTests F b R' ι}
  {Ev : ∀ i, PacketEvaluation C (A.test i)} {i : ι} {H : RateThreshold m} {K : ℝ}

/-- The growth and side bounds pass between matching evaluations at an
actual occurrence. Each evaluation needs coverage for the occurrence in its
own request and region. The scale and entering exceptional term are
evaluated at the same point. Source: `03-separation.tex:91–172` and
`04-calculus.tex:95–109,141–158,223–241,288–304`. -/
theorem BandOccurrencesAt.transfer_growth (growth : PacketLabelGrowthAt A Ev L H K)
    {sign : Bool} {j : Fin m} {z : ℂ} (occurrence : BandOccurrencesAt t (A.test i) sign j z)
    (oldDemands : L.GrowthDemandRefines R) (newDemands : L.GrowthDemandRefines R')
    (oldCovered : t.CoverAt E.domain E.backgroundRawDomain z)
    (newCovered : (A.test i).CoverAt (Ev i).domain (Ev i).backgroundRawDomain z)
    (input : t.input z = (A.test i).input z) (lift : E.lift sign j = (Ev i).lift sign j)
    (scale : (((A.test i).geometry.determination sign j).scale j z).re =
      ((t.geometry.determination sign j).scale j z).re)
    (exceptional : (A.test i).path.enteringExceptional j = t.path.enteringExceptional j)
    (window : (A.test i).InWindow H z.re)
    (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives) :
    let label : PacketLabel m := ⟨j.castSucc, α⟩
    let x := ((t.geometry.determination sign j).scale j z).re
    let bounds (value : ℂ) :=
      logPlusNorm value ≤ K * x + K * t.path.enteringExceptional j ∧
        (z ∈ t.ownerRegion sign j .fringe → logPlusNorm value ≤ K * x)
    (t.MainDemandAt L sign label z → bounds ((E.raw sign label).jet word z)) ∧
      ∀ l, RequestedBackgroundLabel L sign j α l → t.BackgroundDemandAt L l sign label z →
        bounds ((E.backgroundRaw l sign label).jet word z) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have band := occurrence.band
  dsimp only
  constructor
  · intro demand
    have widen {S S' : PacketRequest m n k b} {u : PacketTest F n b S}
        (refines : L.GrowthDemandRefines S') (h : u.MainDemandAt L sign label z) :
        u.MainDemandAt S' sign label z := by
      rcases h with ⟨j, p, hl, requested, inside⟩ | ⟨v, hv, rest⟩
      · exact Or.inl ⟨j, p, hl, refines.1 requested, inside⟩
      · exact Or.inr ⟨v, refines.2.1 v hv, rest⟩
    have next := occurrence.main demand
    have oldDomain := oldCovered.1 sign label (widen oldDemands demand)
    have newDomain := newCovered.1 sign label (widen newDemands next)
    have sameLift := (E.raw_lift sign j α).trans (lift.trans ((Ev i).raw_lift sign j α).symm)
    rw [jet_eq_at_matching_input_and_lift _ _ oldDomain newDomain input sameLift word]
    refine ⟨?_, ?_⟩
    · simpa only [scale, exceptional] using
        growth.raw_growth i sign j α word hw z ⟨⟨band, window⟩, next⟩
    · intro fringe
      simpa only [scale] using
        growth.side_growth i sign j α word hw z ⟨occurrence.own .fringe fringe, window⟩ next
  · intro l requested demand
    have next := occurrence.background demand
    have domain {S : PacketRequest m n k b} {u : PacketTest F n b S}
        {e : PacketEvaluation C u} (refines : L.GrowthDemandRefines S)
        (covered : u.CoverAt e.domain e.backgroundRawDomain z)
        (h : u.BackgroundDemandAt L l sign label z) : z ∈ e.backgroundRawDomain l sign label := by
      obtain ⟨v, hv, hs, bg, hl, own, mem⟩ := h
      have inside := covered.2 v (refines.2.1 v hv) l bg own mem
      simpa only [hs, hl] using inside
    have oldDomain := domain oldDemands oldCovered demand
    have newDomain := domain newDemands newCovered next
    have sameLift := (E.backgroundRaw_lift l sign j α).trans
      (lift.trans ((Ev i).backgroundRaw_lift l sign j α).symm)
    rw [jet_eq_at_matching_input_and_lift _ _ oldDomain newDomain input sameLift word]
    refine ⟨?_, ?_⟩
    · simpa only [scale, exceptional] using
        growth.background_raw_growth i sign j α l requested word hw z band window next
    · intro fringe
      simpa only [scale] using growth.background_raw_side i sign j α l requested word hw z
        (occurrence.own .fringe fringe) window next

#print axioms BandOccurrencesAt.transfer_growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
