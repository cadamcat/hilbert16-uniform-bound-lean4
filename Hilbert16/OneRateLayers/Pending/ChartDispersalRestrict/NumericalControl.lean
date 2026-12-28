import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
/-! # Numerical cross control on a restricted chart -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {J : FlagRawJet A word array E}

/- Use the old entering event's K0,H0 and each later K,H at the same epsilon.
Map the new source with ofIndex and ofIndex_joinIndex; keep all readiness
and active-point guards. For scalar control keep the same kappa,c0 before V.
Raw/background jets are copied, background-raw domains project to the old
ones, normalization jets rewrite by castFormulaEvaluation_jet, and the
join clause follows from joinFactors_toNew. -/
/-- Restricting a chart retains numerical entering events and fixed scalar
factor control at the same copied differentiated bounds.
Source: `03-separation.tex:174–204`; `04-calculus.tex:90–158,407–429`. -/
theorem FlagRawJet.ChartShrink.numericalCrossControl_toNew
    (S : J.ChartShrink E') (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (hroom : ∀ i sign j,
      ((T.test i).geometry.room sign j).domain ⊆ chartPreimage (T.test i) E'.domain)
    {B : DifferentiatedPacketBounds T Ev}
    (h : NumericalChartFrameCrossControl T B) :
    NumericalChartFrameCrossControl T (S.toDifferentiatedBounds hm hroom B) := by
  obtain ⟨henter, hscale⟩ := h
  refine ⟨?_, ?_⟩
  · intro epsilon hepsilon
    obtain ⟨K₀, H₀, hallowed, hlater⟩ := henter epsilon hepsilon
    refine ⟨K₀, H₀, hallowed, fun K H hK hH => ?_⟩
    obtain ⟨hK0, hbounds⟩ := hlater K H hK hH
    refine ⟨hK0, fun hbase => ?_⟩
    obtain ⟨hcut, hjoin⟩ := hbounds hbase
    exact ⟨fun s hs z hz hready sign j hbelow hfringe =>
        hcut (S.ofIndex hm hroom s) ((S.ofIndex_joinIndex hm hroom s).symm.trans hs)
          z (S.ofIndex_active hm hroom s hz) hready sign j hbelow hfringe,
      fun s j₀ hs z hz hready sign j hlt hbelow hfringe =>
        hjoin (S.ofIndex hm hroom s) j₀ ((S.ofIndex_joinIndex hm hroom s).symm.trans hs)
          z (S.ofIndex_active hm hroom s hz) hready sign j hlt hbelow hfringe⟩
  · obtain ⟨kappa, c0, hkappa, hc0, hfac, hjoin⟩ := hscale
    refine ⟨kappa, c0, hkappa, hc0,
      fun i sign j z V hz hready hsc he => ?_,
      fun i j₀ z V hready hsc he =>
        S.joinFactors_toNew hm hroom (hjoin i j₀ z V hready hsc he)⟩
    obtain ⟨g1, g2, g3, g4⟩ := hfac i sign j z V hz hready hsc he
    refine ⟨g1, fun sign' j' α l hreq word hw demand hd => g2 sign' j' α l hreq word hw demand hd.1, g3,
      fun r hr hband word hw => ?_⟩
    change logPlusNorm
      ((FlagRawJet.ChartShrink.castFormulaEvaluation _ _).jet word z) ≤ _
    rw [FlagRawJet.ChartShrink.castFormulaEvaluation_jet]
    exact g4 r hr hband word hw

end Hilbert16.OneRateLayers
