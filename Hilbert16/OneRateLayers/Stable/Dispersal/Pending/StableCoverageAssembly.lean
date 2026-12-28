import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerCoverageAssembly
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Coverage of the stable raw jet from its three room conditions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Given `R M p ε`, take `Hs, Hp` from `hsector R M p ε`, `hpres R M p ε` and
`H := ⟨Hs.comparisons ++ Hp.comparisons⟩` (comparisons: `List.mem_append`; `H.Ready` gives both
readinesses). Note `complexOrdinaryPart (T.input z) = T.ordinary.value z` (`PacketTest.input`,
`Fin.append_left`). Labels `⟨j.castSucc, α⟩`: unfold `stableRawJet`, `stableRaw`. If `j.castSucc = 0`
(so `j = 0 ≤ stableLeadNode A`) or the prefix label is not absent and `j.val ≤ (stableLeadNode A).val`
(`stablePrefixRaw`, first branch): the raw function is `stableCentral` (`holomorphicLiftedFunction`:
`Representative = FlagLift F`, `tag = id`, constant domain `stableCentralDomain Φ Y`); take
`r := flagBandLift T.path j`; membership: ordinary part in `Y.ordinaryDomain` and the bounded point in
the box (from `hord`, `stableBoxRoom`; the library box lies in the doubled box), clock in the sector from
`hsector` (`StableChartData.point` is the pair of `flagComplexClock` and `stableBoundedPointAt`). Absent
labels: `zeroLifted`, domain `univ`, tag `id`. `j.castSucc ≠ Fin.last m`. Otherwise (`(stableLeadNode A).val <
j.val`): the second branch of `stablePrefixRaw` (tag `id`, domain `stablePrefixDomain`): `hpres` and the box
from `hord`. Domain uses with last labels: `Fin.last m ≠ 0` (`m > 0`); absent ⇒ `univ`; otherwise
`ordinaryCoefficientLift`, whose domain is the ordinary preimage of the coefficient domain, which is one
of the sets whose components are intersected in the domain-use factor of `leafComponentRoom` (`.1`, `Set.mem_iInter₂`, `dif_pos`,
`connectedComponentIn_subset`, `Set.inter_subset_left`), given by `hord`. -/
/-- The stable raw jet covers the far rooms of every chart-room test of a plan whose rooms lie
in the stable box room and the terminal coefficient domains, once the clock is in the passage
sector on the bands up to the leading node and the presentation point is in the presentation
room on the later bands. -/
theorem stableRawJet_coverage (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y)
    (plan : ∀ R' : PacketRequest m n k b,
      PlannedPacketRequest ((stableRawJet X C hC A word E Y hsm).toCore (stableMap_nodes_pos A)) R')
    (hord : ∀ (R' : PacketRequest m n k b) (T : PacketTest F n b (plan R').working) sign
      (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ stableBoxRoom B Y ∩
          leafComponentRoom (stableRawJet X C hC A word E Y hsm).toPacketAtlas (plan R').working
            (stableBoxRoom B Y))
    (hsector : ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan R').working, ChartTestRooms E T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign (j : Fin m) z, j.val ≤ (stableLeadNode A).val →
            z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) ∈
              clockSector Φ.sectorThreshold Φ.sectorSlope)
    (hpres : ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan R').working, ChartTestRooms E T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign (j : Fin m) z, (stableLeadNode A).val < j.val →
            z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            T.input z ∈ (stablePresentation X C word Y 0 0).extractDomain j.val) :
    ChartCoverage (stableRawJet X C hC A word E Y hsm) (stableMap_nodes_pos A) plan := by
  intro R' M p ε
  obtain ⟨Hs, hHsC, hHs⟩ := hsector R' M p ε
  obtain ⟨Hp, hHpC, hHp⟩ := hpres R' M p ε
  let H : RateThreshold m := ⟨Hs.comparisons ++ Hp.comparisons⟩
  have hHC : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    change e ∈ Hs.comparisons ++ Hp.comparisons at he
    rcases List.mem_append.mp he with he | he
    · exact hHsC e he
    · exact hHpC e he
  refine ⟨H, hHC, ?_⟩
  intro T hrooms hM hbuf hpoly herr
  apply ChartCovered.of_requests
  · intro sign j α z _ hz hwin _
    have hready := hwin.2
    have hroom := (hord R' T sign j z hz)
    have hinputOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hboxSmall : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S (B.inputRadius - stableBoxMargin B A)
          (B.parameterRadius - stableBoxMargin B A) := hroom.1.2
    have hmarg : 0 ≤ stableBoxMargin B A := le_max_left _ _
    have hbox : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S B.inputRadius B.parameterRadius := by
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ <
          B.inputRadius - stableBoxMargin B A ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius - stableBoxMargin B A at hboxSmall
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius
      exact ⟨by linarith, by linarith⟩
    have hboxWide : stableBoundedPointAt Y (T.ordinary.value z) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          B.parameterRadius at hbox
      change ‖(stableBoundedPointAt Y (T.ordinary.value z)).1‖ < 3 / 2 * B.inputRadius ∧
        ‖(stableBoundedPointAt Y (T.ordinary.value z)).2 - complexify S.parameterCenter‖ <
          3 / 2 * B.parameterRadius
      exact ⟨by linarith [B.input_positive], by linarith [B.parameter_positive]⟩
    have hordinary : complexOrdinaryPart (T.input z) ∈ Y.ordinaryDomain := by
      have h := hroom.1.1
      change T.ordinary.value z ∈ Y.ordinaryDomain at h
      simpa only [hinputOrd] using h
    have hboxInput : (Y.point (T.input z)).2 ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
      simpa only [StableChartData.point, stableBoundedPointAt, hinputOrd] using hboxWide
    have hcentralCover (hlead : j.val ≤ (stableLeadNode A).val) :
        ∃ r, (stableCentral Φ Y word).tag r = flagBandLift T.path j ∧
          T.input z ∈ (stableCentral Φ Y word).domain r := by
      have hreadyS : Hs.Ready T.path z.re := by
        intro e he
        apply hready e
        change e ∈ Hs.comparisons ++ Hp.comparisons
        exact List.mem_append.mpr (Or.inl he)
      have hclock := hHs T hrooms hM hbuf hpoly herr sign j z hlead hz hreadyS
      have hpass : Y.point (T.input z) ∈ stableCentralPassageDomain Φ := by
        change (Y.point (T.input z)).1 ∈ clockSector Φ.sectorThreshold Φ.sectorSlope ∧
          (Y.point (T.input z)).2 ∈
            stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)
        exact ⟨hclock, hboxInput⟩
      have hcentralDomain : T.input z ∈ stableCentralDomain Φ Y := by
        change complexOrdinaryPart (T.input z) ∈ Y.ordinaryDomain ∧
          Y.point (T.input z) ∈ stableCentralPassageDomain Φ
        exact ⟨hordinary, hpass⟩
      refine ⟨flagBandLift T.path j, ?_, ?_⟩
      · simp [stableCentral, ExactZeroCharts.holomorphicLiftedFunction]
      · simpa [stableCentral, ExactZeroCharts.holomorphicLiftedFunction] using hcentralDomain
    have hnotLast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m :=
      Fin.ne_of_lt (Fin.castSucc_lt_last j)
    by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0
    · have hj0 : j.val = 0 := by
        have hv := congrArg Fin.val hroot
        simpa using hv
      have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
          stableCentral Φ Y word := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
        simp only [stableRaw, if_pos hroot]
      rw [hraw]
      exact hcentralCover (by rw [hj0]; exact Nat.zero_le _)
    · by_cases habs : labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩
      · have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
            zeroLifted (FlagLift F) (n + k) := by
          change stableRaw Φ Y word (stableTree X C A word)
            (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
          simp only [stableRaw, if_neg hroot, if_pos habs]
        rw [hraw]
        refine ⟨flagBandLift T.path j, ?_, ?_⟩ <;>
          simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction]
      · have hraw : (stableRawJet X C hC A word E Y hsm).raw sign ⟨j.castSucc, α⟩ =
            stablePrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ := by
          change stableRaw Φ Y word (stableTree X C A word)
            (stablePrefixRaw X C hC A word E Y hsm) sign ⟨j.castSucc, α⟩ = _
          simp only [stableRaw, if_neg hroot, if_neg habs, dif_neg hnotLast]
        by_cases hlead : j.val ≤ (stableLeadNode A).val
        · have hprelead : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
              (stableLeadNode A).val := by simpa using hlead
          have hprefix : stablePrefixRaw X C hC A word E Y hsm sign ⟨j.castSucc, α⟩ =
              stableCentral Φ Y word := by
            unfold stablePrefixRaw
            rw [dif_pos hprelead]
          rw [hraw, hprefix]
          exact hcentralCover hlead
        · have hlate : (stableLeadNode A).val < j.val := by omega
          have hprelead : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
              (stableLeadNode A).val := by simpa using hlead
          have hreadyP : Hp.Ready T.path z.re := by
            intro e he
            apply hready e
            change e ∈ Hs.comparisons ++ Hp.comparisons
            exact List.mem_append.mpr (Or.inr he)
          have hextract := hHp T hrooms hM hbuf hpoly herr sign j z hlate hz hreadyP
          have hprefixDomain : T.input z ∈ stablePrefixDomain X C word Y j.val := by
            unfold stablePrefixDomain
            constructor
            · exact hextract
            · simpa only [Set.mem_setOf_eq, hinputOrd] using hbox
          rw [hraw]
          rw [stablePrefixRaw]
          rw [dif_neg hprelead]
          exact ⟨flagBandLift T.path j, rfl, hprefixDomain⟩
  · intro u hu hterm z hz hwin _ _ _
    have hready := hwin.2
    have hroom := (hord R' T u.sign u.owner z hz).2
    have hcoefComponent : T.ordinary.value z ∈
        connectedComponentIn
          (((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
            (leafExponent u.label hterm)).domain ∩ stableBoxRoom B Y)
          (fun j => (b j : ℂ)) := by
      unfold leafComponentRoom at hroom
      have hroom1 := hroom.1
      rw [Set.mem_iInter₂] at hroom1
      have hu' := hroom1 u hu
      rw [dif_pos hterm] at hu'
      exact hu'
    have hcoefDomain : T.ordinary.value z ∈
        ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
          (leafExponent u.label hterm)).domain :=
      (connectedComponentIn_subset _ _ hcoefComponent).1
    have hinputOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hlastNeZero : (Fin.last m : Fin (m + 1)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      have hm := stableMap_nodes_pos A
      simp at hv
      omega
    have hroot : u.label.1 ≠ 0 := by
      rw [hterm]
      exact hlastNeZero
    by_cases habs : labelAbsent (stableTree X C A word) u.sign u.label
    · have hraw : (stableRawJet X C hC A word E Y hsm).raw u.sign u.label =
          zeroLifted (FlagLift F) (n + k) := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) u.sign u.label = _
        simp [stableRaw, hroot, habs]
      rw [hraw]
      refine ⟨some T.path, ?_, ?_⟩ <;>
        simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction]
    · have hraw : (stableRawJet X C hC A word E Y hsm).raw u.sign u.label =
          ordinaryCoefficientLift
            ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
              (leafExponent u.label hterm)) (FlagLift F) := by
        change stableRaw Φ Y word (stableTree X C A word)
          (stablePrefixRaw X C hC A word E Y hsm) u.sign u.label = _
        simp only [stableRaw, if_neg hroot, if_neg habs, dif_pos hterm]
        rfl
      have hinputDomain : T.input z ∈
          {x | complexOrdinaryPart x ∈
            ((stableRawJet X C hC A word E Y hsm).toPacketAtlas.coefficient u.sign
              (leafExponent u.label hterm)).domain} := by
        simp only [Set.mem_setOf_eq, hinputOrd]
        exact hcoefDomain
      rw [hraw]
      refine ⟨some T.path, ?_, ?_⟩
      · simp [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction]
      · simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction] using hinputDomain

end Hilbert16.OneRateLayers
