import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-!
# Coverage assembly of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. As `layerRawJet_coverage` (OneRateLayers/Pending/LayerCoverageAssembly.lean). Given `R' M p ε`: the requested
labels are finitely many; let `Hc` from `hcentral R' M p ε` and, for each charge `ν ≥ 0` of a requested label after the leading
node (finitely many; `hpres` needs the label, `X.label_sideWeight`), `Hν` from `hpres`; `H` the concatenation of their
comparisons. Raw functions (`MixedChargeChart.jet`, `mixedRaw`, `MixedChargeChart.prefixRaw`): root and present labels with `j ≤ lead`
are `mixedCentral` (domain `mixedCentralDomain X.passage X.data`, from `hcentral`); absent labels `zeroLifted` (domain
`univ`); present labels after the lead with charge `ν ≥ 0` the extraction (domain `extractDomain j`, from `hpres`), with
negative charge `zeroLifted`; last labels `ordinaryCoefficientLift`, whose domain is one of the sets intersected in
`leafComponentRoom` and contains the plan room (`fitPlanRoom_inside`, `X.planRoom`). Representative `flagBandLift T.path j`,
tags `id`; `complexOrdinaryPart (T.input z) = T.ordinary.value z`. -/
/-- The comparable mixed jet covers the far rooms of every chart-room test of its plans once the test inputs lie in the
central domain up to the leading node and in the extraction domains of the requested charges after it. -/
theorem MixedChargeChart.rawJet_coverage (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (hcentral : ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (mixedLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ mixedCentralDomain X.passage X.data)
    (hpres : ∀ (R' : PacketRequest m n k b) (ν : ℝ) (hν : 0 ≤ ν),
      (∃ l : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel l.1 l.2 ∧ mixedLeadCharge A l.2.2 = ν) →
      ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (X.rawPres ν hν).extractDomain j.val) :
    ChartCoverage (X.jet array) X.nodes_pos (X.plan array) := by
  classical
  change ∀ (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus),
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working, ChartTestRooms X.extension T →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) → ChartCovered (X.jet array) T H
  intro R' M p ε
  obtain ⟨Hc, hHc, hcentralCov⟩ := hcentral R' M p ε
  let W := (X.plan array R').working
  let presThreshold : Bool × PacketLabel m → RateThreshold m := fun l =>
    if hl : l ∈ requestedMainLabels W then
      if hν : 0 ≤ mixedLeadCharge A l.2.2 then
        Classical.choose
          (hpres R' (mixedLeadCharge A l.2.2) hν ⟨l, mem_requestedMainLabels.mp hl, rfl⟩ M p ε)
      else ⟨[]⟩
    else ⟨[]⟩
  have hpresThreshold_comparisons (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels W) :
      ∀ e ∈ (presThreshold l).comparisons, ChartComparison e := by
    dsimp [presThreshold]
    rw [dif_pos hl]
    by_cases hν : 0 ≤ mixedLeadCharge A l.2.2
    · rw [dif_pos hν]
      exact (Classical.choose_spec
        (hpres R' (mixedLeadCharge A l.2.2) hν ⟨l, mem_requestedMainLabels.mp hl, rfl⟩ M p ε)).1
    · rw [dif_neg hν]
      simp
  have hpresThreshold_coverage (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels W)
      (hν : 0 ≤ mixedLeadCharge A l.2.2) :
      ∀ T : PacketTest F n b W, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
          (presThreshold l).Ready T.path z.re →
            T.input z ∈ (X.rawPres (mixedLeadCharge A l.2.2) hν).extractDomain j.val := by
    dsimp [presThreshold]
    rw [dif_pos hl, dif_pos hν]
    exact (Classical.choose_spec
      (hpres R' (mixedLeadCharge A l.2.2) hν ⟨l, mem_requestedMainLabels.mp hl, rfl⟩ M p ε)).2
  let H : RateThreshold m := ⟨Hc.comparisons ++
    (requestedMainLabels W).toList.flatMap (fun l => (presThreshold l).comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    change e ∈ Hc.comparisons ++ (requestedMainLabels W).toList.flatMap (fun l => (presThreshold l).comparisons) at he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    · rcases List.mem_flatMap.mp he with ⟨l, hl, he⟩
      have hl' : l ∈ requestedMainLabels W := by simpa using hl
      exact hpresThreshold_comparisons l hl' e he
  · intro T hrooms hM hbuffer hpoly herr
    have hcentralReady (z : ℂ) (hready : H.Ready T.path z.re) : Hc.Ready T.path z.re := by
      intro e he
      apply hready e
      change e ∈ Hc.comparisons ++ (requestedMainLabels W).toList.flatMap
        (fun l => (presThreshold l).comparisons)
      exact List.mem_append.mpr (Or.inl he)
    have hpresReady (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels W) (z : ℂ)
        (hready : H.Ready T.path z.re) : (presThreshold l).Ready T.path z.re := by
      intro e he
      apply hready e
      change e ∈ Hc.comparisons ++ (requestedMainLabels W).toList.flatMap
        (fun l => (presThreshold l).comparisons)
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨l, by simpa using hl, he⟩
    have coveredRaw {sgn : Bool} {α : PacketLabel m}
        {g : LiftedFunction (FlagLift F) (n + k)} {lift : FlagLift F}
        {x : ComplexSpace (n + k)}
        (hraw : (X.jet array).raw sgn α = g)
        (hr : RepresentativeAt g lift x) :
        ∃ r, ((X.jet array).raw sgn α).tag r = lift ∧
          x ∈ ((X.jet array).raw sgn α).domain r := by
      let rr := hr.cast hraw.symm
      exact ⟨rr.representative, rr.same_lift, rr.contains⟩
    apply ChartCovered.of_requests
    · intro sign j α z hlabel hz hwin _
      have hready := hwin.2
      let β : PacketLabel m := ⟨j.castSucc, α⟩
      let l : Bool × PacketLabel m := (sign, β)
      have hl : l ∈ requestedMainLabels W :=
        mem_requestedMainLabels.mpr hlabel
      have hroot : β.1 = 0 → j.val = 0 := by
        intro h
        have hv : β.1.val = 0 := congrArg Fin.val h
        simpa [β] using hv
      have hterminal : β.1 ≠ Fin.last m := by
        intro h
        have hv : j.val = m := by
          have hv' : β.1.val = (Fin.last m).val := congrArg Fin.val h
          simpa [β] using hv'
        have hjm : j.val < m := j.isLt
        omega
      by_cases hβroot : β.1 = 0
      · have hj0 : j.val = 0 := hroot hβroot
        have hjlead : j.val ≤ (mixedLeadNode A).val := by omega
        have hdom := hcentralCov T hrooms hM hbuffer hpoly herr sign j z hjlead hz
          (hcentralReady z hready)
        have hraw : (X.jet array).raw sign β = mixedCentral X.passage X.data word := by
          change mixedRaw (mixedCentral X.passage X.data word)
            (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
              mixedCentral X.passage X.data word
          simp only [mixedRaw, if_pos hβroot]
        have hrep : RepresentativeAt (mixedCentral X.passage X.data word)
            (flagBandLift T.path j) (T.input z) := by
          refine ⟨flagBandLift T.path j, ?_, rfl⟩
          simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hdom
        exact coveredRaw hraw hrep
      · by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign β
        · have hβnotZero : j.castSucc ≠ 0 := by
            intro h
            apply hβroot
            simpa [β] using h
          have hβnotRoot : β.1 ≠ 0 := by simpa [β] using hβnotZero
          have hraw : (X.jet array).raw sign β = zeroLifted (FlagLift F) (n + k) := by
            change mixedRaw (mixedCentral X.passage X.data word)
              (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                zeroLifted (FlagLift F) (n + k)
            simp only [mixedRaw, if_neg hβnotRoot, if_pos habsent]
          have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
              (flagBandLift T.path j) (T.input z) := by
            exact ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
          exact coveredRaw hraw hrep
        · by_cases hjlead : j.val ≤ (mixedLeadNode A).val
          · have hdom := hcentralCov T hrooms hM hbuffer hpoly herr sign j z hjlead hz
              (hcentralReady z hready)
            have hβnotZero : j.castSucc ≠ 0 := by
              intro h
              apply hβroot
              simpa [β] using h
            have hβnotRoot : β.1 ≠ 0 := by simpa [β] using hβnotZero
            have hrawPrefix : (X.jet array).raw sign β = X.prefixRaw sign β := by
              change mixedRaw (mixedCentral X.passage X.data word)
                (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                  X.prefixRaw sign β
              simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
            have hprefix : X.prefixRaw sign β = mixedCentral X.passage X.data word := by
              have hjlead' : β.1.val ≤ (mixedLeadNode A).val := by simpa [β] using hjlead
              simp only [MixedChargeChart.prefixRaw, if_pos hjlead']
            have hraw := hrawPrefix.trans hprefix
            have hrep : RepresentativeAt (mixedCentral X.passage X.data word)
                (flagBandLift T.path j) (T.input z) := by
              refine ⟨flagBandLift T.path j, ?_, rfl⟩
              simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hdom
            exact coveredRaw hraw hrep
          · have hjlate : (mixedLeadNode A).val < j.val := by omega
            have hβnotZero : j.castSucc ≠ 0 := by
              intro h
              apply hβroot
              simpa [β] using h
            have hβnotRoot : β.1 ≠ 0 := by simpa [β] using hβnotZero
            by_cases hν : 0 ≤ mixedLeadCharge A β.2
            · have hdom := hpresThreshold_coverage l hl hν T hrooms hM hbuffer hpoly herr
                sign j z hz (hpresReady l hl z hready)
              have hraw : (X.jet array).raw sign β = X.prefixRaw sign β := by
                change mixedRaw (mixedCentral X.passage X.data word)
                  (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                    X.prefixRaw sign β
                simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
              have hprefix : X.prefixRaw sign β =
                  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).extractDomain j.val)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).extract j.val j.isLt.le β.2)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).isOpen_extractDomain j.val)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).analyticOnNhd_extract j.val j.isLt.le β.2) := by
                have hjnotlead : ¬ β.1.val ≤ (mixedLeadNode A).val := by
                  simpa [β] using (not_le_of_gt hjlate)
                simp only [MixedChargeChart.prefixRaw, if_neg hjnotlead, dif_pos hν]
                simp [β]
              have hrep : RepresentativeAt
                  (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).extractDomain j.val)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).extract j.val j.isLt.le β.2)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).isOpen_extractDomain j.val)
                    ((X.rawPres (mixedLeadCharge A β.2) hν).analyticOnNhd_extract j.val j.isLt.le β.2))
                  (flagBandLift T.path j) (T.input z) := by
                refine ⟨flagBandLift T.path j, ?_, rfl⟩
                simpa [l, ExactZeroCharts.holomorphicLiftedFunction] using hdom
              exact coveredRaw hraw (hrep.cast hprefix.symm)
            · have hraw : (X.jet array).raw sign β = X.prefixRaw sign β := by
                change mixedRaw (mixedCentral X.passage X.data word)
                  (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                    X.prefixRaw sign β
                simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
              have hprefix : X.prefixRaw sign β = zeroLifted (FlagLift F) (n + k) := by
                have hjnotlead : ¬ β.1.val ≤ (mixedLeadNode A).val := by
                  simpa [β] using (not_le_of_gt hjlate)
                simp only [MixedChargeChart.prefixRaw, if_neg hjnotlead, dif_neg hν]
              have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
                  (flagBandLift T.path j) (T.input z) :=
                ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
              exact coveredRaw hraw (hrep.cast hprefix.symm)
    · intro u hu hterminal z hz hwin _ _ _
      have hready := hwin.2
      have huPlan : u ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working.domainUses := by
        change u ∈ W.domainUses at hu
        exact hu
      have hroot : u.label.1 ≠ 0 := by
        intro hzero
        have hv : u.label.1.val = 0 := congrArg Fin.val hzero
        have hlast : u.label.1.val = m := by simpa using congrArg Fin.val hterminal
        have hm : 0 < m := X.nodes_pos
        omega
      have hordinary := (T.room_ordinary_range hz).2
      have hroomPlan : T.ordinary.value z ∈ X.planRoom array
          (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working := by
        have hsubset : W.ordinary.larger ⊆ X.planRoom array
            (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working := by
          dsimp [W, MixedChargeChart.plan]
          exact fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
        exact hsubset hordinary
      have hleaf : T.ordinary.value z ∈ leafComponentRoom (X.jet array).toPacketAtlas
          (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
          X.boxRoom := by
        exact hroomPlan.2.1
      have hcomponent : T.ordinary.value z ∈ connectedComponentIn
          (((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterminal)).domain ∩
            X.boxRoom) (fun j => (b j : ℂ)) := by
        have hleaf' := hleaf
        simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter] at hleaf'
        have hmem := hleaf'.1 u huPlan
        simpa [hterminal] using hmem
      have hcoeff : T.ordinary.value z ∈
          ((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterminal)).domain :=
        (connectedComponentIn_subset _ _ hcomponent).1
      have hordinaryPart : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
        funext i
        simp [complexOrdinaryPart, PacketTest.input]
      by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) u.sign u.label
      · have hraw : (X.jet array).raw u.sign u.label = zeroLifted (FlagLift F) (n + k) := by
          change mixedRaw (mixedCentral X.passage X.data word)
            (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw u.sign u.label =
              zeroLifted (FlagLift F) (n + k)
          simp only [mixedRaw, if_neg hroot, if_pos habsent]
        have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
            (some T.path) (T.input z) := ⟨some T.path, Set.mem_univ _, rfl⟩
        exact coveredRaw hraw hrep
      · have hraw : (X.jet array).raw u.sign u.label =
            ordinaryCoefficientLift
              (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
                (exponentOfCoordinates m (leafExponent u.label hterminal))))
              (FlagLift F) := by
          change mixedRaw (mixedCentral X.passage X.data word)
            (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw u.sign u.label =
              ordinaryCoefficientLift
                (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
                  (exponentOfCoordinates m (leafExponent u.label hterminal))))
                (FlagLift F)
          simp only [mixedRaw, if_neg hroot, if_neg habsent, dif_pos hterminal]
        have hrep : RepresentativeAt
            (ordinaryCoefficientLift
              (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
                (exponentOfCoordinates m (leafExponent u.label hterminal))))
              (FlagLift F)) (some T.path) (T.input z) := by
          refine ⟨some T.path, ?_, rfl⟩
          simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction,
            hordinaryPart, MixedChargeChart.jet] using hcoeff
        exact coveredRaw hraw hrep

end Hilbert16.MixedLayers
