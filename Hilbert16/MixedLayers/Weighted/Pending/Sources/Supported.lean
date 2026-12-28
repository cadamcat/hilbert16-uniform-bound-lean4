import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Decomposition
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
/-! # Fixed supported decompositions of the weighted raw defects -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

theorem planned_room_preimage (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) (T : PacketTest F n b (X.plan array R).working)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ chartPreimage T X.extension.domain := by
  let P := raisePlanJetOrder
    (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest 2
  have hrange := T.room_ordinary_range hz
  have hfit : T.ordinary.value z ∈ X.planRoom array P.working :=
    fitPlanRoom_inside P _ (X.isOpen_planRoom array P.working)
      (X.germ_mem_planRoom array P.working) hrange.2
  have hbox : T.ordinary.value z ∈ X.boxRoom := hfit.1
  exact ⟨hrange.1, ((X.boxRoom_sub hbox).1).1.1.1⟩

/-- The free-node slots are nonempty whenever the flag has a node. -/
theorem input_dimension_positive (F : FlagSignature m k) (hm : 0 < m) : 0 < n + k := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : last ∈ Set.range F.freeNode := by
    by_contra h
    obtain ⟨s, hs, _, _⟩ := F.leading last h
    have hs' := Fin.lt_def.mp hs
    have hs'' := s.isLt
    dsimp [last] at hs'
    omega
  obtain ⟨t, _⟩ := hlast
  have ht := t.isLt
  omega

/-- A fixed decomposition of each requested defect, empty when its mechanism is absent and
otherwise a single supported cutoff source. -/
theorem exists_supported_decomposition (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i))
    (c : Fin (n + k))
    (hcoord : ∀ x, complexIndependentJet [(c, false)] (coordinateRule c) x ≠ 0)
    (c₀ P : ℝ) (hc₀ : 0 < c₀) (hP : 0 < P) (H : RateThreshold m)
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (hdef : ∀ i sign (j : Fin m) (α : Space j.val),
      (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ wd ∈ (X.plan array R).working.derivatives, ∀ direction,
      ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
        ‖liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) wd direction z‖ ≤
          match X.sourceMechanism j.val with
          | none => 0
          | some (node, cos) =>
            P * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (wd : List (ComplexDerivativeSlot (n + k))) (hwd : wd ∈ (X.plan array R).working.derivatives)
    (direction : DefectDirection (n + k)) :
    ∃ D : SourceDecomposition (E i) sign j (.raw sign ⟨j.castSucc, α⟩) wd direction H,
      D.count ≤ 1 ∧ ∀ q : Fin D.count, ∃ (node : Fin m) (cos : Option (Fin m)),
        X.sourceMechanism j.val = some (node, cos) ∧
        (D.source q).cost = (fun z => mechanismCost X.extension node cos ((T.test i).input z)) ∧
        (D.source q).precision = min c₀ 1 ∧ (D.source q).prefactor = P ∧
        (D.source q).costLower = 1 ∧ (D.source q).mechanism.joinIndex = none ∧
        (∀ c' r' hr' hd' hl' cos' hc', (D.source q).mechanism =
          SourceMechanism.cutoff c' r' hr' hd' hl' cos' hc' → c' = c) := by
  classical
  have hatom : (T.test i).sourceRegion H sign j
      (.raw sign ⟨j.castSucc, α⟩ : PacketAtom ((X.jet array).toCore X.nodes_pos)) ⊆
      (PacketAtom.raw sign ⟨j.castSucc, α⟩).domain (E i) := by
    intro z hz
    change z ∈ (E i).domain sign ⟨j.castSucc, α⟩
    rw [(hE i).domain]
    exact (hseed i z hz.1.2).1 _ _ hz.2
  cases hsrc : X.sourceMechanism j.val with
  | none =>
    have hzero : ∀ z ∈ ((T.test i).geometry.room sign j).domain,
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
        liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) wd direction z = 0 := by
      intro z hz admitted hready
      have hb : ‖liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) wd direction z‖ ≤ 0 := by
        simpa only [hsrc] using hdef i sign j α hα wd hwd direction z hz admitted hready
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    let D := zeroReadyDecomposition (E := E i) (sign := sign) (j := j)
      (.raw sign ⟨j.castSucc, α⟩) wd direction H hatom hzero
    exact ⟨D, by change 0 ≤ 1; omega, fun q => Fin.elim0 q⟩
  | some nc =>
    obtain ⟨node, cos⟩ := nc
    obtain ⟨hr, hd, hl, hc⟩ := X.sourceMechanism_spec j node cos hsrc
    have hregion : ((T.test i).geometry.room sign j).domain ⊆
        (SourceMechanism.cutoff (C := (X.jet array).toCore X.nodes_pos) c node hr hd hl cos hc).region
          (E i) sign := by
      intro z hz
      have hpre := planned_room_preimage X array R (T.test i) sign j hz
      refine ⟨(hE i).cutoff_domain c hpre, ⟨(c, false), ?_⟩⟩
      rw [(hE i).cutoff_jet c (none : FlagLift F) [(c, false)] z hpre]
      exact hcoord ((T.test i).input z)
    have hpositive : ∀ z ∈ ((T.test i).geometry.room sign j).domain,
        H.Ready (T.test i).path z.re →
        0 < mechanismCost X.extension node cos ((T.test i).input z) := by
      intro z hz _
      exact mechanismCost_positive X.extension (T.test i) (hrooms i) hz node cos hc
    have hbaseline : ∀ z ∈ ((T.test i).geometry.room sign j).domain,
        (SourceMechanism.cutoff (C := (X.jet array).toCore X.nodes_pos) c node hr hd hl cos hc).baseline
          sign (T.test i) z = mechanismCost X.extension node cos ((T.test i).input z) := by
      intro z hz
      exact cutoff_baseline_eq_cost ((X.jet array).toCore X.nodes_pos)
        X.extension (T.test i) (hrooms i) hz c node hr hd hl cos hc
    have hbound : ∀ z ∈ ((T.test i).geometry.room sign j).domain,
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
        ‖liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) wd direction z‖ ≤
          P * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) := by
      intro z hz admitted hready
      have hb := hdef i sign j α hα wd hwd direction z hz admitted hready
      rw [hsrc] at hb
      exact hb
    let D := readyCutoffDecomposition (E := E i) (sign := sign) (j := j)
      (.raw sign ⟨j.castSucc, α⟩) wd direction H c node hr hd hl cos hc
      (fun z => mechanismCost X.extension node cos ((T.test i).input z)) P c₀ hP hc₀
      hatom hregion hpositive hbaseline hbound
    refine ⟨D, le_rfl, ?_⟩
    intro q
    refine ⟨node, cos, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro c' r' hr' hd' hl' cos' hc' heq
    let getRule : SourceMechanism ((X.jet array).toCore X.nodes_pos) j → Option (Fin (n + k)) :=
      fun μ => match μ with
      | .cutoff c _ _ _ _ _ _ => some c
      | .join _ _ => none
    have h := congrArg getRule heq
    change some c = some c' at h
    exact (Option.some.inj h).symm

#print axioms exists_supported_decomposition

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
