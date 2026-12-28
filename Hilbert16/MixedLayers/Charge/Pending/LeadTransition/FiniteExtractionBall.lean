import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.Arguments
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RawChildren
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.UniformDomains
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PlanRoom
/-! # Simultaneous extraction balls for finitely many charges -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The charge of every retained leading child is read on its owning fringe. -/
theorem retained_charge_label (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0)
    (c : ℝ) (hc : c ∈ ((X.plan array R').truncation t ht).terms) :
    ∃ lab : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel lab.1 lab.2 ∧ mixedLeadCharge A lab.2.2 = c / mixedLeadCoeff A := by
  refine ⟨(t.sign, PacketLabel.child t.band t.prefixValues c),
    initialPlan_childRequested ((X.jet array).toCore X.nodes_pos) R' t ht c hc, ?_⟩
  exact charge_snoc_zero t.band hj t.prefixValues hpre c

/-- One numerical threshold makes all arguments of a finite requested charge list small after
bounded motion of the late scales. -/
theorem finite_arguments_small_after_motion (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (charges : Finset ℝ)
    (hlabs : ∀ ν ∈ charges, ∃ lab : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel lab.1 lab.2 ∧ mixedLeadCharge A lab.2.2 = ν)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working,
        ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign z, z ∈ (T.geometry.room sign (mixedLeadNode A)).domain → H.Ready T.path z.re →
          ∀ x : ComplexSpace (n + k),
            complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) →
            (∀ l, mixedLeadNode A ≤ l →
              ‖flagScales X.extension x l - flagScales X.extension (T.input z) l‖ ≤ 1) →
            ∀ ν ∈ charges, ∀ hν : 0 ≤ ν, ∀ s, ‖(X.pres ν hν).argument s x‖ ≤ δ := by
  classical
  let J := {ν : ℝ // ν ∈ charges ∧ 0 ≤ ν}
  have hfin : {ν : ℝ | ν ∈ charges ∧ 0 ≤ ν}.Finite :=
    charges.finite_toSet.subset fun _ h => h.1
  letI : Fintype J := hfin.fintype
  choose Hν hHνc hHν using fun u : J =>
    arguments_small_after_motion X array R' u.val u.property.2 (hlabs u.val u.property.1) M p ε hδ
  let H : RateThreshold m :=
    ⟨(Finset.univ.toList : List J).flatMap fun u => (Hν u).comparisons⟩
  have hin (u : J) (e : RateExpression m × ℝ) (he : e ∈ (Hν u).comparisons) :
      e ∈ H.comparisons := List.mem_flatMap.mpr ⟨u, by simp, he⟩
  have hHc : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
    exact hHνc u e he
  refine ⟨H, hHc, ?_⟩
  intro T hT hM hb hp hε sign z hz hReady x hx hmove ν hνmem hν s
  let u : J := ⟨ν, hνmem, hν⟩
  have hReadyν : (Hν u).Ready T.path z.re := fun e he => hReady e (hin u e he)
  exact hHν u T hT hM hb hp hε sign z hz hReadyν x hx hmove s

/-- A finite requested charge list has one uniform extraction ball for every charge and band. -/
theorem finite_extraction_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (charges : Finset ℝ)
    (hlabs : ∀ ν ∈ charges, ∃ lab : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel lab.1 lab.2 ∧ mixedLeadCharge A lab.2.2 = ν)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (X.plan array R').working,
          ChartTestRooms X.extension T → T.geometry.constant ≤ M →
          T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.error.value u ≤ ε.value u) →
          ∀ sign z, z ∈ (T.geometry.room sign (mixedLeadNode A)).domain → H.Ready T.path z.re →
            ∀ W : ℝ, 1 ≤ W →
              (∀ l, mixedLeadNode A ≤ l → ‖flagScales X.extension (T.input z) l‖ ≤ W) →
              ∀ x ∈ Metric.ball (T.input z) (ε₀ / (C₀ * W) ^ (m + 1)),
                complexOrdinaryPart x ∈ X.boxRoom ∧
                  ∀ ν ∈ charges, ∀ hν : 0 ≤ ν, ∀ j : ℕ,
                    x ∈ (X.rawPres ν hν).extractDomain j := by
  classical
  obtain ⟨δ, hδ, hextract⟩ := finite_extract_small X charges
  obtain ⟨H, hHc, hH⟩ := finite_arguments_small_after_motion X array R' charges hlabs M p ε hδ
  obtain ⟨C₀, hC₀, hmotion⟩ := X.point_motion
  let ε₀ := min 1 X.innerOrdinaryRoom.slack
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one X.innerOrdinaryRoom.slack_positive
  have hε₁ : ε₀ ≤ 1 := min_le_left _ _
  have hεslack : ε₀ ≤ X.innerOrdinaryRoom.slack := min_le_right _ _
  refine ⟨C₀, ε₀, hC₀, hε₀, hε₁, H, hHc, ?_⟩
  intro T hT hM hb hp hε sign z hz hReady W hW hscales x hx
  let x0 := T.input z
  have hord : complexOrdinaryPart x0 = T.ordinary.value z := by
    funext i
    simp [x0, complexOrdinaryPart, PacketTest.input]
  have hcentre : complexOrdinaryPart x0 ∈ (X.plan array R').working.ordinary.larger := by
    rw [hord]
    exact (T.room_ordinary_range hz).2
  have hplan : complexOrdinaryPart x0 ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working :=
    fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hcentre
  have hcentreBall : complexOrdinaryPart x0 ∈ Metric.ball (fun i => (b i : ℂ)) X.radius :=
    (X.boxRoom_sub hplan.1).1.2
  have hden : 1 ≤ (C₀ * W) ^ (m + 1) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀ hW)
  have hrle : ε₀ / (C₀ * W) ^ (m + 1) ≤ ε₀ := div_le_self hε₀.le hden
  have hnear : ‖x - x0‖ < ε₀ / (C₀ * W) ^ (m + 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hmot := hmotion (mixedLeadNode A) W ε₀ hW hε₀ hε₁ x0 x hcentreBall hscales hnear
  have hbox : complexOrdinaryPart x ∈ X.boxRoom :=
    planned_ordinary_ball_inside X array R' x0 hcentre x
      ((Metric.ball_subset_ball (hrle.trans hεslack)) hx)
  have hargs := hH T hT hM hb hp hε sign z hz hReady x hmot.2.1
    (fun l hl => (hmot.2.2.2.2 l hl).trans hε₁)
  refine ⟨hbox, ?_⟩
  intro ν hνmem hν j
  exact hextract ν hνmem hν j x hbox fun s _ => hargs ν hνmem hν s

end Hilbert16.MixedLayers.ChargeLeadTransition
