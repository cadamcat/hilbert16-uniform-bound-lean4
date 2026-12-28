import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.BallBound
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.PlanRoom
/-! # Final transitions outside the chart charges -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem outside_smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_fun_zero]
  simp

/-- An extraction whose value is identically zero is the zero function. -/
private theorem outside_extract_of_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => 0) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = 0 := by
  rw [P.extract_eq_sum j hj α (P.matches_finite j hj α) x]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hP, outside_smallTaylorCoeff_zero, zero_mul]


theorem outside_eventually (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : X.binLimit ≤ t.band.val)
    (hν : 0 ≤ X.charge t.prefixValues) (hmem : X.charge t.prefixValues ∉ X.chargeSet) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hrem : remainder X array R' t ht hν = 0 := by
    funext x
    unfold remainder
    have hz : (widePres X (X.charge t.prefixValues) hν (X.finalBin t.prefixValues)).value = fun _ => 0 :=
      X.value_zero _ hν true _ hmem
    simp only [outside_extract_of_zero _ hz, mul_zero, Finset.sum_const_zero, sub_self, Pi.zero_apply]
  have heq := transition_eqOn X array R' t ht harray hpres hj hb hν
  rw [hrem] at heq
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp at he
  · intro K H hK _ i wd _ z hz _
    have hplan : complexOrdinaryPart ((T.test i).input z) ∈ X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working := by
      have hh := fitPlanRoom_inside (w := X.sideWeight
          (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
        _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
        (((T.test i).room_ordinary_range hz.1).2)
      have hOrd : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
        funext j
        simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
      rw [hOrd]
      exact hh
    rw [laterJet_eqOn (agreement_open X array R') heq wd hplan]
    change ‖complexIndependentJet wd (fun _ => (0 : ℂ)) ((T.test i).input z)‖ ≤ _
    rw [laterJet_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.MixedLayers.FinalTransitionProof
