import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AllFreeEstimateWitness
import Hilbert16.ChartRoomContinuation.AllFreeExponential
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # Canonical chart estimates for entirely free flags -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- The selected chart path of an entirely free flag has the canonical
estimates of every finite order. Its logarithms and the witness logarithms
agree through all real and angular derivatives. The original anchor data
supply the same exceptional terms.
Source: `02-flags.tex:288–305,352–407`, `04-calculus.tex:34–42,751–786`. -/
theorem interpolatedPathEstimates_allFree
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b R ι)
    (i : ι) (I : InterpolatedMember E (B.test i)) (allFree : ∀ j, j ∈ Set.range F.freeNode)
    (N : ℕ) (S₀ : ℝ) :
    ∃ T, S₀ ≤ T ∧ Nonempty (PathEstimates (B.test i).path
      (fun _ _ => chartDetermination E (B.test i).path I.formula.test.value
        I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N 4 T) := by
  let P := (B.test i).path
  let D := chartDetermination E P I.formula.test.value I.formula.test.domain
    I.formula.test.domain_open I.formula.test.holomorphic
  obtain ⟨c, ordered, large, last, free, reference, uncapped⟩ :=
    (B.free_rules i).exists_allFree_exponential allFree
  obtain ⟨W, D', S, ⟨H⟩, anchor, witnessRef, witnessFree, witnessLog, witnessGap⟩ :=
    exists_allFree_exponential_estimates allFree P.smallestNode P.smallest_last c ordered large last P.anchor N
  have afterReference (j : Fin m) {u : ℝ} (hu : P.start < u) :
      P.referenceLog j u = W.referenceLog j u := (reference j u hu).trans (witnessRef j u).symm
  have referenceNear (j : Fin m) {u : ℝ} (hu : P.start < u) :
      P.referenceLog j =ᶠ[𝓝 u] W.referenceLog j :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) (fun _ hv => afterReference j hv)
  have afterRate (j : Fin m) {u : ℝ} (hu : P.start < u) : P.rate j u = W.rate j u :=
    (referenceNear j hu).deriv_eq
  have rateNear (j : Fin m) {u : ℝ} (hu : P.start < u) : P.rate j =ᶠ[𝓝 u] W.rate j :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) (fun _ hv => afterRate j hv)
  have freeFormula : P.freeLog = W.freeLog := funext fun z => funext fun l =>
    (free l z).trans (witnessFree l z).symm
  have logFormula (j : Fin m) : D.logarithm j = D'.logarithm j := by
    obtain ⟨l, hl⟩ := allFree j
    rw [← hl]
    funext z
    change flagLogVector F (E.background (I.formula.test.value z)) (P.freeLog z) (F.freeNode l) =
      D'.logarithm (F.freeNode l) z
    rw [flagLogVector_free, free, witnessLog]
  have entering (j : Fin m) (hj : 0 < j.val) : P.enteringExceptional j = W.enteringExceptional j := by
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have successor : prev.val + 1 < m := by dsimp [prev]; omega
    simp only [FreePath.enteringExceptional, dite_eq_left hj]
    change P.exceptional prev = W.exceptional prev
    have originalGap : P.uncappedAnchor prev =
        some ((c prev - c ⟨prev.val + 1, successor⟩) * Real.exp P.anchor) := uncapped prev successor
    rw [FreePath.exceptional, FreePath.exceptional, originalGap, witnessGap prev successor]
  have thin : ∀ᶠ u in atTop, ∀ j : Fin m, 4 / W.rate j u < 1 := by
    refine eventually_all.2 fun j => ?_
    have lim : Tendsto (fun u => 4 / W.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact (tendsto_order.1 lim).2 _ one_pos
  obtain ⟨thinStart, hthin⟩ := eventually_atTop.mp thin
  let T := max S₀ (max P.start (max S thinStart))
  have leStart : P.start ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have leWitness : S ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have leThin : thinStart ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have refEq (j : Fin m) {u : ℝ} (hu : T < u) : P.referenceLog j u = W.referenceLog j u :=
    afterReference j (leStart.trans_lt hu)
  have rateEq (j : Fin m) {u : ℝ} (hu : T < u) : P.rate j u = W.rate j u := afterRate j (leStart.trans_lt hu)
  have covered {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 T) : z ∈ angularRange W j 4 S := by
    refine ⟨leWitness.trans_lt hz.1, ?_⟩
    rw [← rateEq j hz.1]
    exact hz.2
  have stripDomain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have referenceJet (j : Fin m) (r : ℕ) {u : ℝ} (hu : T < u) :
      realJet r (fun x => (P.referenceLog j x : ℂ)) u =
        realJet r (fun x => (W.referenceLog j x : ℂ)) u := by
    rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
    exact ((referenceNear j (leStart.trans_lt hu)).fun_comp Complex.ofReal).iteratedDeriv_eq r
  have gapJet (j l : Fin m) (r : ℕ) {u : ℝ} (hu : T < u) :
      realJet r (fun x => ((P.referenceLog j x - P.referenceLog l x : ℝ) : ℂ)) u =
        realJet r (fun x => ((W.referenceLog j x - W.referenceLog l x : ℝ) : ℂ)) u := by
    rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
    have near := (referenceNear j (leStart.trans_lt hu)).sub (referenceNear l (leStart.trans_lt hu))
    exact (near.fun_comp Complex.ofReal).iteratedDeriv_eq r
  refine ⟨T, le_max_left _ _, ⟨{
    path_domain := fun _ z _ => I.entire.symm ▸ mem_univ z
    determination_domain := ?_
    constant := H.constant
    constant_positive := H.constant_positive
    polylogPower := H.polylogPower
    error := H.error
    positive := ?_
    diverges := fun j => (H.diverges j).congr' (eventually_atTop.2
      ⟨P.start + 1, fun _ h => (afterReference j (by linarith)).symm⟩)
    rate_diverges := fun j => (H.rate_diverges j).congr' (eventually_atTop.2
      ⟨P.start + 1, fun _ h => (afterRate j (by linarith)).symm⟩)
    gap_diverges := ?_
    first_bounds := ?_
    gaps := ?_
    rate_order := ?_
    adjacent_speed := ?_
    jets := ?_
    gap_jets := ?_
    second_small := ?_
    angular_real := ?_
    angular_imaginary := ?_
    angular_gap := ?_
    angular_speed := ?_
    vertical_real_speed := ?_
    vertical_jets := ?_
    vertical_gap_jets := ?_
    free_jets := ?_
    exceptional_error := H.exceptional_error
    exceptional := ?_
    exceptional_speed := ?_
    horizontal_phase := ?_ }⟩⟩
  · intro sign j z hz
    have strip : z ∈ interpolationStrip 1 := (covered hz).2.trans (hthin z.re (leThin.trans hz.1.le) j)
    exact ⟨I.entire.symm ▸ mem_univ z, stripDomain.symm ▸ strip, I.chart (I.maps strip)⟩
  · intro j u hu
    rw [refEq j hu, rateEq j hu]
    exact H.positive j u (leWitness.trans_lt hu)
  · intro j l order
    apply (H.gap_diverges j l order).congr'
    filter_upwards [eventually_gt_atTop T] with u hu
    rw [refEq j hu, refEq l hu]
  · intro j u hu
    rw [refEq j hu, rateEq j hu]
    exact H.first_bounds j u (leWitness.trans_lt hu)
  · intro j l u order hu
    rw [refEq j hu, refEq l hu, rateEq j hu, rateEq l hu]
    exact H.gaps j l u order (leWitness.trans_lt hu)
  · intro j l u order hu
    rw [rateEq j hu, rateEq l hu]
    exact H.rate_order j l u order (leWitness.trans_lt hu)
  · intro j next u hu
    rw [rateEq j hu, rateEq ⟨j.val + 1, next⟩ hu, refEq j hu, refEq ⟨j.val + 1, next⟩ hu]
    exact H.adjacent_speed j next u (leWitness.trans_lt hu)
  · intro j r u positive order hu
    rw [referenceJet j r hu, refEq j hu]
    exact H.jets j r u positive order (leWitness.trans_lt hu)
  · intro j l r u order positive orderN hu
    rw [gapJet j l r hu, refEq j hu, refEq l hu]
    exact H.gap_jets j l r u order positive orderN (leWitness.trans_lt hu)
  · intro j u hu
    rw [(rateNear j (leStart.trans_lt hu)).deriv_eq, rateEq j hu]
    exact H.second_small j u (leWitness.trans_lt hu)
  · intro sign j l z hjl hz
    rw [logFormula l, refEq l hz.1]
    exact H.angular_real sign j l z hjl (covered hz)
  · intro sign j l z hjl hz
    rw [logFormula l, rateEq l hz.1]
    exact H.angular_imaginary sign j l z hjl (covered hz)
  · intro sign j l v z hjl hlv hz
    rw [logFormula l, logFormula v, rateEq l hz.1, rateEq v hz.1]
    exact H.angular_gap sign j l v z hjl hlv (covered hz)
  · intro sign j l z hjl hz
    rw [logFormula l, rateEq l hz.1]
    exact H.angular_speed sign j l z hjl (covered hz)
  · intro sign j l z hjl hz
    rw [logFormula l, rateEq l hz.1]
    exact H.vertical_real_speed sign j l z hjl (covered hz)
  · intro sign j l r z hjl low high hz
    rw [logFormula l, refEq l hz.1]
    exact H.vertical_jets sign j l r z hjl low high (covered hz)
  · intro sign j l v r z hjl hlv low high hz
    rw [logFormula l, logFormula v, refEq l hz.1, refEq v hz.1]
    exact H.vertical_gap_jets sign j l v r z hjl hlv low high (covered hz)
  · intro j l r z earlier order hz
    rw [freeFormula, refEq (F.freeNode l) hz.1]
    exact H.free_jets j l r z earlier order (covered hz)
  · intro j hj power u hu
    rw [rateEq _ hu, entering j hj, FreePath.scale, refEq j hu]
    exact H.exceptional j hj power u (leWitness.trans_lt hu)
  · intro j hj u hu large
    rw [entering j hj, ← anchor, rateEq _ hu]
    exact H.exceptional_speed j hj u (leWitness.trans_lt hu) (by rwa [← entering j hj])
  · intro sign j
    obtain ⟨C, U, bound⟩ := H.horizontal_phase sign j
    refine ⟨C, U, fun z hz hu => ?_⟩
    rw [logFormula j, refEq j hz.1]
    exact bound z (covered hz) hu

#print axioms interpolatedPathEstimates_allFree

end Hilbert16.FramePolynomial.ChartRoomAssembly
