import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitWindow
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.FlagContours.Slice
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.Retest.FormalArray
/-! # The real axis of an analytic-operation window

Uniform reads of positive-height trials give the same estimates on the real axis at a common mark.
The signed raw representatives agree as germs wherever their domains overlap.
Source: `03-separation.tex:115–130,276–277`; `04-calculus.tex:197–205,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open Hilbert16.CleanRoom.JointGrowth Hilbert16.OrdinaryProducers
open scoped Topology ContDiff

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b} {K : PacketCore Tag F n b}

/-- At a common mark, uniform band estimates hold at the limit of inputs which have those estimates. -/
theorem bandRead_of_tendsto {α : Type} {l : Filter α} [l.NeBot] {x : ComplexSpace (n + k)}
    {input : α → ComplexSpace (n + k)} (tends : Tendsto input l (𝓝 x))
    {sign : Bool} {j : Fin m} {mark : Tag} {M weight ε : ℝ} {logs : Fin k → ℝ}
    (rep : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) mark x)
    (coef : ordinaryProjection n k x ∈ (K.coefficient true 0).domain)
    (read : ∀ᶠ i in l, ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) mark (input i),
      BandRead K R M weight ε logs r) :
    BandRead K R M weight ε logs rep := by
  let raw := K.raw sign ⟨j.castSucc, 0⟩
  let f := raw.value rep.representative
  let g := ordinaryCoefficientExtension (k := k) (K.coefficient true 0).value
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
    (raw.smooth rep.representative).contDiffAt ((raw.domain_open rep.representative).mem_nhds rep.contains)
  have smoothZero : ContDiffAt ℝ (⊤ : ℕ∞) g x := by
    change ContDiffAt ℝ (⊤ : ℕ∞) ((K.coefficient true 0).value ∘ ordinaryProjection n k) x
    exact (((K.coefficient true 0).analytic _ coef).restrictScalars (𝕜 := ℝ)).contDiffAt.comp x
      (ordinaryProjection n k).contDiff.contDiffAt
  have jets (w : List (ComplexDerivativeSlot (n + k))) :
      Tendsto (fun i => complexIndependentJet w f (input i)) l (𝓝 (complexIndependentJet w f x)) :=
    (complexIndependentJet_contDiffAt w smooth).continuousAt.tendsto.comp tends
  have zeroJets (w : List (ComplexDerivativeSlot (n + k))) :
      Tendsto (fun i => complexIndependentJet w g (input i)) l (𝓝 (complexIndependentJet w g x)) :=
    (complexIndependentJet_contDiffAt w smoothZero).continuousAt.tendsto.comp tends
  have agrees (w : List (ComplexDerivativeSlot (n + k))) :
      ∀ᶠ i in l, ∃ r : RepresentativeAt raw mark (input i), BandRead K R M weight ε logs r ∧
        complexIndependentJet w (raw.value r.representative) (input i) = complexIndependentJet w f (input i) := by
    filter_upwards [read, tends.eventually ((raw.domain_open rep.representative).mem_nhds rep.contains)] with i held inside
    obtain ⟨r, reading⟩ := held
    have same : raw.value r.representative =ᶠ[𝓝 (input i)] f := by
      filter_upwards [(raw.domain_open r.representative).mem_nhds r.contains,
        (raw.domain_open rep.representative).mem_nhds inside] with y hy hy'
      exact raw.overlap r.representative rep.representative (r.same_lift.trans rep.same_lift.symm) ⟨hy, hy'⟩
    exact ⟨r, reading, (complexIndependentJet_eventuallyEq same w).eq_of_nhds⟩
  refine ⟨fun w hw ord => ?_, fun w hw ord => ?_, fun w hw q arrives later => ?_⟩
  · apply le_of_tendsto (jets w).norm
    filter_upwards [agrees w] with i hi
    obtain ⟨r, hr, same⟩ := hi
    rw [← same]
    exact hr.ordinary w hw ord
  · apply le_of_tendsto ((jets w).sub (zeroJets w)).norm
    filter_upwards [agrees w] with i hi
    obtain ⟨r, hr, same⟩ := hi
    rw [← same]
    exact hr.close w hw ord
  · apply le_of_tendsto (tendsto_const_nhds.mul (jets w).norm)
    filter_upwards [agrees w] with i hi
    obtain ⟨r, hr, same⟩ := hi
    rw [← same]
    exact hr.free w hw q arrives later

/-- Let a positive-height trial tend vertically to the real point. The real point has no owning seam.
The representative at its chart mark is read with the same bound as the trials. -/
theorem windowRead_on_ray (H : RegularOperation A B) (e : Fin s) (T : PacketTest F n b O)
    {mark : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {u M : ℝ}
    (room : (u : ℂ) ∈ (T.geometry.room sign j).domain)
    (ordinary : T.ordinary.value u ∈ ((A.core e).coefficient true 0).domain)
    (rep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (mark sign j) (T.input u))
    (readUp : ∀ z : ℂ, z.re = u → 0 < signedHeight sign z → z ∈ (T.geometry.room sign j).belowSide →
      WindowBandRead H T R e M mark sign j z) :
    WindowBandRead H T R e M mark sign j u := by
  have z : Continuous (atHeight sign u) := by
    unfold atHeight
    fun_prop
  have limit : Tendsto (atHeight sign u) (𝓝[>] (0 : ℝ)) (𝓝 (atHeight sign u 0)) :=
    z.continuousAt.continuousWithinAt
  have z0 : Tendsto (atHeight sign u) (𝓝[>] (0 : ℝ)) (𝓝 (u : ℂ)) := by
    simpa only [atHeight, mul_zero, Complex.ofReal_zero, add_zero] using limit
  have input := (input_analyticAt_of_mem T (T.room_ordinary_range room).1
    (T.geometry.path_domain sign j room)).continuousAt.tendsto.comp z0
  have projection : ordinaryProjection n k (T.input u) ∈ ((A.core e).coefficient true 0).domain := by
    rw [ordinaryProjection_input]
    exact ordinary
  have openRoom : IsOpen (T.geometry.room sign j).domain := by
    let D := T.geometry.room sign j
    have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt (D.continuous_lower.comp Complex.continuous_re) height).inter
        (isOpen_lt height (D.continuous_upper.comp Complex.continuous_re)))
  have roomNear := z0.eventually (openRoom.mem_nhds room)
  have sidePositive : 0 < (T.geometry.room sign j).side u := by
    have start : (T.geometry.room sign j).start < u := by simpa only [Complex.ofReal_re] using room.1
    have order := (T.geometry.room sign j).ordered u start
    have collar := (T.geometry.room sign j).collar_positive u start
    have good := (T.geometry.room sign j).collar_small u start
    have side := (T.geometry.room sign j).side_positive u start
    linarith [order.2.1, good.1]
  have above : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  have below : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < (T.geometry.room sign j).side u :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds sidePositive)
  have read : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∃ r : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩)
      (mark sign j) (T.input (atHeight sign u v)),
      BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1)
        (fun q => T.path.referenceLog (F.freeNode q) u) r := by
    filter_upwards [roomNear, above, below] with v inRoom positive high
    obtain ⟨r, band, _⟩ := readUp (atHeight sign u v) (atHeight_re sign u v)
      (by rwa [signedHeight_atHeight]) ⟨inRoom, by simpa only [atHeight_re, signedHeight_atHeight] using high.le⟩
    exact ⟨r, by simpa only [atHeight_re] using band⟩
  refine ⟨rep, bandRead_of_tendsto input rep projection read, fun fringe => ?_⟩
  have collar := (T.geometry.room sign j).collar_small _ room.1
  have high := fringe.2.1
  simp only [Complex.ofReal_re] at collar
  simp only [Complex.ofReal_re, signedHeight, Complex.ofReal_im, mul_zero] at high
  exact False.elim (by linarith [collar.1, collar.2])

#print axioms bandRead_of_tendsto
#print axioms windowRead_on_ray

end Hilbert16.CleanRoom.PositiveAnalytic
