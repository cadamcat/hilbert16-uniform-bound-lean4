import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ControlledFamilySum
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Comparison estimates for a disjoint union
Source: 04-calculus.tex:46–77,675–694,825–1004.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {G : LiftedImplicitGraph S room branch} {R : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b R ι} {B : ControlledPacketTests F b R κ}
  {farA farB : RateThreshold m} {broad N r : ℕ} {radA radB CA CB c : ℝ}
  {marksA : ι → Bool → Fin m → G.Lift} {marksB : κ → Bool → Fin m → G.Lift}
  {termA : ι → Bool → G.Lift} {termB : κ → Bool → G.Lift}
  {smallA smallB : ℝ → VanishingModulus}

/-- A smaller broad radius and larger common bounds preserve service. -/
theorem ComparisonFamilyServed.mono_bounds
    (serve : ComparisonFamilyServed G broad N r A farA marksA termA radA CA c smallA)
    (radius : radB ≤ radA) (bound : CA ≤ CB) (small : ∀ L t, (smallA L).value t ≤ (smallB L).value t) :
    ComparisonFamilyServed G broad N r A farA marksA termA radB CB c smallB := by
  obtain ⟨real, root, ordinary, free, vertical, last, seam⟩ := serve
  refine ⟨?_, ?_, ?_, free, ?_, last, ?_⟩
  · intro i sign t target
    obtain ⟨inside, lift, estimates⟩ := real i sign t target
    exact ⟨inside, lift, fun a order l =>
      ⟨(estimates a order l).1.trans bound,
        fun positive L near => ((estimates a order l).2 positive L near).trans (small L t)⟩⟩
  · intro i sign j z usable upward target
    obtain ⟨rep, equation, jacobian, trial, residual, root, chart, source, tube, linear, real,
      reference, anchor, height, trialBound, residualBound, germ⟩ := root i sign j z usable upward target
    refine ⟨rep, equation, jacobian, trial, residual, root, chart, source, ?_, linear, real,
      reference, anchor, height, trialBound.trans bound, residualBound.trans bound, germ⟩
    exact fun x hx => tube x (hx.trans (mul_le_mul_of_nonneg_right radius (pow_nonneg (abs_nonneg _) _)))
  · intro word hw ord i sign j z usable target rep l
    exact (ordinary word hw ord i sign j z usable target rep l).trans bound
  · intro i sign j z usable upward target rep a order l
    exact (vertical i sign j z usable upward target rep a order l).trans
      (mul_le_mul_of_nonneg_right bound (pow_nonneg (abs_nonneg _) _))
  · intro i sign j z fringe target
    obtain ⟨next, estimates⟩ := seam i sign j z fringe target
    refine ⟨next, fun word hw rep l => ?_⟩
    obtain ⟨mark, log, lift, first, band, terminal⟩ := estimates word hw rep l
    have widen := mul_le_mul_of_nonneg_right bound (Real.exp_nonneg (-c * (Complex.exp log.value).re))
    exact ⟨mark, log, lift, first, fun j rep' => (band j rep').trans widen, fun j => (terminal j).trans widen⟩

/-- Two families served at the same seam rate are served together with
one threshold and one choice of constants. -/
theorem ComparisonFamilyServed.sum (threshold : B.threshold = A.threshold)
    (serveA : ComparisonFamilyServed G broad N r A farA marksA termA radA CA c smallA)
    (serveB : ComparisonFamilyServed G broad N r B farB marksB termB radB CB c smallB) :
    ComparisonFamilyServed G broad N r (sumControlledFamilies A B threshold)
      ⟨farA.comparisons ++ farB.comparisons⟩ (Sum.elim marksA marksB) (Sum.elim termA termB)
      (min radA radB) (max CA CB) c (fun L => addVanishingModuli (smallA L) (smallB L)) := by
  let C := sumControlledFamilies A B threshold
  let far : RateThreshold m := ⟨farA.comparisons ++ farB.comparisons⟩
  have targetA {i : ι} {z : ℂ} (h : ChartTarget S.context.freeDomain C far (.inl i) z) :
      ChartTarget S.context.freeDomain A farA i z :=
    ⟨⟨h.1.1, h.1.2.1, ((RateThreshold.ready_append farA farB).mp h.1.2.2).1⟩, h.2⟩
  have targetB {i : κ} {z : ℂ} (h : ChartTarget S.context.freeDomain C far (.inr i) z) :
      ChartTarget S.context.freeDomain B farB i z :=
    ⟨⟨h.1.1, threshold ▸ h.1.2.1, ((RateThreshold.ready_append farA farB).mp h.1.2.2).2⟩, h.2⟩
  obtain ⟨realA, rootA, ordinaryA, freeA, verticalA, lastA, seamA⟩ :=
    serveA.mono_bounds (min_le_left radA radB) (le_max_left CA CB)
      (smallB := fun L => addVanishingModuli (smallA L) (smallB L))
      (fun L t => le_add_of_nonneg_right ((smallB L).nonnegative t))
  obtain ⟨realB, rootB, ordinaryB, freeB, verticalB, lastB, seamB⟩ :=
    serveB.mono_bounds (min_le_right radA radB) (le_max_right CA CB)
      (smallB := fun L => addVanishingModuli (smallA L) (smallB L))
      (fun L t => le_add_of_nonneg_left ((smallA L).nonnegative t))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign t target
    cases i with
    | inl i => exact realA i sign t (targetA target)
    | inr i => exact realB i sign t (targetB target)
  · intro i sign j z usable upward target
    cases i with
    | inl i => exact rootA i sign j z usable upward (targetA target)
    | inr i => exact rootB i sign j z usable upward (targetB target)
  · intro word hw ord i sign j z usable target
    cases i with
    | inl i => exact ordinaryA word hw ord i sign j z usable (targetA target)
    | inr i => exact ordinaryB word hw ord i sign j z usable (targetB target)
  · intro word hw l first weight η positive
    obtain ⟨H, commonH, decayA⟩ := freeA word hw l first weight η positive
    obtain ⟨J, commonJ, decayB⟩ := freeB word hw l first weight η positive
    refine ⟨⟨H.comparisons ++ J.comparisons⟩, commonH.append (show CommonFar A J from commonJ), ?_⟩
    intro i sign j high z usable target ready
    obtain ⟨h, r⟩ := (RateThreshold.ready_append H J).mp ready
    cases i with
    | inl i => exact decayA i sign j high z usable (targetA target) h
    | inr i => exact decayB i sign j high z usable (targetB target) r
  · intro i sign j z usable upward target
    cases i with
    | inl i => exact verticalA i sign j z usable upward (targetA target)
    | inr i => exact verticalB i sign j z usable upward (targetB target)
  · intro i sign j z top fringe target
    cases i with
    | inl i => exact lastA i sign j z top fringe (targetA target)
    | inr i => exact lastB i sign j z top fringe (targetB target)
  · intro i sign j z fringe target
    cases i with
    | inl i => exact seamA i sign j z fringe (targetA target)
    | inr i => exact seamB i sign j z fringe (targetB target)

/-- Select served members without changing any of the comparison bounds. -/
theorem ComparisonFamilyServed.reindex
    (serve : ComparisonFamilyServed G broad N r A farA marksA termA radA CA c smallA)
    (index : κ → ι) :
    ComparisonFamilyServed G broad N r (A.reindex index) farA
      (fun i => marksA (index i)) (fun i => termA (index i)) radA CA c smallA := by
  obtain ⟨real, root, ordinary, free, vertical, last, seam⟩ := serve
  refine ⟨fun i => real (index i), fun i => root (index i),
    fun word hw ord i => ordinary word hw ord (index i), ?_,
    fun i => vertical (index i), fun i => last (index i), fun i => seam (index i)⟩
  intro word hw l first weight η positive
  obtain ⟨H, common, decay⟩ := free word hw l first weight η positive
  exact ⟨H, common, fun i => decay (index i)⟩

#print axioms ComparisonFamilyServed.sum
#print axioms ComparisonFamilyServed.reindex

end Hilbert16.CleanRoom
