import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
/-! # Vanishing defects of actual holomorphic coordinate sources -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A genuinely holomorphic path source has zero real anti-CR defect. -/
theorem analyticPathSourceDefect_zero {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have realDerivative := analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [realDerivative.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

/-- Exact original source formulas transfer a path defect on an open actual
source neighborhood. No differentiated numerical error is used.
Source: 04-calculus.tex:95–127. -/
theorem LiftedEvaluation.pathDefectOfActualSource {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (f : ComplexSpace d → ℂ)
    (actual : ∀ r x, x ∈ g.domain r → g.value r x = f x)
    (U : Set ℂ) (openU : IsOpen U) (within : U ⊆ D) {z : ℂ} (hz : z ∈ U)
    (word : List (ComplexDerivativeSlot d))
    (analytic : AnalyticAt ℂ (fun w => complexIndependentJet word f (input w)) z) :
    liftedDefect E word .path z = 0 := by
  have heq : E.jet word =ᶠ[𝓝 z] (fun w => complexIndependentJet word f (input w)) := by
    filter_upwards [openU.mem_nhds hz] with w hw
    exact E.originalSourceJets f actual (within hw) word
  have derivative : fderiv ℝ (E.jet word) z =
      fderiv ℝ (fun w => complexIndependentJet word f (input w)) z := heq.fderiv_eq
  change fderiv ℝ (E.jet word) z Complex.I - Complex.I * fderiv ℝ (E.jet word) z 1 = 0
  rw [derivative]
  exact analyticPathSourceDefect_zero analytic

/-- Every independent derivative of a coordinate has zero independent
anti-CR defect, including the original coordinate. -/
theorem coordinate_independent_defect_zero {d : ℕ} (i₀ : Fin d)
    (word : List (ComplexDerivativeSlot d)) (j : Fin d) (x : ComplexSpace d) :
    inputDefect j (complexIndependentJet word (fun y : ComplexSpace d => y i₀)) x = 0 := by
  by_cases empty : word = []
  · subst word
    let L := (ContinuousLinearMap.proj i₀ : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
    change fderiv ℝ L x (Pi.single j Complex.I) - Complex.I * fderiv ℝ L x (Pi.single j 1) = 0
    rw [L.fderiv]
    change (Pi.single j Complex.I : ComplexSpace d) i₀ -
      Complex.I * (Pi.single j (1 : ℂ) : ComplexSpace d) i₀ = 0
    classical
    by_cases h : j = i₀
    · subst i₀
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · obtain ⟨v, hv, _⟩ := coordinate_nonempty_jet i₀ word empty
    unfold inputDefect
    rw [hv]
    simp [complexIndependentJet, fderiv_const_apply]

/-- Original coordinate evaluations have zero source defects in every
independent or path direction on their actual holomorphic input region.
Source: 04-calculus.tex:95–127. -/
theorem LiftedEvaluation.coordinateSourceDefect_zero {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (i₀ : Fin d)
    (actual : ∀ r x, x ∈ g.domain r → g.value r x = x i₀)
    (U : Set ℂ) (openU : IsOpen U) (within : U ⊆ D) {z : ℂ} (hz : z ∈ U)
    (analytic : AnalyticAt ℂ (fun w => input w i₀) z)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect E word direction z = 0 := by
  cases direction with
  | independent j =>
    change E.jet ((j, true) :: word) z - Complex.I * E.jet ((j, false) :: word) z = 0
    rw [E.originalSourceJets _ actual (within hz), E.originalSourceJets _ actual (within hz)]
    exact coordinate_independent_defect_zero i₀ word j (input z)
  | path =>
    apply E.pathDefectOfActualSource (fun x => x i₀) actual U openU within hz word
    by_cases empty : word = []
    · simpa only [empty, complexIndependentJet] using analytic
    · obtain ⟨v, hv, _⟩ := coordinate_nonempty_jet i₀ word empty
      simpa only [hv] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v) z)

/-- Actual zero source functions have no independent or path defect at any
order on an open actual source region. -/
theorem LiftedEvaluation.zeroSourceDefect_zero {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input)
    (actual : ∀ r x, x ∈ g.domain r → g.value r x = 0)
    (U : Set ℂ) (openU : IsOpen U) (within : U ⊆ D) {z : ℂ} (hz : z ∈ U)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect E word direction z = 0 := by
  cases direction with
  | independent j =>
    change E.jet ((j, true) :: word) z - Complex.I * E.jet ((j, false) :: word) z = 0
    rw [E.originalSourceJets (0 : ComplexSpace d → ℂ) actual (within hz),
      E.originalSourceJets (0 : ComplexSpace d → ℂ) actual (within hz)]
    simp only [complexIndependentJet_zero, Pi.zero_apply, mul_zero, sub_self]
  | path =>
    apply E.pathDefectOfActualSource (0 : ComplexSpace d → ℂ) actual U openU within hz word
    simpa only [complexIndependentJet_zero, Pi.zero_apply] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)

/-- A source defect proved zero has the actual empty source decomposition.
All supported-term conditions are then vacuous, without adding a source
term or a numerical approximation. Source: 03-separation.tex:174–205. -/
def sourceDecompositionOfZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (domain : (T.geometry.room sign j).domain ⊆ a.domain E)
    (zero : ∀ z ∈ (T.geometry.room sign j).domain, liftedDefect (a.evaluation E) word direction z = 0) :
    SourceDecomposition E sign j a word direction H where
  count := 0
  source := Fin.elim0
  atom_domain := fun _ hz => domain hz.1.1.1
  exact_sum := by intro z hz; simpa using zero z hz.1.1.1
  root_count := fun _ => rfl

#print axioms analyticPathSourceDefect_zero
#print axioms LiftedEvaluation.pathDefectOfActualSource
#print axioms coordinate_independent_defect_zero
#print axioms LiftedEvaluation.coordinateSourceDefect_zero
#print axioms LiftedEvaluation.zeroSourceDefect_zero
#print axioms sourceDecompositionOfZero

end Hilbert16.Blueprint
