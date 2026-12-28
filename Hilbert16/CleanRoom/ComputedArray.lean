import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.Operations
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
/-! # The finite analytic array of a tuple of current arguments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin s → PacketCore T F n b) (G : ComplexSpace s → ℂ)

theorem ordinaryTuple_analytic : AnalyticAt ℝ (ordinaryTuple Y) b := by
  let embed : Space n → ComplexSpace n := fun x j => (x j : ℂ)
  have incl : AnalyticAt ℝ embed b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)
  refine AnalyticAt.pi fun i => ?_
  let a := (Y i).coefficient true 0
  have ha : AnalyticAt ℝ a.value (embed b) :=
    (a.analytic _ a.contains_germ).restrictScalars
  exact ha.comp incl

variable (admitted : AnalyticAt ℂ G (ordinaryTuple Y b))

include admitted in
theorem operation_jet (w : List (Fin s)) :
    AnalyticAt ℂ (analyticCoordinateJet w G) (ordinaryTuple Y b) := by
  induction w with
  | nil => exact admitted
  | cons i _ ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).analyticAt _).comp ih.fderiv

include admitted in
/-- Each colored word uses a finite derivative evaluated on the
same underlying tuple. No joint convergence of the series is used.
Source: `04-calculus.tex:245–285,636–647`. -/
theorem analytic_coefficient_mem (sign : Bool) (ν : Retest.FlagExponent m) :
    coefficient Y G sign ν ∈ complexAnalyticGermSubring b := by
  rw [coefficient_as_array,arrayAnalyticCoefficient]
  refine (complexAnalyticGermSubring b).sum_mem fun word _ =>
    (complexAnalyticGermSubring b).sum_mem fun color _ => ?_
  unfold arrayAnalyticWeight
  refine (complexAnalyticGermSubring b).mul_mem ?_
    ((complexAnalyticGermSubring b).prod_mem fun j _ => SetLike.coe_mem _)
  have hj : AnalyticAt ℝ (analyticCoordinateJet (List.ofFn color) G) (ordinaryTuple Y b) :=
    (operation_jet Y G admitted _).restrictScalars
  exact ⟨_,rfl,analyticAt_const.mul (hj.comp (ordinaryTuple_analytic Y))⟩

/-- Only sums of strictly positive letters can occur in the
coefficient support. Source: `04-calculus.tex:245–285`. -/
theorem analytic_coefficient_support (sign : Bool) :
    Retest.PrefixLeftFinite (Function.support (coefficient Y G sign)) := by
  let S := fun i => (Y i).tree.array
  let support := arrayIncrementSupport S sign
  have closed := (arrayIncrementSupport_prefix S sign).addSubmonoid_closure (fun _ h => h.1)
  apply closed.mono
  intro ν hν
  rw [Function.mem_support,coefficient_as_array,arrayAnalyticCoefficient] at hν
  obtain ⟨word,hw,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  rw [arrayAnalyticWords,Set.Finite.mem_toFinset] at hw
  rw [← hw.2]
  exact (AddSubmonoid.closure support).list_sum_mem
    (fun a ha => AddSubmonoid.subset_closure (hw.1 a ha))

/-- The positive formal pair computed before selecting the real
and complex rooms of a substituted chart.
Source: `04-calculus.tex:233–236,245–285,623–652`. -/
def computedArray (admitted : AnalyticAt ℂ G (ordinaryTuple Y b)) : PairedArray m n b :=
  fun sign => {
    coeff := fun ν => ⟨coefficient Y G sign ν,analytic_coefficient_mem Y G admitted sign ν⟩
    prefixLeftFinite := (analytic_coefficient_support Y G sign).mono
      (fun _ h zero => h (Subtype.ext zero)) }

theorem computedArray_positive : (computedArray Y G admitted).IsPositive :=
  fun sign ν neg => Subtype.ext (coefficient_negative Y G sign ν neg)

theorem computedArray_zero (sign : Bool) :
    (((computedArray Y G admitted) sign).coeff 0 : Germ (𝓝 b) ℂ) =
      ((fun t => G (ordinaryTuple Y t)) : Germ (𝓝 b) ℂ) :=
  coefficient_zero Y G sign

#print axioms analytic_coefficient_mem
#print axioms analytic_coefficient_support
#print axioms computedArray_positive
#print axioms computedArray_zero

end Hilbert16.CleanRoom.Calculation
