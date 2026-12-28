import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.ComputedArray
import Hilbert16.CleanRoom.Operations
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Holomorphic representatives of the computed ordinary coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin s → PacketCore T F n b) (G : ComplexSpace s → ℂ)

def complexTuple (z : ComplexSpace n) : ComplexSpace s :=
  fun i => ((Y i).coefficient true 0).value z

/-- The order and color of the independent partials are those
of the word in the finite signed coefficient rule.
Source: `04-calculus.tex:245–285,636–647`. -/
def wordValue (w : List (Retest.FlagExponent m)) (color : Fin w.length → Fin s) :
    ComplexSpace n → ℂ :=
  fun z => (1 / (w.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn color) G (complexTuple Y z)

def holomorphicCoefficient (sign : Bool) (ν : Retest.FlagExponent m) : ComplexSpace n → ℂ :=
  ∑ w ∈ arrayAnalyticWords (fun i => (Y i).tree.array) sign ν,
    ∑ color : Fin w.length → Fin s, wordValue Y G w color *
      ∏ j : Fin w.length, ((Y (color j)).coefficient sign (exponentCoordinates m (w.get j))).value

private def restrictGerm (b : Space n) : (ComplexSpace n → ℂ) →+* Germ (𝓝 b) ℂ :=
  (Germ.coeRingHom (𝓝 b)).comp {
    toFun := fun f t => f (fun i => (t i : ℂ))
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }

/-- Restriction to real ordinary inputs commutes with the finite
sum and every product of coefficients in the formula. -/
theorem holomorphicCoefficient_germ (sign : Bool) (ν : Retest.FlagExponent m) :
    ((fun t : Space n => holomorphicCoefficient Y G sign ν (fun i => (t i : ℂ))) :
      Germ (𝓝 b) ℂ) = coefficient Y G sign ν := by
  change restrictGerm b (holomorphicCoefficient Y G sign ν) = _
  rw [coefficient_as_array,arrayAnalyticCoefficient,holomorphicCoefficient,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro color _
  rw [map_mul,map_prod,arrayAnalyticWeight]
  refine congrArg ((restrictGerm b (wordValue Y G w color)) * ·) ?_
  apply Finset.prod_congr rfl
  intro j _
  let K := Y (color j)
  let a := w.get j
  have eq := (K.coefficient sign (exponentCoordinates m a)).coefficient_germ
  exact eq.trans (congrArg (fun μ => ((K.tree.array sign).coeff μ : Germ (𝓝 b) ℂ))
    (exponentOfCoordinates_coordinates m a))

variable (admitted : AnalyticAt ℂ G (ordinaryTuple Y b))

include admitted in
theorem holomorphicCoefficient_analytic (sign : Bool) (ν : Retest.FlagExponent m) :
    AnalyticAt ℂ (holomorphicCoefficient Y G sign ν) (fun i => (b i : ℂ)) := by
  have tuple : AnalyticAt ℂ (complexTuple Y) (fun i => (b i : ℂ)) :=
    AnalyticAt.pi fun j =>
      ((Y j).coefficient true 0).analytic _ ((Y j).coefficient true 0).contains_germ
  unfold holomorphicCoefficient
  refine Finset.analyticAt_sum _ fun w _ => Finset.analyticAt_sum _ fun color _ => ?_
  apply AnalyticAt.mul
  · have jet : AnalyticAt ℂ (analyticCoordinateJet (List.ofFn color) G)
        (complexTuple Y (fun i => (b i : ℂ))) := operation_jet Y G admitted _
    exact analyticAt_const.mul (jet.comp tuple)
  · apply Finset.analyticAt_prod
    intro j _
    exact ((Y (color j)).coefficient sign (exponentCoordinates m (w.get j))).analytic _
      ((Y (color j)).coefficient sign (exponentCoordinates m (w.get j))).contains_germ

/-- Each coefficient has its own holomorphic room about the
ordinary base point. No common room for infinitely many exponents
is required. Source: `04-calculus.tex:34–42,128–134,623–652`. -/
def ordinaryCoefficient (sign : Bool) (ν : Retest.FlagExponent m) :
    OrdinaryCoefficient n b (((computedArray Y G admitted) sign).coeff ν) :=
  let hol := holomorphicCoefficient_analytic Y G admitted sign ν
  let room := mem_nhds_iff.mp hol.eventually_analyticAt
  ⟨room.choose,room.choose_spec.2.1,room.choose_spec.2.2,holomorphicCoefficient Y G sign ν,
    fun _ inside => room.choose_spec.1 inside,holomorphicCoefficient_germ Y G sign ν⟩

#print axioms holomorphicCoefficient_germ
#print axioms holomorphicCoefficient_analytic
#print axioms ordinaryCoefficient

end Hilbert16.CleanRoom.Calculation
