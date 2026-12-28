import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticComposition
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.PreparedStack
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inverse of a relative Taylor unit

Evaluate the regular inverse at the computed unit. Its real
values are bounded on an ordinary neighborhood and its argument
has limiting germ one. The inverse therefore has constant
coefficient one on each determination.
Source: `04-calculus.tex:197–209,245–285,607–652`,
`05-elimination.tex:295–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Z : Endpoint source}
  {f : PacketFormula (Z.d + 1) Z.n Z.m Z.k}

def PacketFormula.unitInverse (g : PacketFormula d n m k) : PacketFormula d n m k :=
  .analytic 1 (fun t => (t 0)⁻¹) {t | t 0 ≠ 0} (fun _ => g)

theorem PacketFormula.eval_unitInverse (g : PacketFormula d n m k)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) (x : Space (n + k)) :
    g.unitInverse.eval base scale x = (g.eval base scale x)⁻¹ := by
  simp only [unitInverse, eval, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem Correction.admissible_inverse (test : Correction Z (some f)) :
    Stage.wellFormed Z.slots Z.anchors f.unitInverse := by
  obtain ⟨g, same, adm, ok, positive, one⟩ := test
  obtain rfl := eq_of_heq same
  have bounded := Z.history.jet_bounded g ok positive []
  have limit := Z.history.preparedStack.tendsto_expression g ok bounded true
  rw [zero_representative] at limit
  change Tendsto _ _ (𝓝 (Germ.value
    ((((Z.history.packet g).get ok).core.tree.array true).coeff 0 : Germ (𝓝 Z.b) ℂ))) at limit
  rw [one] at limit
  unfold Stage.wellFormed PacketFormula.unitInverse
  rw [PacketFormula.Admissible]
  refine ⟨isOpen_ne_fun (continuous_apply _) continuous_const, ?_, ?_, fun _ => adm,
    fun _ => bounded, fun _ => (1 : ℂ), one_ne_zero, tendsto_pi_nhds.mpr fun _ => ?_⟩
  · intro z hz
    exact ((ContinuousLinearMap.proj 0 : ComplexSpace 1 →L[ℂ] ℂ).analyticAt z).inv hz
  · intro t _ ht
    simp [Complex.inv_im, ht]
  · exact limit

theorem Correction.inverse (calculus : Packages.FormulaPacketClosure source)
    (test : Correction Z (some f)) : Correction Z (some f.unitInverse) := by
  have good := test.admissible_inverse
  obtain ⟨g, eq, _, ok, _, one⟩ := test
  obtain rfl := eq_of_heq eq
  obtain ⟨calcOk, _, _⟩ := (calculus.1 Z).1 _ good
  let W := (Z.history.packet g.unitInverse).get calcOk
  have success : Z.history.preparedStack.packet
      (.analytic 1 (fun t => (t 0)⁻¹) {t | t 0 ≠ 0} (fun _ => g)) = some W :=
    (Option.some_get calcOk).symm
  let Q := (Z.history.packet g).get ok
  have eq : PacketFormula.interpret Z.slots Z.anchors g = some Q := (Option.some_get ok).symm
  obtain ⟨_, step⟩ := PacketFormula.analytic_single_step eq success
  obtain ⟨_,_,_,_,_,_,_,_,_,pos,array⟩ := step
  refine ⟨_, HEq.rfl, good, calcOk, pos, fun side => ?_⟩
  apply Subtype.ext
  refine (array side 0).trans ((Calculation.coefficient_zero _ _ _).trans ?_)
  have before : (fun t : Space Z.n => (Q.core.coefficient true 0).value (fun j => (t j : ℂ))) =ᶠ[𝓝 Z.b]
      fun _ => (1 : ℂ) := by
    apply Germ.coe_eq.mp
    refine (Q.core.coefficient true 0).coefficient_germ.trans ?_
    rw [exponentOfCoordinates_zero]
    have h : (Q.core.tree.array true).coeff 0 = 1 := one _
    rw [h]
    rfl
  change ((fun t : Space Z.n => ((Q.core.coefficient true 0).value
    (fun j => (t j : ℂ)))⁻¹) : Germ (𝓝 Z.b) ℂ) = ((fun _ : Space Z.n => (1 : ℂ)) : Germ (𝓝 Z.b) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [before] with t ht
  rw [ht, inv_one]

#print axioms PacketFormula.eval_unitInverse
#print axioms Correction.admissible_inverse
#print axioms Correction.inverse

end Hilbert16.CleanRoom
