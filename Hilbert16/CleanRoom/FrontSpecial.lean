import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Limiting inputs of unit inverses and affine log remainders

A relative Taylor correction has constant coefficient one,
including when read immediately before a regular operation.
The padded log remainder uses the whole new ordinary tuple.
Both argument lists are fixed by the base of the current stage.
Source: `05-elimination.tex:103–115,283–308,408–423,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

def AnalyticProfile.unit (b : Space n) : AnalyticProfile :=
  ⟨n, b, 1, fun _ _ => 1⟩

/-- The limiting germs of a list of ordinary inputs, in their order. -/
def AnalyticProfile.coordinates (b : Space n) (s : Finset (Fin n)) : AnalyticProfile :=
  ⟨n, b, s.card, fun j _ => realCoefficientGerm (fun x : Space n => x (s.orderEmbOfFin rfl j))
    ((ContinuousLinearMap.proj (s.orderEmbOfFin rfl j) : Space n →L[ℝ] ℝ).analyticAt b)⟩

theorem AnalyticSite.profile_values {fs : Fin s → E.Expression}
    (G : ComplexSpace s → ℂ) (O : Set (ComplexSpace s))
    (ok : ∀ i, (E.history.packet (fs i)).isSome) :
    (AnalyticSite.mk E ⟨s, G, O, fs⟩).profile = some
      ⟨E.n, E.b, s, fun i side => (((E.history.packet (fs i)).get (ok i)).core.tree.array side).coeff 0⟩ := by
  simp only [AnalyticSite.profile, PacketFormula.collect, dite_eq_left ok, Option.map_some]

theorem Correction.unit_profile {f : E.Expression} (cost : Correction E (some f))
    (G : ComplexSpace 1 → ℂ) (O : Set (ComplexSpace 1)) :
    (AnalyticSite.mk E ⟨1, G, O, fun _ => f⟩).profile = some (AnalyticProfile.unit E.b) := by
  obtain ⟨g, same, _, ok, _, one⟩ := cost
  have eq : g = f := eq_of_heq same
  subst f
  rw [AnalyticSite.profile_values (fs := fun _ => g) G O (fun _ => ok)]
  exact congrArg (fun z => some (AnalyticProfile.mk E.n E.b 1 z))
    (funext fun _ => funext one)

theorem Endpoint.coordinate_profile (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (s : Finset (Fin E.n)) (G : ComplexSpace s.card → ℂ) (O : Set (ComplexSpace s.card)) :
    (AnalyticSite.mk E ⟨s.card, G, O, fun j => .ordinary (s.orderEmbOfFin rfl j)⟩).profile =
      some (AnalyticProfile.coordinates E.b s) := by
  have ok (i : Fin E.n) : (E.history.packet (.ordinary i)).isSome :=
    ((calculus.1 E).1 (.ordinary i) trivial).choose
  rw [AnalyticSite.profile_values (fs := fun j => .ordinary (s.orderEmbOfFin rfl j)) G O (fun j => ok _)]
  refine congrArg (fun z => some (AnalyticProfile.mk E.n E.b s.card z)) (funext fun j => ?_)
  let i := s.orderEmbOfFin rfl j
  exact funext (PacketFormula.ordinary_coefficients E.slots E.anchors i
    (Option.some_get (ok i)).symm).1

#print axioms AnalyticSite.profile_values
#print axioms Correction.unit_profile
#print axioms Endpoint.coordinate_profile

end Hilbert16.CleanRoom
