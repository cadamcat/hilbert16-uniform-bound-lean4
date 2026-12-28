import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real limiting values of a selected square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- All scalar limits represent the same zero coefficient as the
selected limiting square. Their actual real germs therefore agree.
Source: `04-calculus.tex:197–220,561–586,675–687`. -/
theorem squareRealLimit_eventuallyEq (S : RealSquarePacketSystem P)
    (L : ∀ i, OrdinaryPacketLimit (S.field i)) (i : Fin q) :
    (L i).value =ᶠ[𝓝 (Fin.append b root)] fun t => P.limitingEquation t i := by
  have coeff := (L i).zero_coefficient true
  change ((S.tuple.core i).tree.array true).coeff 0 =
    realCoefficientGerm (L i).value (L i).analytic_at at coeff
  rw [S.equations i, ← P.zero_coefficient i true] at coeff
  have germ : ((fun t : Space (n + q) => (P.limitingEquation t i : ℂ)) :
      Germ (𝓝 (Fin.append b root)) ℂ) =
    (fun t : Space (n + q) => ((L i).value t : ℂ)) :=
      congrArg Subtype.val coeff
  filter_upwards [Germ.coe_eq.mp germ] with t ht
  exact (Complex.ofReal_injective ht).symm

/-- At every old state in a common ordinary neighborhood, both limits
and all of their derivative germs are the declared limiting square.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem squareRealLimit_neighborhood (S : RealSquarePacketSystem P)
    (L : ∀ i, OrdinaryPacketLimit (S.field i)) :
    ∃ U : Set (Space (n + q)), IsOpen U ∧ Fin.append b root ∈ U ∧
      ∀ i, Set.EqOn (L i).value (fun t => P.limitingEquation t i) U ∧
        ∀ t ∈ U, ∀ order,
          iteratedFDeriv ℝ order (L i).value t =
            iteratedFDeriv ℝ order (fun t => P.limitingEquation t i) t := by
  obtain ⟨U, inside, openU, base⟩ := _root_.mem_nhds_iff.mp
    (eventually_all.mpr fun i => squareRealLimit_eventuallyEq S L i)
  refine ⟨U, openU, base, fun i => ⟨fun _ ht => inside ht i, ?_⟩⟩
  intro t ht order
  have near : ∀ᶠ w in 𝓝 t, w ∈ U := openU.mem_nhds ht
  have localEq : (L i).value =ᶠ[𝓝 t] fun w => P.limitingEquation w i :=
    near.mono fun _ hw => inside hw i
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ localEq order).eq_of_nhds

#print axioms squareRealLimit_eventuallyEq
#print axioms squareRealLimit_neighborhood

end Hilbert16.CleanRoom
