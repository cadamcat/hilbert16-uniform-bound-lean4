import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The limiting tuple on the actual analytic operand packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

theorem zero_representative (Q : RealPacketField Tag G N c) (sign : Bool) :
    (Q.core.coefficient sign 0).value (fun j => (c j : ℂ)) =
      Germ.value ((Q.core.tree.array sign).coeff 0 : Germ (𝓝 c) ℂ) := by
  have eq := congrArg (fun g : Germ (𝓝 c) ℂ => Germ.value g)
    (Q.core.coefficient sign 0).coefficient_germ
  exact eq.trans (congrArg (fun ν =>
    Germ.value ((Q.core.tree.array sign).coeff ν : Germ (𝓝 c) ℂ)) (exponentOfCoordinates_zero M))

namespace RawStack

variable (H : RawStack source Y B)

/-- At the original cofinal anchors, the value of the calculated
expression converges to the actual complex representative at zero.
Source: `04-calculus.tex:197–209,561–586`. -/
theorem tendsto_expression (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome)
    (bounded : PacketFormula.BoundedNear B.point c (H.value f)) (sign : Bool) :
    Tendsto (fun a => (H.value f (B.point a) : ℂ)) atTop
      (𝓝 ((((H.packet f).get ok).core.coefficient sign 0).value (fun j => (c j : ℂ)))) := by
  have result := H.packet_result f (Option.some_get ok).symm
  obtain ⟨L⟩ := H.formula_limit f ok (result.2.2.2 bounded)
  rw [zero_representative]
  apply (limit_at_anchors (P := Y 0) (A := B) result.1 L sign).congr'
  filter_upwards [PacketFormula.result_tail Y B result] with a ha
  exact congrArg Complex.ofReal (result.2.2.1 ha)

/-- Before evaluating the analytic map its computed operands have
a common flag and positive arrays. Both signs of their actual
constant terms give the specified limiting argument, even after
the rooms of individual operands have been reduced.
Source: `04-calculus.tex:197–209,561–586,623–652`. -/
theorem analytic_inputs (fs : Fin s → PacketFormula (d + 1) N M K)
    (ok : ∀ i, (H.packet (fs i)).isSome) (f : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    (adm : Stage.wellFormed Y B (.analytic s f U fs)) :
    let Q := fun i => (H.packet (fs i)).get (ok i)
    Compatible (Y 0).core (fun i => (Q i).core) ∧ (∀ i, (Q i).Positive) ∧
    ∀ sign, (fun i => ((Q i).core.coefficient sign 0).value (fun j => (c j : ℂ))) ∈ U := by
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  obtain ⟨_,_,_,_,bounded,z,inside,lim⟩ := adm
  have result (i) := H.packet_result (fs i) (Option.some_get (ok i)).symm
  refine ⟨fun i => (result i).1,fun i => (result i).2.2.2 (bounded i),?_⟩
  intro sign
  have eq : (fun i => (((H.packet (fs i)).get (ok i)).core.coefficient sign 0).value
      (fun j => (c j : ℂ))) = z := by
    funext i
    exact tendsto_nhds_unique (H.tendsto_expression (fs i) (ok i) (bounded i) sign)
      (tendsto_pi_nhds.mp lim i)
  exact eq.symm ▸ inside

#print axioms tendsto_expression
#print axioms analytic_inputs

end RawStack
end Hilbert16.CleanRoom
