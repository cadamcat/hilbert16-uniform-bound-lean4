import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.CleanRoom.TargetTuple
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The real product of the analytic operation before its packet is formed -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Target

/-- All arguments use one smaller ordinary ball and a common
open free domain. The product is cofinal for each operand and
the context, including targets selected after the product.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
theorem analytic_product (C : PacketCore T F n b) (Y : Fin s → RealPacketField T F n b)
    (U : Set (ComplexSpace s)) (op : IsOpen U)
    (agree : Compatible C (fun i => (Y i).core))
    (laws : ∀ i, ComplexDatumLaw (Y i).core) (pos : ∀ i, (Y i).Positive)
    (atBase : Calculation.ordinaryTuple (fun i => (Y i).core) b ∈ U) :
    ∃ (r : ℝ) (W : Set (Space k)), 0 < r ∧ FreeTails C W ∧
      (∀ i, FreeTails (Y i).core W) ∧
      Inside C (ball b r) W ∧ (∀ i, Inside (Y i).core (ball b r) W) ∧
      productSet (ball b r) W ⊆ region C Y U := by
  obtain ⟨r,hr,test⟩ := analytic_box C Y U op agree laws pos atBase
  obtain ⟨W,openW,tail,domain⟩ :=
    open_product (C := C) _ (region_open C Y U op) hr (@test)
  have small := half_pos hr
  refine ⟨r/2,W,small,tail,?_,⟨isOpen_ball,mem_ball_self small,openW,
    fun _ hx => (domain hx).1⟩,
    fun i => ⟨isOpen_ball,mem_ball_self small,openW,fun _ hx => (domain hx).2.1 i⟩,domain⟩
  intro i R A
  exact tail (PacketTargets.ofRestriction (agree i) R.refines_refl A)

#print axioms analytic_product

end Target

namespace RawStack

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

include adm in
/-- The arithmetic output is real and is the specified analytic
composition throughout the selected product. Its free inputs
retain a tail of every target of every later request.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
theorem analytic_input_room :
    let Q := fun i => (H.packet (fs i)).get (ok i)
    ∃ (r : ℝ) (W : Set (Space K)), 0 < r ∧
      Target.FreeTails (Y 0).core W ∧ (∀ i, Target.FreeTails (Q i).core W) ∧
      Inside (Y 0).core (ball c r) W ∧ (∀ i, Inside (Q i).core (ball c r) W) ∧
      ∀ x ∈ productSet (ball c r) W,
        let values := fun i => (Q i).core.realFunction x
        values ∈ U ∧ (H.value (.analytic s f U fs) x : ℂ) = f values := by
  intro Q
  obtain ⟨agree,pos,atBase⟩ := H.analytic_inputs fs ok f U adm
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  obtain ⟨op,_,real,_⟩ := adm
  have result (i) := H.packet_result (fs i) (Option.some_get (ok i)).symm
  obtain ⟨r,W,hr,tail,inputs,base,cuts,all⟩ := Target.analytic_product (Y 0).core Q U
    op agree (fun i => (result i).complex) pos (atBase true)
  refine ⟨r,W,hr,tail,inputs,base,cuts,?_⟩
  intro x hx values
  have inside : values ∈ U := (all hx).2.2
  have eq : values = fun i => (H.value (fs i) x : ℂ) := by
    funext i
    have mem := (all hx).2.1 i
    change (Q i).core.realFunction x = _
    rw [← (Q i).core.realFunction_identity x mem,(Q i).actual x mem]
    exact congrArg Complex.ofReal ((result i).2.2.1 mem)
  refine ⟨inside,?_⟩
  change ((f (fun i => (H.value (fs i) x : ℂ))).re : ℂ) = f values
  rw [← eq]
  exact Complex.ext rfl ((Complex.ofReal_im _).trans
    (real values inside (fun i => by rw [eq]; exact Complex.ofReal_im _)).symm)

#print axioms analytic_input_room

end RawStack
end Hilbert16.CleanRoom
