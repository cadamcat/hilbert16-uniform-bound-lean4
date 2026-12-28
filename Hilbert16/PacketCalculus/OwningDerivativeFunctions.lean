import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Actual owning-band logarithmic derivative symbols

The symbol is the negative independent derivative of the current scale at
its own band. Every formula and evaluation uses that same smooth function.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {i : Fin m}

/-- The actual value of D log W_i = -D Z_{i,i}, in independent inputs.
Source: 04-calculus.tex:356–390. -/
def owningDerivativeValue (room : CurrentRoom C sign i)
    (slot : ComplexDerivativeSlot (n + k)) (x : ComplexSpace (n + k)) : ℂ :=
  -complexIndependentJet [slot] (room.scaleValue i) x

theorem owningDerivative_smooth (room : CurrentRoom C sign i)
    (slot : ComplexDerivativeSlot (n + k)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (owningDerivativeValue room slot) room.domain :=
  (independentJet_smooth room.domain_open (room.scale_smooth i) [slot]).neg

theorem owningDerivative_overlap (room other : CurrentRoom C sign i)
    (htag : room.lift = other.lift) (slot : ComplexDerivativeSlot (n + k)) :
    Set.EqOn (owningDerivativeValue room slot) (owningDerivativeValue other slot)
      (room.domain ∩ other.domain) := by
  intro x hx
  exact congrArg Neg.neg
    (independentJet_overlap (bandScale C sign i i) room other htag [slot] hx)

/-- A fixed smooth lifted symbol at its own band, with the original
current rooms and lift tags. It has no artificial holomorphic root. -/
def owningDerivativeFunction (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : LiftedFunction Tag (n + k) where
  Representative := CurrentRoom C sign i
  tag := CurrentRoom.lift
  domain := CurrentRoom.domain
  domain_open := CurrentRoom.domain_open
  value := fun room => owningDerivativeValue room slot
  smooth := fun room => owningDerivative_smooth room slot
  overlap := fun room other h => owningDerivative_overlap room other h slot

theorem owningDerivative_formula (room : CurrentRoom C sign i)
    (slot : ComplexDerivativeSlot (n + k)) :
    (owningSymbolFormula C sign i slot).eval room.atomValues =
      owningDerivativeValue room slot := by
  funext x
  simp [owningSymbolFormula, PacketFormula.eval, CurrentRoom.atomValues,
    owningDerivativeValue]
  rfl

/-- The full independent local formula holds on every actual symbol room. -/
theorem owningDerivative_local_formula (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) :
    LocalPacketFormula C (owningDerivativeFunction C sign i slot)
      (owningSymbolFormula C sign i slot) where
  local_formula := by
    intro room x hx
    refine ⟨room.domain, room.atomValues, room.domain_open, hx, Subset.rfl, ?_, ?_, ?_⟩
    · intro a ha
      have ha' : a = PacketAtom.logarithm sign i i := by
        simpa [owningSymbolFormula, PacketFormula.atoms] using ha
      subst a
      refine ⟨room.logarithm i, room.logarithm_lift i,
        fun y hy => ((room.mem_domain y).mp hy).1 i, ?_⟩
      intro y _
      simp [CurrentRoom.atomValues, PacketAtom.function]
    · intro y _
      simp [owningSymbolFormula, PacketFormula.RegularAt]
    · intro y _
      exact (congrFun (owningDerivative_formula room slot) y).symm

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- All original owning-band points retain actual symbol coverage. -/
theorem owningDerivative_local_coverage (E : PacketEvaluation C T) (sign : Bool)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    ∀ z ∈ (T.geometry.room sign i).domain,
      ∃ (W : Set ℂ) (r : (owningDerivativeFunction C sign i slot).Representative),
        IsOpen W ∧ z ∈ W ∧ (owningDerivativeFunction C sign i slot).tag r = E.lift sign i ∧
          ∀ w ∈ W ∩ (T.geometry.room sign i).domain,
            T.input w ∈ (owningDerivativeFunction C sign i slot).domain r :=
  bandScale_local_coverage E sign i i

def owningDerivativeEvaluation (E : PacketEvaluation C T) (sign : Bool)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    LiftedEvaluation (owningDerivativeFunction C sign i slot)
      (T.geometry.room sign i).domain T.input :=
  evaluationOfLocalCoverage _ _ _ (E.lift sign i)
    (owningDerivative_local_coverage E sign i slot)

/-- Every ambient jet realizes the exact owning-band formula, on the
entire original band. Source: 04-calculus.tex:95–109,356–402. -/
def owningDerivativeFormulaEvaluation (E : PacketEvaluation C T) (sign : Bool)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    FormulaEvaluation E (owningSymbolFormula C sign i slot)
      (T.geometry.room sign i).domain where
  atom_domains := by
    intro a ha
    have ha' : a = PacketAtom.logarithm sign i i := by
      simpa [owningSymbolFormula, PacketFormula.atoms] using ha
    subst a
    exact Subset.rfl
  jet := (owningDerivativeEvaluation E sign i slot).jet
  local_formula := by
    intro z hz
    obtain ⟨W, room, _, hWz, htag, hcoverage⟩ :=
      owningDerivative_local_coverage E sign i slot z hz
    have hroom : T.input z ∈ room.domain := hcoverage z ⟨hWz, hz⟩
    refine ⟨room.domain, room.atomValues, room.domain_open, hroom, ?_, ?_, ?_⟩
    · intro a ha
      have ha' : a = PacketAtom.logarithm sign i i := by
        simpa [owningSymbolFormula, PacketFormula.atoms] using ha
      subst a
      refine ⟨room.logarithm i,
        (room.logarithm_lift i).trans (htag.trans (E.logarithm_lift sign i i).symm),
        fun y hy => ((room.mem_domain y).mp hy).1 i, ?_⟩
      intro y _
      simp [CurrentRoom.atomValues, PacketAtom.function]
    · intro y _
      simp [owningSymbolFormula, PacketFormula.RegularAt]
    · intro word
      rw [owningDerivative_formula room slot]
      exact evaluation_jet_at_representative (owningDerivativeEvaluation E sign i slot) hz
        ⟨room, hroom, htag⟩ word

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.owningDerivative_smooth
#print axioms Hilbert16.PacketCalculus.owningDerivative_overlap
#print axioms Hilbert16.PacketCalculus.owningDerivativeFunction
#print axioms Hilbert16.PacketCalculus.owningDerivative_formula
#print axioms Hilbert16.PacketCalculus.owningDerivative_local_formula
#print axioms Hilbert16.PacketCalculus.owningDerivative_local_coverage
#print axioms Hilbert16.PacketCalculus.owningDerivativeEvaluation
#print axioms Hilbert16.PacketCalculus.owningDerivativeFormulaEvaluation
