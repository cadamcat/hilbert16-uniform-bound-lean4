import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomial
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The polynomial on a common independent product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b}

/-- The actual polynomial calculation on a common room realizes
the signed series and the independent-coordinate identities.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem polynomial_joint (Y : PacketTuple C s) (p : PacketPolynomial s) :
    RootExpression.joint p Y.core (polyOrdinaryTerminalCore Y p) := by
  let op := polyOrdinaryCentralOperation Y p
  refine ⟨op.input_room,op.local_identity,?_,polyOrdinaryTerminalCore_formal Y p,?_⟩
  · intro x hx
    rw [← (polyOrdinaryTerminalCore Y p).realFunction_identity x hx, op.real_identity x hx]
    exact congrArg p.eval (funext fun i =>
      (Y.core i).realFunction_identity x (op.input_room i hx))
  · intro i
    exact ⟨Y.logarithm i,Y.backgroundAtlas i,Y.background i,Y.lift i⟩

/-- Returning to the original inputs uses only the restriction
of their actual real domains. Every central representative,
signed array and lift is unchanged, also off the new room.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem tuple_joint (U : Set (Space n)) (W : Set (Space k))
    (Y : Fin s → PacketCore T F n b) (agree : Compatible C Y)
    (inside : ∀ i, Inside (Y i) U W) (hc : Inside C U W)
    (laws : ∀ i, ComplexDatumLaw (recut (Y i) U W (inside i))) (p : PacketPolynomial s) :
    RootExpression.joint p Y
      (polyOrdinaryTerminalCore (tuple C U W Y agree inside hc laws) p) := by
  obtain ⟨domain,localEq,realEq,formal,frame⟩ :=
    polynomial_joint (tuple C U W Y agree inside hc laws) p
  exact ⟨fun i => (domain i).trans (inside i).2.2.2,localEq,realEq,formal,frame⟩

namespace Calculation.Constant

variable (C : PacketCore T F n b) (r : ℝ)

/-- The nullary polynomial uses no new input or background.
Source: `04-calculus.tex:185–196,223–241,245–264`. -/
def inputs : PacketTuple C 0 where
  core := Fin.elim0
  data := fun i => Fin.elim0 i
  path_supply := fun i => Fin.elim0 i
  backgroundAtlas := fun i => Fin.elim0 i
  background := fun i => Fin.elim0 i
  logarithm := fun i => Fin.elim0 i
  lift := fun i => Fin.elim0 i
  free_domain := fun i => Fin.elim0 i

def maps : ∀ i, LooseEvaluationMap C ((inputs C).core i) := fun i => Fin.elim0 i

def core := polyOrdinaryTerminalCore (inputs C) (.constant r)

theorem identity : RootExpression.joint (.constant r)
    (Fin.elim0 : Fin 0 → PacketCore T F n b) (core C r) :=
  polynomial_joint (inputs C) (.constant r)

theorem value (x : Space (n+k)) (hx : x ∈ (core C r).realDomain) :
    (core C r).realFunction x = (r : ℂ) :=
  (identity C r).2.2.1 x hx

theorem restriction : PacketRestriction C (core C r) :=
  (polyOrdinaryCentralOperation (inputs C) (.constant r)).restriction

#print axioms identity
#print axioms restriction

end Calculation.Constant

#print axioms polynomial_joint
#print axioms tuple_joint

end Hilbert16.CleanRoom
