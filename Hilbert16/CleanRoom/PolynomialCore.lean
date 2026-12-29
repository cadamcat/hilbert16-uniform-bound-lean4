import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.CleanRoom.DisplayedMonomial
import Hilbert16.PacketCalculus.PolyPacket
/-! # The polynomial on a common independent product -/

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

end Calculation.Constant

end Hilbert16.CleanRoom
