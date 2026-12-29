import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.ZeroDimensional
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.FreeInputs
/-! # The real leading germ after changing direction

Read the two actual coefficient arrays through the ordinary
pullback. The last coordinate then measures the chosen diagonal
derivative of their common germ.
Source: `04-calculus.tex:197–205,233–241`, `05-elimination.tex:691–724`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag F n b}

/-- Evaluation of an ordinary real coefficient after changing
the independent inputs. Its representative can be chosen locally. -/
theorem Stage.ordinaryGerms.real {φ : Space l → Space n} {A : PairedArray m n b}
    {Z : PairedArray m l c} (pull : Stage.ordinaryGerms φ A Z)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, (A sign).coeff 0 = realCoefficientGerm g an)
    (tends : Tendsto φ (𝓝 c) (𝓝 b)) (composed : AnalyticAt ℝ (g ∘ φ) c) (sign : Bool) :
    (Z sign).coeff 0 = realCoefficientGerm (g ∘ φ) composed := by
  apply Subtype.ext
  have eq := pull sign 0
  let f : Germ (𝓝 b) ℂ := (A sign).coeff 0
  have out : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 b) ℂ) =
      ((fun y => (g y : ℂ)) : Germ (𝓝 b) ℂ) :=
    (Quotient.out_eq f).trans (congrArg Subtype.val (coeff sign))
  exact eq.trans (Germ.coe_eq.mpr (tends.eventually (Germ.coe_eq.mp out)))

end Hilbert16.CleanRoom
