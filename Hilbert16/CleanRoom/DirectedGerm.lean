import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.ExactDirection
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real leading germ after changing direction

Read the two actual coefficient arrays through the ordinary
pullback. The last coordinate then measures the chosen diagonal
derivative of their common germ.
Source: `04-calculus.tex:197–205,233–241`, `05-elimination.tex:691–724`. -/

set_option autoImplicit false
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

theorem Move.ordinary_germs (M : Move b c) (ok : (M.calculate Y).isSome)
    (i : Fin (d+1)) :
    Stage.ordinaryGerms M.ordinary (Y i).core.tree.array (M.slots Y ok i).core.tree.array :=
  (((M.calculate Y).get ok).property.2 i).2.2.2.2.2.2.2.2.2.1

theorem Move.affine_germ {g : Space n → ℝ} (an : AnalyticAt ℝ g b) (i : Fin (d+1))
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (L : Space n ≃L[ℝ] Space n) (ok : ((Move.affine b 0 L).calculate Y).isSome) :
    ∃ hg : AnalyticAt ℝ (g ∘ affineOrdinaryMap b 0 L) 0, ∀ sign,
      ((((Move.affine b 0 L).slots Y ok i).core.tree.array sign).coeff 0) =
        realCoefficientGerm (g ∘ affineOrdinaryMap b 0 L) hg := by
  have analytic := affineOrdinaryMap_analytic b 0 L 0
  have base := affineOrdinaryMap_base b 0 L
  have hg : AnalyticAt ℝ (g ∘ affineOrdinaryMap b 0 L) 0 := by
    apply AnalyticAt.comp _ analytic
    rwa [base]
  have tends := analytic.continuousAt.tendsto
  rw [base] at tends
  exact ⟨hg, ((Move.affine b 0 L).ordinary_germs ok i).real an coeff tends hg⟩

#print axioms Stage.ordinaryGerms.real
#print axioms Move.ordinary_germs
#print axioms Move.affine_germ

end Hilbert16.CleanRoom
