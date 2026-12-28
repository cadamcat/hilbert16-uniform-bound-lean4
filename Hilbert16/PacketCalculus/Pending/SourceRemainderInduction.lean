import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourceRemainderAdd
import Hilbert16.PacketCalculus.Pending.SourceRemainderConstant
import Hilbert16.PacketCalculus.Pending.SourceRemainderInput
import Hilbert16.PacketCalculus.Pending.SourceRemainderMul
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceRemainders
/-! # Structural induction with the original source preparation fixed -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:245–268,280–313.
Induct on q while retaining A,p,R,Q,hsrc and the original family/bounds.
Use the constant/input constructors directly. In add/mul cases unpack the
two induction witnesses and use the corresponding control constructor.
The invariant already quantifies only actual source occurrences; do not
prepare q separately or assume input membership merely from UsesInput.
-/
/-- Every polynomial expression has a uniform control on its actual source
occurrences in the fixed original preparation.
Source: 04-calculus.tex:245–268,280–313. -/
theorem polySourceRemainderControl_exists
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (q : PacketPolynomial s) :
    Nonempty (PolySourceRemainderControl A p hsrc A_base E_base B_base q) := by
  induction q with
  | constant c =>
      exact polySourceRemainderControl_constant A p hsrc A_base E_base B_base c
  | input e =>
      exact polySourceRemainderControl_input A p hsrc A_base E_base B_base K hG hside e
  | add f g ihf ihg =>
      rcases ihf with ⟨Cf⟩
      rcases ihg with ⟨Cg⟩
      exact polySourceRemainderControl_add A p hsrc A_base E_base B_base f g Cf Cg
  | mul f g ihf ihg =>
      rcases ihf with ⟨Cf⟩
      rcases ihg with ⟨Cg⟩
      exact polySourceRemainderControl_mul A p hsrc A_base E_base B_base K hG hside f g Cf Cg

end Hilbert16.PacketCalculus.SourceAlgebra
