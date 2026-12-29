import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.WideReads
/-! # The real square read in one room up to each order

An angular law whose estimates keep one room for each bound of the orders, over a served chart with one neighbourhood
for every request, reads its scalar over whole far regions, for each bound of the orders, in one neighbourhood for every
request which keeps the labels and has its orders below the bound. The equations of a square read so give the estimates
of the real square, for each bound of the orders, in one neighbourhood for every order up to the bound; only the bounds
and the far thresholds depend on the order.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,197–241,494–605,663–694`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth CoreSquare
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {C₀ : PacketCore T₀ F n₀ b₀}

variable {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The real square is read, for each bound of the orders, in one neighbourhood for every order up to the bound; the
bounds and the far thresholds depend on the order. Source: `04-calculus.tex:34–77,197–241,540–605,675–687`. -/
def CoreSquare.OneRoomReads (S : CoreSquare P) : Prop :=
  ∀ top : ℕ, ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧ ∀ d ≤ top, ∃ M : ℝ, 0 < M ∧
    ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v)

end Hilbert16.CleanRoom
