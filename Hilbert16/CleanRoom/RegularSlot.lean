import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A regular scalar equation in the last coordinate

The one-by-one Jacobian of the limiting equation acts by the
last partial derivative of its exponent-zero coefficient.
Source: `04-calculus.tex:197–221,675–687`, `05-elimination.tex:710–724`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}

theorem regular_slot (Y : Fin (d+1) → RealPacketField Tag F (n+1) (Fin.append b u))
    (i : Fin (d+1)) {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append b u) = 0)
    (regular : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0) :
    Regular Y (fun _ : Fin 1 => i) := by
  let L : Space (n+1) → Space 1 := fun x _ => g x
  have analytic : AnalyticAt ℝ L (Fin.append b u) := AnalyticAt.pi fun _ => an
  refine ⟨L,analytic,fun _ side => (coeff side).symm,funext fun _ => zero,?_⟩
  let D := fderiv ℝ (fun x => L (Fin.append b x)) u
  let e : Space 1 := Pi.single 0 1
  have nz : D e 0 ≠ 0 := (solved_jacobian_entry analytic 0 0).trans_ne regular
  have repr (x : Space 1) : x = x 0 • e := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [e]
  have read (x : Space 1) : D x 0 = x 0 * D e 0 := by
    conv => lhs; rw [repr x,map_smul]
    rfl
  have inj : Function.Injective D.toLinearMap := by
    intro x y h
    have eq : D x 0 = D y 0 := congrFun h 0
    rw [read x,read y] at eq
    exact (repr x).trans ((congrArg (· • e) (mul_right_cancel₀ nz eq)).trans (repr y).symm)
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

#print axioms regular_slot

end Hilbert16.CleanRoom.Stage
