import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ResidualRows
import Hilbert16.CleanRoom.TargetNormalization
/-! # Differentiating the real scale identities

Free scales are input projections. Exponentiating each dependent
row before differentiation gives its absolute increment as the
scale times the derivative of the triangular row.
Source: `02-flags.tex:25–49,159–188`, `05-elimination.tex:120–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k N : ℕ}

theorem weighted_partial {x : Space N} (c : Space m) (f : Fin m → Space N → ℝ)
    (diff : ∀ i, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (fun y => ∑ i, c i * f i y)
      (∑ i, c i • fderiv ℝ (f i) x) x :=
  HasFDerivAt.fun_sum (A := fun i y => c i * f i y)
    (fun i _ => (diff i).hasFDerivAt.const_mul _)

namespace Target

variable {T : Type} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) {x : Space (n + k)}

def scalePartial (x v : Space (n + k)) : Space m :=
  fun i => fderiv ℝ (fun y => C.realScaleFunction y i) x v

def backgroundPartial (x v : Space (n + k)) : Space m :=
  fun i => fderiv ℝ (fun y => C.realBackgroundFunction y i) x v

theorem independent_partial (hx : x ∈ C.realDomain) (v : Space (n + k)) (j : Fin k) :
    scalePartial C x v (F.freeNode j) = v (Fin.natAdd n j) := by
  have eq : (fun y => C.realScaleFunction y (F.freeNode j)) =ᶠ[𝓝 x]
      fun y => y (Fin.natAdd n j) := by
    filter_upwards [C.realDomain_open.mem_nhds hx] with y hy
    exact independent C y hy j
  unfold scalePartial
  rw [eq.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) _ x).fderiv]
  rfl

theorem dependent_partial (hx : x ∈ C.realDomain) (v : Space (n + k))
    (i : Fin m) (dep : i ∉ range F.freeNode) :
    scalePartial C x v i = C.realScaleFunction x i *
      ((∑ j, F.coefficient i j * scalePartial C x v j) + backgroundPartial C x v i) := by
  let row := fun y => (∑ j, F.coefficient i j * C.realScaleFunction y j) +
    C.realBackgroundFunction y i
  have eq : (fun y => C.realScaleFunction y i) =ᶠ[𝓝 x] fun y => Real.exp (row y) := by
    filter_upwards [C.realDomain_open.mem_nhds hx] with y hy
    unfold row
    rw [← dependent C y hy i dep, Real.exp_log (by rw [C.realScale_identity y hy]; exact Real.exp_pos _)]
  have sum := weighted_partial (F.coefficient i) (fun j y => C.realScaleFunction y j)
    (differentiableAt_pi.mp (C.realScale_analytic x hx).differentiableAt)
  have bg := (differentiableAt_pi.mp (C.realBackground_analytic x hx).differentiableAt i).hasFDerivAt
  have ht := (sum.add bg).exp.congr_of_eventuallyEq eq
  have val : Real.exp (row x) = C.realScaleFunction x i := eq.eq_of_nhds.symm
  unfold scalePartial backgroundPartial
  rw [ht.fderiv]
  simp only [smul_apply, smul_eq_mul, add_apply,
    sum_apply]
  exact congrArg (· * _) val

theorem ordinary_direction (hx : x ∈ C.realDomain) (j : Fin n) :
    FlagDifferential F (C.realScaleFunction x)
      (backgroundPartial C x (Pi.single (Fin.castAdd k j) 1))
      (scalePartial C x (Pi.single (Fin.castAdd k j) 1)) := by
  refine ⟨fun i => ?_, dependent_partial C hx _⟩
  rw [independent_partial C hx]
  exact Pi.single_eq_of_ne (by simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]; omega) _

#print axioms independent_partial
#print axioms dependent_partial
#print axioms ordinary_direction

end Target
end Hilbert16.CleanRoom
