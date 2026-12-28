import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.InverseMatrixLimit
import Hilbert16.CleanRoom.Tools.RegularDerivativeFormulas
import Hilbert16.CleanRoom.Tools.RegularDerivativeLimits
/-! # The nondegenerate limiting matrix of a regular prefix

The actual bounded back map is a left inverse on the completed
ordinary chart. At the matched references its derivative supplies
a common lower norm bound for the full input matrix. The limiting
matrix remains nonsingular. Source: `05-elimination.tex:184–201,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source} (Q : Segment X J U)

/-- The selected ordering for the source columns of the regular
matrix. Both ambient spaces have the same finite dimension. -/
def regularColumnCast {a b : ℕ} (dim : a = b) : Space a →L[ℝ] Space b :=
  coordinateSelector (Fin.cast dim.symm)

/-- The coordinate cast does not change the norm. -/
theorem regularColumnCast_norm {a b : ℕ} (dim : a = b) (v : Space a) :
    ‖regularColumnCast dim v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact norm_le_pi_norm v (Fin.cast dim.symm j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    have read : regularColumnCast dim v (Fin.cast dim j) = v j := by simp [regularColumnCast,coordinateSelector_apply]
    rw [← read]
    exact norm_le_pi_norm _ _

/-- The displayed entries act on a vector by the actual input
derivative, evaluated in the common source ordering. -/
theorem regularDerivativeMatrix_apply (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (x : Space (U.n+U.k)) (hx : x ∈ U.field.core.realDomain) (v : Space (J.n+J.k)) :
    (fun i j => U.history.value (Q.regularDerivativeFormula dim ord i j) x :
      Matrix (Fin (J.n+J.k)) (Fin (J.n+J.k)) ℝ) *ᵥ v = fderiv ℝ Q.atStart x (regularColumnCast dim v) := by
  let f := (fderiv ℝ Q.atStart x).comp (regularColumnCast dim)
  have matrix : (fun i j => U.history.value (Q.regularDerivativeFormula dim ord i j) x) =
      fun i j => f (Pi.single j 1) i := by
    funext i j
    rw [Q.regularDerivativeFormula_eval dim ord read i j x hx]
    have single : regularColumnCast dim (Pi.single j 1) = Pi.single (Fin.cast dim j) 1 := by
      funext a
      change (Pi.single j 1 : Space (J.n+J.k)) (Fin.cast dim.symm a) = (Pi.single (Fin.cast dim j) 1 : Space (U.n+U.k)) a
      by_cases eq : a = Fin.cast dim j
      · subst a
        simp
      · have ne : Fin.cast dim.symm a ≠ j := by intro h; apply eq; simpa using congrArg (Fin.cast dim) h
        simp [Pi.single_eq_of_ne eq,Pi.single_eq_of_ne ne]
    simp [f,single]
  rw [matrix,matrix_mulVec_of_linear]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse norm bound survives at the limiting matrix
of the completed regular calculation. -/
theorem regularDerivativeMatrix_limit (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (M : Matrix (Fin (J.n+J.k)) (Fin (J.n+J.k)) ℝ)
    (lim : ∀ i j, Tendsto (U.history.value (Q.regularDerivativeFormula dim ord i j) ∘ U.anchors.point) atTop (𝓝 (M i j)))
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    (kept : J.AnchorsKept U Q.earlier) (K : ℝ)
    (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧ ‖fderiv ℝ back (J.anchors.point a)‖ ≤ K) :
    M.det ≠ 0 := by
  let A (a : ℕ) : Matrix (Fin (J.n+J.k)) (Fin (J.n+J.k)) ℝ :=
    fun i j => U.history.value (Q.regularDerivativeFormula dim ord i j) (U.anchors.point a)
  apply determinant_limit_ne_zero A lim K
  filter_upwards [kept,(Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop.eventually bound] with a hkeep hb v
  have actual : Q.atStart (U.anchors.point a) = J.anchors.point (J.indexAt U Q.earlier a) := hkeep
  let x := U.anchors.point a
  have backDiff : DifferentiableAt ℝ back (Q.atStart x) := by rw [actual]; exact hb.1
  have backBound : ‖fderiv ℝ back (Q.atStart x)‖ ≤ K := by rw [actual]; exact hb.2
  have diff := (Q.earlier.analytic_input x (U.anchors.admissible a)).differentiableAt
  have eq : back ∘ Q.atStart =ᶠ[𝓝 x] (id : Space (U.n+U.k) → Space (U.n+U.k)) := by
    filter_upwards [U.field.core.realDomain_open.mem_nhds (U.anchors.admissible a)] with y hy
    exact inverse y hy
  have der := backDiff.hasFDerivAt.comp x diff.hasFDerivAt
  change HasFDerivAt (back ∘ Q.atStart) ((fderiv ℝ back (Q.atStart x)).comp (fderiv ℝ Q.atStart x)) x at der
  have derivative := (der.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id x)
  have recover := congrArg (fun f : Space (U.n+U.k) →L[ℝ] Space (U.n+U.k) => f (regularColumnCast dim v)) derivative
  change fderiv ℝ back (Q.atStart x) (fderiv ℝ Q.atStart x (regularColumnCast dim v)) = regularColumnCast dim v at recover
  have mv : A a *ᵥ v = fderiv ℝ Q.atStart x (regularColumnCast dim v) :=
    Q.regularDerivativeMatrix_apply dim ord read x (U.anchors.admissible a) v
  calc ‖v‖ = ‖regularColumnCast dim v‖ := (regularColumnCast_norm dim v).symm
    _ = ‖fderiv ℝ back (Q.atStart x) (A a *ᵥ v)‖ := by rw [mv,recover]
    _ ≤ K * ‖A a *ᵥ v‖ := ((fderiv ℝ back (Q.atStart x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right backBound (norm_nonneg _))

#print axioms regularColumnCast_norm
#print axioms regularDerivativeMatrix_apply
#print axioms regularDerivativeMatrix_limit

end Hilbert16.CleanRoom.Segment
