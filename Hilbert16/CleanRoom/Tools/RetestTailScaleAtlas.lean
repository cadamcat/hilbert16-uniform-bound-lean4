import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Scalar multiplication of actual independent tail atlases -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem fderiv_const_complex_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (f : E → ℂ) (x : E) :
    fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := by
  change fderiv ℝ (c • f) x = _
  rw [← fderivWithin_univ, fderivWithin_const_smul_field c uniqueDiffWithinAt_univ, fderivWithin_univ]

/-- Every independent jet commutes with a fixed complex multiplier. -/
theorem independentJet_constScale (c : ℂ) (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun x => c * f x) = fun x => c * complexIndependentJet word f x := by
  induction word with
  | nil => rfl
  | cons s word ih =>
    funext x
    simp only [complexIndependentJet,ih,fderiv_const_complex_mul,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- Preserve the actual representative type and domain under a scalar
multiplication of the independent function. -/
def LiftedFunction.constScale (f : LiftedFunction Tag d) (c : ℂ) : LiftedFunction Tag d where
  Representative := f.Representative
  tag := f.tag
  domain := f.domain
  domain_open := f.domain_open
  value := fun r x => c * f.value r x
  smooth := fun r => contDiffOn_const.mul (f.smooth r)
  overlap := fun r s same x hx => congrArg (c * ·) (f.overlap r s same hx)

/-- Actual path evaluations retain every independent scaled jet on the
same original open domain. -/
def LiftedEvaluation.constScale {f : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation f D input) (c : ℂ) : LiftedEvaluation (f.constScale c) D input where
  lift := V.lift
  jet := fun word z => c * V.jet word z
  locally_represented := by
    intro z hz
    obtain ⟨W,r,hW,hzW,tag,localRep⟩ := V.locally_represented z hz
    refine ⟨W,r,hW,hzW,tag,fun w hw => ⟨(localRep w hw).1,fun word => ?_⟩⟩
    change c * V.jet word w = complexIndependentJet word (fun x => c * f.value r x) (input w)
    rw [independentJet_constScale,(localRep w hw).2 word]

/-- The supported defect is multiplied by the same scalar, including
the path-direction derivative. -/
theorem liftedDefect_constScale {f : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation f D input) (c : ℂ) (word : List (ComplexDerivativeSlot d))
    (direction : DefectDirection d) (z : ℂ) :
    liftedDefect (V.constScale c) word direction z = c * liftedDefect V word direction z := by
  cases direction with
  | independent j =>
    simp only [liftedDefect,LiftedEvaluation.constScale]
    ring
  | path =>
    simp only [liftedDefect,LiftedEvaluation.constScale,fderiv_const_complex_mul,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- Keep the actual ordinary analytic room while multiplying its germ and
its representative by the same scalar. -/
def OrdinaryCoefficient.constScale {g : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b g)
    (c : ℂ) : OrdinaryCoefficient n b (tailScalarGerm b c * g) where
  domain := A.domain
  domain_open := A.domain_open
  contains_germ := A.contains_germ
  value := fun x => c * A.value x
  analytic := fun x hx => analyticAt_const.mul (A.analytic x hx)
  coefficient_germ := by
    change ((fun t : Space n => c) : Germ (𝓝 b) ℂ) *
      ((fun t : Space n => A.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
    rw [A.coefficient_germ]
    rfl

/-- Scaling keeps the chosen syntactic child sets and multiplies every
terminal germ. The support may only decrease. -/
def PacketTree.constScale (T : PacketTree m n b) (c : ℂ) : PacketTree m n b where
  children := T.children
  children_left_finite := T.children_left_finite
  array := fun sign =>
    { coeff := fun e => tailScalarGerm b c * (T.array sign).coeff e
      prefixLeftFinite := (T.array sign).prefixLeftFinite.mono (by
        intro e he
        change tailScalarGerm b c * (T.array sign).coeff e ≠ 0 at he
        exact fun eq => he (by rw [eq,mul_zero])) }
  absent_leaf := by
    intro sign ν j absent
    change tailScalarGerm b c * (T.array sign).coeff (exponentOfCoordinates m ν) = 0
    rw [T.absent_leaf sign ν j absent,mul_zero]

/-- Multiply each actual raw and terminal coefficient, retaining the
same original determination domains and finite child sets. -/
def LaterTailAtlas.constScale {start : Fin (m+1)} (V : LaterTailAtlas Tag F n b start)
    (c : ℂ) : LaterTailAtlas Tag F n b start where
  tree := V.tree.constScale c
  raw := fun sign α => (V.raw sign α).constScale c
  raw_independent := by
    intro sign α htail r x y hx hy ordinary free
    exact congrArg (c * ·) (V.raw_independent sign α htail r x y hx hy ordinary free)
  earlier_zero := by
    intro sign ν hn j hj
    exact V.earlier_zero sign ν (fun eq => hn (by change tailScalarGerm b c * (V.tree.array sign).coeff ν = 0; rw [eq,mul_zero])) j hj
  coefficient := fun sign ν => (V.coefficient sign ν).constScale c
  terminal_identity := by
    intro sign ν r x htail hx ho
    exact congrArg (c * ·) (V.terminal_identity sign ν r x htail hx ho)
  absent_raw := by
    intro sign j α a htail absent r x hx
    change c * (V.raw sign (PacketLabel.child j α a)).value r x = 0
    rw [V.absent_raw sign j α a htail absent r x hx,mul_zero]

/-- All path coverage clauses remain those of the original tail. -/
def LaterTailEvaluation.constScale {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {U : PacketTest F n b R}
    {E : PacketEvaluation C U} (L : LaterTailEvaluation V E) (c : ℂ) :
    LaterTailEvaluation (V.constScale c) E where
  domain := L.domain
  domain_open := L.domain_open
  raw := fun sign α => (L.raw sign α).constScale c
  lift := L.lift
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  requested := L.requested
  domain_uses := L.domain_uses

#print axioms independentJet_constScale
#print axioms liftedDefect_constScale
#print axioms LaterTailAtlas.constScale
#print axioms LaterTailEvaluation.constScale

end Hilbert16.Blueprint
