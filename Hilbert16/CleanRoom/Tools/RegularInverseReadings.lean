import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.BoundedFormulaPullback
import Hilbert16.CleanRoom.Tools.InverseMatrixFormula
import Hilbert16.CleanRoom.Tools.RegularDerivativeFormulas
import Hilbert16.CleanRoom.Tools.RegularDerivativeLimits
import Hilbert16.CleanRoom.Tools.RegularMatrixNonsingular
import Hilbert16.Retest.PrefixSupport
/-! # The inverse formula columns at the completed ordinary chart

The regular derivative matrix has finite limits and its limiting
determinant is nonzero. Its analytic inverse entries are therefore
admitted in the final ordinary coordinates. Their actual derivative
identity holds on a cofinal room of every regime. Source:
`04-calculus.tex:187–209,561–615`, `05-elimination.tex:184–201`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

namespace PacketFormula

variable {d n m k r : ℕ}

/-- The inverse-entry operation adds no negative collected exponent
when its matrix arguments have nonnegative collected exponents. -/
theorem inverseMatrixFormula_exposed_nonnegative (entry : Fin r → Fin r → PacketFormula d n m k)
    (ps : List Instruction)
    (pos : ∀ i j γ, γ ∈ ((entry i j).exposed ps).exponents → 0 ≤ exponentOfCoordinates m γ)
    (row col : Fin r) :
    ∀ γ ∈ ((inverseMatrixFormula entry row col).exposed ps).exponents, 0 ≤ exponentOfCoordinates m γ := by
  intro γ mem
  change γ ∈ (.analytic (r*r) (inverseMatrixEntry row col) (inverseMatrixDomain r)
    (fun s => ((entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2).exposed ps)) : PacketFormula d n m k).exponents at mem
  rw [exponents,List.mem_append] at mem
  rcases mem with outer | inner
  · simp [products] at outer
    rw [outer,exponentOfCoordinates_zero]
  · simp only [innerExponents,List.mem_flatten] at inner
    obtain ⟨l,hl,seen⟩ := inner
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
    exact pos _ _ _ seen

#print axioms inverseMatrixFormula_exposed_nonnegative

end PacketFormula

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source} (Q : Segment X J U)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real inverse differential columns are genuine calculated
formulas, with no negative collected exponent after exposing the
actual names in their matrix arguments. -/
theorem regularInverseReadings (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (back : Space (J.n+J.k) → Space (U.n+U.k))
    (inverse : ∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x)
    (kept : J.AnchorsKept U Q.earlier) (K : ℝ)
    (bound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧ ‖fderiv ℝ back (J.anchors.point a)‖ ≤ K) :
    ∃ inv : Fin (J.n+J.k) → Fin (U.n+U.k) → U.Expression,
      (∀ i j, Stage.wellFormed U.slots U.anchors (inv i j)) ∧
      (∀ i j γ, γ ∈ ((inv i j).exposed U.instructions).exponents → 0 ≤ exponentOfCoordinates U.m γ) ∧
      ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a), ∀ i,
        fderiv ℝ Q.atStart x (fun j => U.history.value (inv i j) x) = Pi.single i 1 := by
  let r := J.n+J.k
  let entry := Q.regularDerivativeFormula dim ord
  have ordAdm (j : Fin J.n) : Stage.wellFormed U.slots U.anchors (ord j) := by
    rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩ <;> rw [eq] <;> trivial
  have adm (i j : Fin r) := Q.regularDerivativeFormula_admissible dim ord ordAdm i j
  have each (i j : Fin r) := Q.regularDerivativeFormula_bounded_limit calculus dim ord form i j
  have bounded (i j : Fin r) := (each i j).1
  choose c limit using fun (i j : Fin r) => (each i j).2
  let M : Matrix (Fin r) (Fin r) ℝ := c
  have nonzero := Q.regularDerivativeMatrix_limit dim ord read M limit back inverse kept K bound
  let z : ComplexSpace (r*r) := fun s => (M (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 : ℂ)
  have matrix : PacketFormula.matrixTuple z = Complex.ofRealHom.mapMatrix M := by
    funext i j
    change (M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 : ℂ) = (M i j : ℂ)
    rw [Equiv.symm_apply_apply]
  have inside : z ∈ PacketFormula.inverseMatrixDomain r := by
    change (PacketFormula.matrixTuple z).det ≠ 0
    rw [matrix,← Complex.ofRealHom.map_det]
    change (M.det : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr nonzero
  let tuple (x : Space (U.n+U.k)) : ComplexSpace (r*r) :=
    fun s => (U.history.value (entry (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) x : ℂ)
  have common (W : PacketRegimeWitness U.field.core) : Tendsto (tuple ∘ W.point) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (U.formula_limit_every_regime calculus _ (adm _ _) (bounded _ _) (limit _ _) W)
  let inv (i : Fin r) (j : Fin (U.n+U.k)) : U.Expression :=
    PacketFormula.inverseMatrixFormula entry (Fin.cast dim.symm j) i
  refine ⟨inv,fun i j => ?_,fun i j => PacketFormula.inverseMatrixFormula_exposed_nonnegative entry U.instructions
    (fun a b => Q.regularDerivativeFormula_exposed_nonnegative dim ord form a b) _ _,fun W => ?_⟩
  · exact PacketFormula.inverseMatrixFormula_admissible entry _ _ adm bounded z inside (common U.anchors)
  · by_cases h : r = 0
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ i => Fin.elim0 (Fin.cast h i)
    let j₀ : Fin r := ⟨0,Nat.pos_of_ne_zero h⟩
    have domainOpen := (PacketFormula.inverseMatrix_analytic j₀ j₀).1
    filter_upwards [(common W).eventually (domainOpen.mem_nhds inside)] with a ha
    have hx := W.admissible a
    have cont : ContinuousAt tuple (W.point a) := by
      apply continuousAt_pi.mpr
      intro j
      let row := (finProdFinEquiv.symm j).1
      let col := (finProdFinEquiv.symm j).2
      let v : Space (U.n+U.k) := Pi.single (Fin.cast dim col) 1
      have core : ContinuousAt (fun x => fderiv ℝ Q.atStart x v row) (W.point a) :=
        (continuous_apply row).continuousAt.comp ((Q.earlier.analytic_input _ hx).fderiv.continuousAt.clm_apply continuousAt_const)
      have eq : (fun x => (U.history.value (entry row col) x : ℂ)) =ᶠ[𝓝 (W.point a)]
          fun x => (fderiv ℝ Q.atStart x v row : ℂ) := by
        filter_upwards [U.field.core.realDomain_open.mem_nhds hx] with x hx'
        exact congrArg Complex.ofReal (Q.regularDerivativeFormula_eval dim ord read row col x hx')
      exact (Complex.continuous_ofReal.continuousAt.comp core).congr eq.symm
    filter_upwards [cont.tendsto.eventually (domainOpen.mem_nhds ha),U.field.core.realDomain_open.mem_nhds hx] with x ha hx i
    let A : Matrix (Fin r) (Fin r) ℝ := fun i j => U.history.value (entry i j) x
    have mat : PacketFormula.matrixTuple (tuple x) = Complex.ofRealHom.mapMatrix A := by
      funext i j
      change (A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 : ℂ) = (A i j : ℂ)
      rw [Equiv.symm_apply_apply]
    have nz : A.det ≠ 0 := by
      change (PacketFormula.matrixTuple (tuple x)).det ≠ 0 at ha
      rw [mat,← Complex.ofRealHom.map_det] at ha
      change (A.det : ℂ) ≠ 0 at ha
      exact Complex.ofReal_ne_zero.mp ha
    let v : Space r := fun j => U.history.value (PacketFormula.inverseMatrixFormula entry j i) x
    have column : A *ᵥ v = Pi.single i 1 :=
      PacketFormula.inverseMatrixFormula_column entry i _ _ x A (fun _ _ => rfl) nz
    rw [show A *ᵥ v = fderiv ℝ Q.atStart x (regularColumnCast dim v) from
      Q.regularDerivativeMatrix_apply dim ord read x hx v] at column
    exact column

#print axioms regularInverseReadings

end Segment
end Hilbert16.CleanRoom
