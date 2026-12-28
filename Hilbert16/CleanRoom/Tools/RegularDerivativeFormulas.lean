import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.FormulaThroughAdmission
import Hilbert16.CleanRoom.Tools.InverseMatrixFormula
import Hilbert16.CleanRoom.Tools.RetestedOrdinaryFormulas
/-! # The matrix of a completed regular coordinate map

The old ordinary inputs are represented by their actual stored
readings. Differentiating those readings and using the unchanged
free input rows gives the square derivative matrix, with no new
monomials. Source: `05-elimination.tex:48–58,84–98,184–201,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source} (Q : Segment X J U)

/-- The derivative matrix in the initial independent input order,
with the column reindexed to the completed chart. -/
def regularDerivativeFormula (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (row col : Fin (J.n+J.k)) : U.Expression :=
  Fin.addCases (fun j => PacketFormula.inputDerivative (Fin.cast dim col) (ord j))
    (fun j => .const (if Fin.cast dim col = Fin.natAdd U.n (Fin.cast Q.sameFree j) then 1 else 0)) row

set_option backward.isDefEq.respectTransparency false in
/-- Each matrix entry evaluates to the actual derivative of the
retained initial input map. -/
theorem regularDerivativeFormula_eval (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (read : ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j))
    (row col : Fin (J.n+J.k)) (x : Space (U.n+U.k)) (hx : x ∈ U.field.core.realDomain) :
    U.history.value (Q.regularDerivativeFormula dim ord row col) x =
      fderiv ℝ Q.atStart x (Pi.single (Fin.cast dim col) 1) row := by
  have diff := (Q.earlier.analytic_input x hx).differentiableAt
  induction row using Fin.addCases with
  | left j =>
    simp only [regularDerivativeFormula,Fin.addCases_left]
    change (PacketFormula.inputDerivative (Fin.cast dim col) (ord j)).eval _ _ x = _
    rw [PacketFormula.eval_inputDerivative]
    have eq : U.history.value (ord j) =ᶠ[𝓝 x] fun y => Q.atStart y (Fin.castAdd J.k j) := by
      filter_upwards [U.field.core.realDomain_open.mem_nhds hx] with y hy
      exact read j y hy
    rw [show (ord j).eval _ _ = U.history.value (ord j) from rfl,eq.fderiv_eq]
    let proj : Space (J.n+J.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.castAdd J.k j)
    have der := proj.hasFDerivAt.comp x diff.hasFDerivAt
    change HasFDerivAt (proj ∘ Q.atStart) (proj.comp (fderiv ℝ Q.atStart x)) x at der
    change fderiv ℝ (proj ∘ Q.atStart) x (Pi.single (Fin.cast dim col) 1) = _
    rw [der.fderiv]
    rfl
  | right j =>
    simp only [regularDerivativeFormula,Fin.addCases_right,StageHistory.value,PacketFormula.value,PacketFormula.eval]
    let q := Fin.natAdd U.n (Fin.cast Q.sameFree j)
    let proj : Space (J.n+J.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd J.n j)
    have eq : proj ∘ Q.atStart = fun y => y q := funext fun y => Q.read_added_free y j
    have der := proj.hasFDerivAt.comp x diff.hasFDerivAt
    change HasFDerivAt (proj ∘ Q.atStart) (proj.comp (fderiv ℝ Q.atStart x)) x at der
    rw [eq] at der
    have actual := (hasFDerivAt_apply (𝕜 := ℝ) q x).fderiv
    have identity : proj.comp (fderiv ℝ Q.atStart x) = ContinuousLinearMap.proj q := der.fderiv.symm.trans actual
    have column := congrArg (fun f : Space (U.n+U.k) →L[ℝ] ℝ => f (Pi.single (Fin.cast dim col) 1)) identity
    change fderiv ℝ Q.atStart x (Pi.single (Fin.cast dim col) 1) (Fin.natAdd J.n j) = (Pi.single (Fin.cast dim col) 1 : Space (U.n+U.k)) q at column
    rw [column]
    by_cases h : Fin.cast dim col = q
    · simp [q,h]
    · have h' : q ≠ Fin.cast dim col := Ne.symm h
      simp [q,h,h']

/-- The formula entries are admitted and use only bounded ordinary
readings and their independent derivatives. -/
theorem regularDerivativeFormula_admissible (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (adm : ∀ j, Stage.wellFormed U.slots U.anchors (ord j)) (row col : Fin (J.n+J.k)) :
    Stage.wellFormed U.slots U.anchors (Q.regularDerivativeFormula dim ord row col) := by
  induction row using Fin.addCases with
  | left j =>
    simp only [regularDerivativeFormula,Fin.addCases_left]
    exact (adm j).inputDerivative _
  | right j => simp [regularDerivativeFormula,Stage.wellFormed,PacketFormula.Admissible]

#print axioms regularDerivativeFormula_eval
#print axioms regularDerivativeFormula_admissible

end Hilbert16.CleanRoom.Segment
