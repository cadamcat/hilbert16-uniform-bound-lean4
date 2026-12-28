import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Letter systems for short logarithmic letters

A short letter (zero kernel, bounded clock length) gets its finite expression
system from the literal chart presentation: the graph is the pulled-back
product of the two endpoint charts, staged with four logarithmic ties (kind
`some 1`, giving the log clock/state values) and one output tie (kind
`none`, giving the normalized displacement with the substituted big-room
transfer). The transfer equation is trivial (zero kernel); all margins are
chart margins plus rate and substituted ball pairs.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
variable (Lmax : ℝ)

/-- The atlas from the presentation. -/
abbrev shortAtlas : LogChartAtlas P' := litAtlas L0 hu

/-- System parameter dimension. -/
abbrev shortPDim : ℕ := logParamCount (shortAtlas L0 hu) (k := k) (r := r)

/-- Auxiliary dimension: chart aux plus four log ties plus output. -/
abbrev shortADim : ℕ :=
  ((L0.aux i + L0.aux j) + 5)

/-- The call family: none (zero kernel, everything call-free). -/
abbrev shortNoCalls (D : ℕ) : Fin 0 → PrimitiveCall D := noCalls D

section Indices

/-- Chart-left aux index in the system. -/
def cLIdx (c : Fin (L0.aux i)) :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
    (Fin.natAdd 4 (Fin.castAdd (4 + 1) (Fin.castAdd (L0.aux j) c)))

/-- Chart-right aux index in the system. -/
def cRIdx (c : Fin (L0.aux j)) :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
    (Fin.natAdd 4 (Fin.castAdd (4 + 1) (Fin.natAdd (L0.aux i) c)))

/-- Log-tie index in the system. -/
def tieIdx (t : Fin 4) :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
    (Fin.natAdd 4 (Fin.natAdd (L0.aux i + L0.aux j) (Fin.castAdd 1 t)))

/-- Output-tie index in the system. -/
def outIdx :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.natAdd (shortPDim L0 hu (k := k) (r := r))
    (Fin.natAdd 4 (Fin.natAdd (L0.aux i + L0.aux j) (Fin.natAdd 4 (0 : Fin 1))))

/-- Amplitude parameter index (A₀, last of the eta block). -/
def a0Idx :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.castAdd (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))
    (Fin.natAdd ((shortAtlas L0 hu).paramCount) (Fin.castAdd r (Fin.last k)))

/-- Profile-coefficient index. -/
def chiIdx (c : Fin r) :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.castAdd (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))
    (Fin.natAdd ((shortAtlas L0 hu).paramCount) (Fin.natAdd (k + 1) c))

/-- Ordinary-parameter index. -/
def ordIdx (s : Fin k) :
    Fin ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  Fin.castAdd (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))
    (Fin.natAdd ((shortAtlas L0 hu).paramCount) (Fin.castAdd r (Fin.castSucc s)))

end Indices

/-- System dimension. -/
abbrev shortDim : ℕ :=
  (shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))

section Bundle

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall ((shortPDim L0 hu (k := k) (r := r)) +
  (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))}
variable (B : StepBox D.spec) (G : StepBundle Qc D.spec) (R : ℝ) (hR : 0 < R)
variable (N : ℕ)

/-- Length expression from the log-tie coords. -/
def lenE : TerminalExpression Qc :=
  .add (.coordinate (tieIdx L0 hu i j (2 : Fin 4)))
    (.mul (.constant (-1)) (.coordinate (tieIdx L0 hu i j (0 : Fin 4))))

/-- Slope expression. -/
def slopeE : TerminalExpression Qc :=
  .mul (.constant ((D.κ : ℝ)))
    (.mul (.coordinate (a0Idx L0 hu i j (k := k) (r := r))) (lenE L0 hu i j))

/-- Single-support weight on one system slot. -/
def shortSupp (s : Fin ((shortPDim L0 hu (k := k) (r := r)) +
    (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) (v : ℝ) :
    Space ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1)))) :=
  fun t => if t = s then v else 0

theorem shortSupp_sum (s : Fin ((shortPDim L0 hu (k := k) (r := r)) +
    (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) (v : ℝ)
    (z : Space ((shortPDim L0 hu (k := k) (r := r)) +
      (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :
    ∑ t, shortSupp L0 hu i j s v t * z t = v * z s := by
  simp only [shortSupp, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Left amplitude expression. -/
def ampLE (l : Fin D.spec.left.count) : TerminalExpression Qc :=
  .mul (.coordinate (chiIdx L0 hu i j (D.σ (.inl l))))
    (.affineExponential 0
      ((shortSupp L0 hu i j (tieIdx L0 hu i j (0 : Fin 4))
        ((D.a (D.σ (.inl l)) : ℝ))) +
        (shortSupp L0 hu i j (tieIdx L0 hu i j (1 : Fin 4))
        ((D.β (D.σ (.inl l)) : ℝ)))))

/-- Right drift-rate expression (cancellation offset): bounded on the base,
since the slope is bounded by the length. -/
def driftRateE (l : Fin D.spec.right.count) : TerminalExpression Qc :=
  .mul (.constant ((D.β (D.σ (.inr l)) : ℝ)))
    (.mul (.coordinate (a0Idx L0 hu i j (k := k) (r := r)))
      (lenE L0 hu i j))

/-- Right amplitude, unbounded affine part of the exponent. -/
def ampHA (l : Fin D.spec.right.count) : TerminalExpression Qc :=
  .affineExponential 0
    ((shortSupp L0 hu i j (tieIdx L0 hu i j (2 : Fin 4))
      ((D.a (D.σ (.inr l)) : ℝ))) +
      (shortSupp L0 hu i j (tieIdx L0 hu i j (1 : Fin 4))
      ((D.β (D.σ (.inr l)) : ℝ))))

/-- Right amplitude expression (drift via exp operation). -/
def ampHE (l : Fin D.spec.right.count) : TerminalExpression Qc :=
  .mul (.coordinate (chiIdx L0 hu i j (D.σ (.inr l))))
    (.mul (ampHA L0 hu i j D l)
      (.analytic _ (expOp R hR) (fun _ => driftRateE L0 hu i j D l)))

/-- Ordinary-block expression. -/
theorem specOrdDim : D.spec.ordinaryDimension = k + 1 := rfl

def paramE (s : Fin D.spec.ordinaryDimension) : TerminalExpression Qc :=
  .coordinate (Fin.lastCases (a0Idx L0 hu i j (k := k) (r := r))
    (fun t => ordIdx L0 hu i j t) (Fin.cast (specOrdDim D) s))

/-- The room-argument bundle over tie coords. -/
def bundleShort : StepBundle Qc D.spec where
  LE := lenE L0 hu i j
  WE := slopeE L0 hu i j D
  EE := fun l => ampLE L0 hu i j D l
  HE := fun l => ampHE L0 hu i j D R hR l
  IE := .constant 0
  PE := fun s => paramE L0 hu i j D s

/-- Output expression: normalized displacement minus substituted transfer. -/
def outputE : TerminalExpression Qc :=
  .add (.add (.coordinate (tieIdx L0 hu i j (3 : Fin 4)))
    (.mul (.constant (-1)) (.coordinate (tieIdx L0 hu i j (1 : Fin 4)))))
    (.add (.mul (.constant (-1)) (.mul (.coordinate (a0Idx L0 hu i j
      (k := k) (r := r))) (lenE L0 hu i j)))
      (.mul (.constant (-1))
        (iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N N)))

end Bundle

section Graph

/-- Letter base point to left chart input. -/
def piL : Space ((shortPDim L0 hu (k := k) (r := r)) + 4) →L[ℝ]
    Space ((shortAtlas L0 hu).paramCount + 2) :=
  pairL ((blk1 ((shortAtlas L0 hu).paramCount) ((k + 1) + r)).comp
    (blk1 (shortPDim L0 hu (k := k) (r := r)) 4))
    (leftPlaneL.comp (blk2 (shortPDim L0 hu (k := k) (r := r)) 4))

/-- Letter base point to right chart input. -/
def piR : Space ((shortPDim L0 hu (k := k) (r := r)) + 4) →L[ℝ]
    Space ((shortAtlas L0 hu).paramCount + 2) :=
  pairL ((blk1 ((shortAtlas L0 hu).paramCount) ((k + 1) + r)).comp
    (blk1 (shortPDim L0 hu (k := k) (r := r)) 4))
    (rightPlaneL.comp (blk2 (shortPDim L0 hu (k := k) (r := r)) 4))

/-- The pulled-back product of the two endpoint charts. -/
def chartsProd : RegularGraph ((shortPDim L0 hu (k := k) (r := r)) + 4)
    ((L0.aux i) + (L0.aux j)) :=
  RegularGraph.prod
    (RegularGraph.pullback (L0.chart i).graph (piL L0 hu (k := k) (r := r)))
    (RegularGraph.pullback (L0.chart j).graph (piR L0 hu (k := k) (r := r)))

end Graph

section Tower

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall ((shortPDim L0 hu (k := k) (r := r)) +
  (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))}
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- Length-bundle values are continuous. -/
theorem contLenE :
    Continuous (fun z => ((lenE (Qc := Qc) L0 hu i j)).eval z) := by
  simp only [lenE, TerminalExpression.eval]
  exact (continuous_apply _).add (continuous_const.mul (continuous_apply _))

/-- Everywhere-regular expressions are continuous. -/
theorem contOfRegEverywhere {E : TerminalExpression Qc}
    (h : ∀ z, E.RegularAt z) : Continuous E.eval := by
  have hL : LitOn Qc univ E.eval := ⟨E, fun z _ => ⟨h z, rfl⟩⟩
  have hA := LitOn.analyticOn hL isOpen_univ
  exact continuousOn_univ.mp hA.continuousOn

/-- Slope-bundle values are continuous. -/
theorem contSlopeE : Continuous
    (fun z => ((slopeE (Qc := Qc) L0 hu i j D)).eval z) := by
  have hreg : ∀ z, ((slopeE (Qc := Qc) L0 hu i j D)).RegularAt z := by
    intro z
    unfold slopeE
    exact ⟨trivial, ⟨trivial, by
      unfold lenE
      exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  exact contOfRegEverywhere L0 hu i j hreg

/-- Bundle drift rates are continuous. -/
theorem contDriftE (l : Fin D.spec.right.count) :
    Continuous (fun z => ((driftRateE (Qc := Qc) L0 hu i j D l)).eval z) := by
  have hreg : ∀ z, ((driftRateE (Qc := Qc) L0 hu i j D l)).RegularAt z := by
    intro z
    unfold driftRateE
    exact ⟨trivial, ⟨trivial, by
      unfold lenE
      exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  exact contOfRegEverywhere L0 hu i j hreg

/-- Drift-rate margins. -/
def mDriftNeg (l : Fin D.spec.right.count) : TerminalExpression Qc :=
  negOne (.mul ((driftRateE (Qc := Qc) L0 hu i j D l)) (.constant R⁻¹))

def mDriftPos (l : Fin D.spec.right.count) : TerminalExpression Qc :=
  posOne (.mul ((driftRateE (Qc := Qc) L0 hu i j D l)) (.constant R⁻¹))

theorem mDriftNeg_eval (z : Space _) (l : Fin D.spec.right.count) :
    ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval z = 1 + -1 *
      (((driftRateE (Qc := Qc) L0 hu i j D l)).eval z * R⁻¹) := by
  simp only [mDriftNeg, negOne_eval, TerminalExpression.eval]

theorem mDriftPos_eval (z : Space _) (l : Fin D.spec.right.count) :
    ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval z = 1 +
      (((driftRateE (Qc := Qc) L0 hu i j D l)).eval z * R⁻¹) := by
  simp only [mDriftPos, posOne_eval, TerminalExpression.eval]

/-- Drift margins are continuous. -/
theorem contDriftM (l : Fin D.spec.right.count) :
    Continuous (fun z => ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval z) ∧
    Continuous (fun z => ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval z) := by
  have hc := contDriftE (Qc := Qc) L0 hu i j D l
  constructor
  · simp only [mDriftNeg, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add
      (continuous_const.mul (hc.mul continuous_const))
  · simp only [mDriftPos, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add (hc.mul continuous_const)

/-- Step-rate margins are continuous. -/
theorem contRateLM (k : ℕ) (l : Fin D.spec.left.count) :
    Continuous (fun z => ((mRateLNeg
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k l)).eval z) ∧
    Continuous (fun z => ((mRateLPos
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k l)).eval z) := by
  have hc : Continuous (fun z => ((rateLeftX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
    simp only [rateLeftX, TerminalExpression.eval]
    exact (((continuous_const.mul (contLenE L0 hu i j)).add
      (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)
  constructor
  · simp only [mRateLNeg, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul (hc.mul continuous_const))
  · simp only [mRateLPos, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add (hc.mul continuous_const)

/-- Left amplitude-bundle values are continuous. -/
theorem contAmpLE (l : Fin D.spec.left.count) :
    Continuous (fun z => ((ampLE (Qc := Qc) L0 hu i j D l)).eval z) := by
  have hreg : ∀ z, ((ampLE (Qc := Qc) L0 hu i j D l)).RegularAt z := by
    intro z
    unfold ampLE
    exact ⟨trivial, trivial⟩
  exact contOfRegEverywhere L0 hu i j hreg

/-- Drifted amplitude-bundle values are continuous. -/
theorem contAmpHE (l : Fin D.spec.right.count) :
    Continuous (fun z => ((ampHE (Qc := Qc) L0 hu i j D R hR l)).eval z) := by
  have hc := contDriftE (Qc := Qc) L0 hu i j D l
  have hA : Continuous (fun z => ((ampHA (Qc := Qc) L0 hu i j D l)).eval z) :=
    contOfRegEverywhere L0 hu i j (fun _ => trivial)
  have e : (fun z => ((ampHE (Qc := Qc) L0 hu i j D R hR l)).eval z) = fun z =>
      z (chiIdx L0 hu i j (D.σ (.inr l))) * (((ampHA (Qc := Qc) L0 hu i j D l)).eval z *
        Real.exp (((driftRateE (Qc := Qc) L0 hu i j D l)).eval z)) := by
    funext z
    rfl
  rw [e]
  exact (continuous_apply _).mul (hA.mul (Real.continuous_exp.comp hc))

/-- Ordinary-block values are coordinates, hence continuous. -/
theorem contParamE (s : Fin D.spec.ordinaryDimension) :
    Continuous (fun z => ((paramE (Qc := Qc) L0 hu i j D s)).eval z) := by
  simp only [paramE, TerminalExpression.eval]
  exact continuous_apply _

/-- The bundle room point is continuous. -/
theorem contBundleRoom :
    Continuous (bundleRoom (bundleShort (Qc := Qc) L0 hu i j D R hR)) :=
  (mixedEquiv _ _ _).symm.continuous.comp
    ((contLenE L0 hu i j).prodMk
      ((contSlopeE L0 hu i j D).prodMk
        ((continuous_pi_iff.mpr fun l => contAmpLE L0 hu i j D l).prodMk
          ((continuous_pi_iff.mpr fun l => contAmpHE L0 hu i j D R hR l).prodMk
            (continuous_const.prodMk
              (continuous_pi_iff.mpr fun s => contParamE L0 hu i j D s))))))

end Tower

section UglobS

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall ((shortPDim L0 hu (k := k) (r := r)) +
  (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))}
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- Bundle step-rate values are continuous. -/
theorem contRateLXB (k : ℕ) (l : Fin D.spec.left.count) :
    Continuous (fun z => ((rateLeftX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
  simp only [rateLeftX, bundleShort, TerminalExpression.eval]
  exact (((continuous_const.mul (contLenE L0 hu i j)).add
    (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)

/-- Substituted length margins are continuous. -/
theorem contSubLen :
    Continuous (fun z => ((mLenNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z) ∧
    Continuous (fun z => ((mLenPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z) := by
  have hc : Continuous (fun z => ((lenX (P := Qc) B
      ((bundleShort (Qc := Qc) L0 hu i j D R hR).LE) N)).eval z) := by
    simp only [lenX, TerminalExpression.eval]
    exact (contLenE L0 hu i j).mul continuous_const
  constructor
  · simp only [mLenNegX, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul hc)
  · simp only [mLenPosX, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add hc

/-- Bundle step-rate (right) values are continuous. -/
theorem contRateRXB (k : ℕ) (l : Fin D.spec.right.count) :
    Continuous (fun z => ((rateRightX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
  simp only [rateRightX, bundleShort, TerminalExpression.eval]
  exact (((continuous_const.mul (contLenE L0 hu i j)).add
    (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)

/-- Step-rate (right) margins are continuous. -/
theorem contRateRM (k : ℕ) (l : Fin D.spec.right.count) :
    Continuous (fun z => ((mRateRNeg (P := Qc)
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k l)).eval z) ∧
    Continuous (fun z => ((mRateRPos (P := Qc)
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k l)).eval z) := by
  have hc : Continuous (fun z => ((rateRightX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
    simp only [rateRightX, bundleShort, TerminalExpression.eval]
    exact (((continuous_const.mul (contLenE L0 hu i j)).add
      (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)
  constructor
  · simp only [mRateRNeg, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul (hc.mul continuous_const))
  · simp only [mRateRPos, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add (hc.mul continuous_const)

/-- Substituted slope margins are continuous. -/
theorem contSubSlope :
    Continuous (fun z => ((mSlopeNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z) ∧
    Continuous (fun z => ((mSlopePosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z) := by
  have hc : Continuous (fun z => ((slopeX (P := Qc) B
      ((bundleShort (Qc := Qc) L0 hu i j D R hR).WE) N)).eval z) := by
    simp only [slopeX, TerminalExpression.eval]
    exact (contSlopeE L0 hu i j D).mul continuous_const
  constructor
  · simp only [mSlopeNegX, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul hc)
  · simp only [mSlopePosX, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add hc

/-- Substituted left margins are continuous. -/
theorem contSubLeft (k : ℕ) (l : Fin D.spec.left.count) :
    Continuous (fun z => ((mLeftNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) ∧
    Continuous (fun z => ((mLeftPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) := by
  have hr : Continuous (fun z => ((rateLeftX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
    simp only [rateLeftX, bundleShort, TerminalExpression.eval]
    exact (((continuous_const.mul (contLenE L0 hu i j)).add
      (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)
  have hc : Continuous (fun z => ((leftX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) := by
    simp only [leftX, TerminalExpression.eval, decayLeftX_eval]
    exact (contAmpLE L0 hu i j D l).mul
      ((Real.continuous_exp.comp hr).mul continuous_const)
  constructor
  · simp only [mLeftNegX, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul hc)
  · simp only [mLeftPosX, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add hc

/-- Substituted right margins are continuous. -/
theorem contSubRight (k : ℕ) (l : Fin D.spec.right.count) :
    Continuous (fun z => ((mRightNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) ∧
    Continuous (fun z => ((mRightPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) := by
  have hr : Continuous (fun z => ((rateRightX
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N k l)).eval z) := by
    simp only [rateRightX, bundleShort, TerminalExpression.eval]
    exact (((continuous_const.mul (contLenE L0 hu i j)).add
      (continuous_const.mul (contSlopeE L0 hu i j D))).mul continuous_const)
  have hc : Continuous (fun z => ((rightX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k l)).eval z) := by
    simp only [rightX, TerminalExpression.eval, decayRightX_eval]
    exact (contAmpHE L0 hu i j D R hR l).mul
      ((Real.continuous_exp.comp hr).mul continuous_const)
  constructor
  · simp only [mRightNegX, negOne_eval, TerminalExpression.eval]
    exact continuous_const.add (continuous_const.mul hc)
  · simp only [mRightPosX, posOne_eval, TerminalExpression.eval]
    exact continuous_const.add hc

/-- Substituted parameter margins are continuous. -/
theorem contSubParam (l : Fin D.spec.ordinaryDimension) :
    Continuous (fun z => ((mParamNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z) ∧
    Continuous (fun z => ((mParamPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z) := by
  constructor
  · simp only [mParamNegX, negOne_eval, TerminalExpression.eval, paramX,
      bundleShort, sub_eq_add_neg]
    exact continuous_const.add (continuous_const.mul
      (((contParamE L0 hu i j D l).sub continuous_const).mul continuous_const))
  · simp only [mParamPosX, posOne_eval, TerminalExpression.eval, paramX,
      bundleShort, sub_eq_add_neg]
    exact continuous_const.add
      (((contParamE L0 hu i j D l).sub continuous_const).mul continuous_const)

/-- Global margin set pieces; drift margin sets. -/
def UdriftN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  ⋂ l, {z : Space _ | 0 < ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval z}


def UdriftP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  ⋂ l, {z : Space _ | 0 < ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval z}

/-- Step-rate margin sets. -/
def UrateLN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateLNeg (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})


def UrateLP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateLPos (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})


def UrateRN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateRNeg (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})


def UrateRP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateRPos (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})

/-- Substituted length/slope margin sets. -/
def UsubLN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  {z : Space _ | 0 < ((mLenNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}


def UsubLP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  {z : Space _ | 0 < ((mLenPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}


def UsubSN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  {z : Space _ | 0 < ((mSlopeNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}


def UsubSP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  {z : Space _ | 0 < ((mSlopePosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}

/-- Substituted amplitude margin sets. -/
def UsubEN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mLeftNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})


def UsubEP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mLeftPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})


def UsubRN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRightNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})


def UsubRP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRightPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})

/-- Substituted parameter margin sets. -/
def UsubPN : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ l, {z : Space _ | 0 < ((mParamNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z})


def UsubPP : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (⋂ l, {z : Space _ | 0 < ((mParamPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z})

/-- Global margin set. -/
def Uglob : Set (Space ((shortPDim L0 hu (k := k) (r := r)) + (4 + (((L0.aux i + L0.aux j)) + (4 + 1))))) :=
  (((((((((((((((UdriftN L0 hu i j D R (Qc := Qc) ∩ UdriftP L0 hu i j D R (Qc := Qc)) ∩ UrateLN L0 hu i j D R hR N (Qc := Qc)) ∩ UrateLP L0 hu i j D R hR N (Qc := Qc)) ∩ UrateRN L0 hu i j D R hR N (Qc := Qc)) ∩ UrateRP L0 hu i j D R hR N (Qc := Qc)) ∩ UsubLN L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubLP L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubSN L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubSP L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubEN L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubEP L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubRN L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubRP L0 hu i j D B R hR N (Qc := Qc)) ∩ UsubPN L0 hu i j D B R hR (Qc := Qc)) ∩ UsubPP L0 hu i j D B R hR (Qc := Qc))


theorem Uglob_open : IsOpen (Uglob (Qc := Qc) L0 hu i j D B R hR N) := by
  have hDN : IsOpen (UdriftN L0 hu i j D R (Qc := Qc)) := by
    show IsOpen (⋂ l, {z : Space _ | 0 <
      ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval z})
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contDriftM L0 hu i j D R l).1
  have hDP : IsOpen (UdriftP L0 hu i j D R (Qc := Qc)) := by
    show IsOpen (⋂ l, {z : Space _ | 0 <
      ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval z})
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contDriftM L0 hu i j D R l).2
  have hRLN : IsOpen (UrateLN L0 hu i j D R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateLNeg
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contRateLM L0 hu i j D R hR N k l).1
  have hRLP : IsOpen (UrateLP L0 hu i j D R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateLPos
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contRateLM L0 hu i j D R hR N k l).2
  have hRRN : IsOpen (UrateRN L0 hu i j D R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateRNeg
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contRateRM L0 hu i j D R hR N k l).1
  have hRRP : IsOpen (UrateRP L0 hu i j D R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRateRPos
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contRateRM L0 hu i j D R hR N k l).2
  have hLN : IsOpen (UsubLN L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen {z : Space _ | 0 < ((mLenNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}
    exact isOpen_lt continuous_const (contSubLen L0 hu i j D B R hR N).1
  have hLP : IsOpen (UsubLP L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen {z : Space _ | 0 < ((mLenPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}
    exact isOpen_lt continuous_const (contSubLen L0 hu i j D B R hR N).2
  have hSN : IsOpen (UsubSN L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen {z : Space _ | 0 < ((mSlopeNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}
    exact isOpen_lt continuous_const (contSubSlope L0 hu i j D B R hR N).1
  have hSP : IsOpen (UsubSP L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen {z : Space _ | 0 < ((mSlopePosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) N)).eval z}
    exact isOpen_lt continuous_const (contSubSlope L0 hu i j D B R hR N).2
  have hEN : IsOpen (UsubEN L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mLeftNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubLeft L0 hu i j D B R hR N k.val l).1
  have hEP : IsOpen (UsubEP L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mLeftPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubLeft L0 hu i j D B R hR N k.val l).2
  have hRN : IsOpen (UsubRN L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRightNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubRight L0 hu i j D B R hR N k.val l).1
  have hRP : IsOpen (UsubRP L0 hu i j D B R hR N (Qc := Qc)) := by
    show IsOpen (⋂ k : Fin N, ⋂ l, {z : Space _ | 0 < ((mRightPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N k.val l)).eval z})
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubRight L0 hu i j D B R hR N k.val l).2
  have hPN : IsOpen (UsubPN L0 hu i j D B R hR (Qc := Qc)) := by
    show IsOpen (⋂ l, {z : Space _ | 0 < ((mParamNegX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z})
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubParam L0 hu i j D B R hR l).1
  have hPP : IsOpen (UsubPP L0 hu i j D B R hR (Qc := Qc)) := by
    show IsOpen (⋂ l, {z : Space _ | 0 < ((mParamPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) l)).eval z})
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (contSubParam L0 hu i j D B R hR l).2
  simp only [Uglob]
  repeat (first | apply IsOpen.inter | assumption)

/-- Membership in all sixteen pieces. -/
theorem Uglob_pieces (y : Space _) (hy : y ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N) :
    (y ∈ UdriftN (Qc := Qc) L0 hu i j D R) ∧
    (y ∈ UdriftP (Qc := Qc) L0 hu i j D R) ∧
    (y ∈ UrateLN (Qc := Qc) L0 hu i j D R hR N) ∧
    (y ∈ UrateLP (Qc := Qc) L0 hu i j D R hR N) ∧
    (y ∈ UrateRN (Qc := Qc) L0 hu i j D R hR N) ∧
    (y ∈ UrateRP (Qc := Qc) L0 hu i j D R hR N) ∧
    (y ∈ UsubLN (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubLP (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubSN (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubSP (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubEN (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubEP (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubRN (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubRP (Qc := Qc) L0 hu i j D B R hR N) ∧
    (y ∈ UsubPN (Qc := Qc) L0 hu i j D B R hR) ∧
    (y ∈ UsubPP (Qc := Qc) L0 hu i j D B R hR) := by
  simp only [Uglob, mem_inter_iff] at hy
  exact ⟨hy.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hy.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hy.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hy.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hy.1.1.1.1.1.1.1.1.1.1.1.2, hy.1.1.1.1.1.1.1.1.1.1.2,
    hy.1.1.1.1.1.1.1.1.1.2, hy.1.1.1.1.1.1.1.1.2, hy.1.1.1.1.1.1.1.2,
    hy.1.1.1.1.1.1.2, hy.1.1.1.1.1.2, hy.1.1.1.1.2, hy.1.1.1.2, hy.1.1.2,
    hy.1.2, hy.2⟩

/-- Input-margin tower over the global set. -/
def Vtower : ℕ → Set (Space (shortDim L0 hu i j (r := r) (k := k)))
  | 0 => Uglob (Qc := Qc) L0 hu i j D B R hR N
  | m + 1 => Vtower m ∩ {z : Space _ | 0 <
      ((mInputNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z} ∩
      {z : Space _ | 0 < ((mInputPosX (P := Qc) B
      (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z}

theorem Vtower_mono (m : ℕ) : Vtower (Qc := Qc) L0 hu i j D B R hR N (m + 1) ⊆ Vtower (Qc := Qc) L0 hu i j D B R hR N m := by
  intro y hy
  simp only [Vtower, mem_inter_iff, mem_setOf_eq] at hy
  exact hy.1.1

theorem Vtower_sub_Uglob (m : ℕ) :
    Vtower (Qc := Qc) L0 hu i j D B R hR N m ⊆ Uglob (Qc := Qc) L0 hu i j D B R hR N := by
  induction m with
  | zero =>
      show Uglob (Qc := Qc) L0 hu i j D B R hR N ⊆
        Uglob (Qc := Qc) L0 hu i j D B R hR N
      exact Subset.rfl
  | succ m ih => exact (Vtower_mono L0 hu i j D B R hR N m).trans ih

/-- Input margins below the level hold on the tower. -/
theorem input_of_mem_Vtower (m : ℕ) : ∀ (l : ℕ), l < m → ∀ (y : Space _),
    y ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m →
    0 < ((mInputNegX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N l)).eval y ∧
    0 < ((mInputPosX (P := Qc) B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N l)).eval y := by
  induction m with
  | zero =>
      intro l hlm
      exact absurd hlm (Nat.not_lt_zero l)
  | succ m ih =>
      intro l hlm y hy
      simp only [Vtower, mem_inter_iff, mem_setOf_eq] at hy
      have hyV : y ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m := hy.1.1
      have hmem : (0 < ((mInputNegX (P := Qc) B
          (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval y) ∧
          (0 < ((mInputPosX (P := Qc) B
          (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval y) :=
        ⟨hy.1.2, hy.2⟩
      rw [Nat.lt_succ_iff] at hlm
      rcases le_iff_lt_or_eq.mp hlm with h | h
      · exact ih l h y hyV
      · subst h
        exact hmem

/-- Op-ball at a below-tower level from tower membership. -/
theorem opBall_of_mem_Vtower (m l : ℕ) (hlm : l < m) (hmN : m ≤ N)
    (hN : (N : ℝ) ≠ 0) (y : Space _)
    (hy : y ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m) :
    B.scale (stepPt N (bundleRoom (bundleShort (Qc := Qc) L0 hu i j D R hR) y) l
      (((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N l)).eval y)) ∈
      Metric.ball B.op.center B.op.radius := by
  have hU : y ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N :=
    Vtower_sub_Uglob L0 hu i j D B R hR N m hy
  have hP := Uglob_pieces L0 hu i j D B R hR N y hU
  have hIN := input_of_mem_Vtower L0 hu i j D B R hR N m l hlm y hy
  have hln : l < N := Nat.lt_of_lt_of_le hlm hmN
  refine substBallX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N l hN y
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1⟩
  · exact ⟨hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1⟩
  · intro j
    exact ⟨Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.1 ⟨l, hln⟩) j,
      Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.1 ⟨l, hln⟩) j⟩
  · intro j
    exact ⟨Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨l, hln⟩) j,
      Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨l, hln⟩) j⟩
  · exact hIN
  · intro j
    exact ⟨Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j, Set.mem_iInter.mp hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j⟩

/-- The step box scaling is continuous. -/
theorem contScale : Continuous (B.scale ·) := by
  have e : ∀ x, B.scale x = (mixedEquiv _ _ _).symm
      (sLen D.spec x / B.wL, sSl D.spec x / B.wW, B.wE⁻¹ • sE D.spec x,
        B.wE⁻¹ • sH D.spec x, (sIn D.spec x - D.spec.stateCenter) / B.wZ,
        B.wP⁻¹ • (sPar D.spec x - D.spec.parameterCenter)) := by
    intro x
    simp only [StepBox.scale, mkMixed]
  have tC : Continuous (fun x : MixedPoint D.spec =>
      (sLen D.spec x / B.wL, sSl D.spec x / B.wW, B.wE⁻¹ • sE D.spec x,
        B.wE⁻¹ • sH D.spec x, (sIn D.spec x - D.spec.stateCenter) / B.wZ,
        B.wP⁻¹ • (sPar D.spec x - D.spec.parameterCenter))) := by
    simp only [div_eq_mul_inv]
    have cL : Continuous (fun x : MixedPoint D.spec => sLen D.spec x * B.wL⁻¹) :=
      (mixedLength_cont _ _ _).mul continuous_const
    have cW : Continuous (fun x : MixedPoint D.spec => sSl D.spec x * B.wW⁻¹) :=
      (mixedSlope_cont _ _ _).mul continuous_const
    have cE : Continuous (fun x : MixedPoint D.spec => B.wE⁻¹ • sE D.spec x) :=
      Continuous.const_smul (mixedLeft_cont _ _ _) B.wE⁻¹
    have cH : Continuous (fun x : MixedPoint D.spec => B.wE⁻¹ • sH D.spec x) :=
      Continuous.const_smul (mixedRight_cont _ _ _) B.wE⁻¹
    have cZ : Continuous (fun x : MixedPoint D.spec =>
        (sIn D.spec x - D.spec.stateCenter) * B.wZ⁻¹) :=
      ((mixedInput_cont _ _ _).sub continuous_const).mul continuous_const
    have cP : Continuous (fun x : MixedPoint D.spec =>
        B.wP⁻¹ • (sPar D.spec x - D.spec.parameterCenter)) :=
      Continuous.const_smul ((mixedParam_cont _ _ _).sub continuous_const) B.wP⁻¹
    exact cL.prodMk (cW.prodMk (cE.prodMk (cH.prodMk (cZ.prodMk cP))))
  have eC : (B.scale ·) = (mixedEquiv _ _ _).symm ∘ (fun x : MixedPoint D.spec =>
      (sLen D.spec x / B.wL, sSl D.spec x / B.wW, B.wE⁻¹ • sE D.spec x,
        B.wE⁻¹ • sH D.spec x, (sIn D.spec x - D.spec.stateCenter) / B.wZ,
        B.wP⁻¹ • (sPar D.spec x - D.spec.parameterCenter))) :=
    funext e
  rw [eC]
  exact (mixedEquiv _ _ _).symm.continuous.comp tC

/-- Drift-rate margins put the drift in the exp-operation ball. -/
theorem driftBallX (y : Space _) (l : Fin D.spec.right.count)
    (h0 : 0 < ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval y)
    (h1 : 0 < ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval y) :
    (fun _ : Fin 1 => ((driftRateE (Qc := Qc) L0 hu i j D l)).eval y) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius := by
  rw [mDriftNeg_eval L0 hu i j D R y l] at h0
  rw [mDriftPos_eval L0 hu i j D R y l] at h1
  have habs : |(((driftRateE (Qc := Qc) L0 hu i j D l)).eval y) * R⁻¹| < 1 :=
    abs_lt_one_of_pairs _ h0 h1
  have hRabs : |(((driftRateE (Qc := Qc) L0 hu i j D l)).eval y)| < R := by
    have e : |(((driftRateE (Qc := Qc) L0 hu i j D l)).eval y) * R⁻¹| =
        |(((driftRateE (Qc := Qc) L0 hu i j D l)).eval y)| / R := by
      rw [abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
    rw [e, div_lt_one hR] at habs
    exact habs
  rw [expOp_mem R hR]
  simpa using hRabs

/-- Iterator regularity and tower openness by induction. -/
theorem Vtower_reg (hN : 0 < N) : ∀ (m : ℕ), m ≤ N →
    IsOpen (Vtower (Qc := Qc) L0 hu i j D B R hR N m) ∧
    (∀ y ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m,
      ((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).RegularAt y) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro m
  induction m with
  | zero =>
      intro _
      constructor
      · show IsOpen (Uglob (Qc := Qc) L0 hu i j D B R hR N)
        exact Uglob_open L0 hu i j D B R hR N
      · intro y _
        simp only [iterExprX, bundleShort, TerminalExpression.RegularAt]
  | succ m ih =>
      intro hmN
      have hm : m < N := Nat.lt_of_succ_le hmN
      have hmle : m ≤ N := Nat.le_of_lt hm
      obtain ⟨hopen, hreg⟩ := ih hmle
      have hEmOn : ContinuousOn
          (fun z => ((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z)
          (Vtower (Qc := Qc) L0 hu i j D B R hR N m) := by
        intro y hy
        have ha : AnalyticAt ℝ
            (fun z => ((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z) y :=
          Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hreg y hy)
        exact ha.continuousAt.continuousWithinAt
      have hInNeg : ContinuousOn
          (fun z => ((mInputNegX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z)
          (Vtower (Qc := Qc) L0 hu i j D B R hR N m) := by
        simp only [mInputNegX_eval, inputX_eval, div_eq_mul_inv]
        exact ContinuousOn.add continuous_const.continuousOn
          (ContinuousOn.mul continuous_const.continuousOn
            (((hEmOn.sub continuous_const.continuousOn).mul
              continuous_const.continuousOn)))
      have hInPos : ContinuousOn
          (fun z => ((mInputPosX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z)
          (Vtower (Qc := Qc) L0 hu i j D B R hR N m) := by
        simp only [mInputPosX_eval, inputX_eval, div_eq_mul_inv]
        exact ContinuousOn.add continuous_const.continuousOn
          (((hEmOn.sub continuous_const.continuousOn).mul
            continuous_const.continuousOn))
      have hNeg : IsOpen ((Vtower (Qc := Qc) L0 hu i j D B R hR N m) ∩
          {z : Space _ | 0 < ((mInputNegX B
          (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z}) :=
        hInNeg.isOpen_inter_preimage hopen isOpen_Ioi
      have hPosOn : ContinuousOn
          (fun z => ((mInputPosX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z)
          ((Vtower (Qc := Qc) L0 hu i j D B R hR N m) ∩
          {z : Space _ | 0 < ((mInputNegX B
          (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z}) :=
        hInPos.mono Set.inter_subset_left
      have hVopen : IsOpen (Vtower (Qc := Qc) L0 hu i j D B R hR N (m + 1)) := by
        have eV : Vtower (Qc := Qc) L0 hu i j D B R hR N (m + 1) =
            ((Vtower (Qc := Qc) L0 hu i j D B R hR N m) ∩
              {z : Space _ | 0 < ((mInputNegX B
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z}) ∩
            {z : Space _ | 0 < ((mInputPosX B
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval z} := rfl
        rw [eV]
        exact hPosOn.isOpen_inter_preimage hNeg isOpen_Ioi
      constructor
      · exact hVopen
      · intro y hy
        have hym : y ∈ Vtower (Qc := Qc) L0 hu i j D B R hR N m :=
          Vtower_mono L0 hu i j D B R hR N m hy
        have hU : y ∈ Uglob (Qc := Qc) L0 hu i j D B R hR N :=
          Vtower_sub_Uglob L0 hu i j D B R hR N m hym
        have hP := Uglob_pieces L0 hu i j D B R hR N y hU
        have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have hGreg : BundleReg (bundleShort (Qc := Qc) L0 hu i j D R hR) y := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((lenE (Qc := Qc) L0 hu i j)).RegularAt y
            unfold lenE
            exact ⟨trivial, ⟨trivial, trivial⟩⟩
          · show ((slopeE (Qc := Qc) L0 hu i j D)).RegularAt y
            unfold slopeE
            exact ⟨trivial, ⟨trivial, by
              unfold lenE
              exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
          · intro l
            show (((ampLE (Qc := Qc) L0 hu i j D l))).RegularAt y
            unfold ampLE
            exact ⟨trivial, trivial⟩
          · intro l
            show (((ampHE (Qc := Qc) L0 hu i j D R hR l))).RegularAt y
            have hd0 : 0 < ((mDriftNeg (Qc := Qc) L0 hu i j D R l)).eval y :=
              Set.mem_iInter.mp hP.1 l
            have hd1 : 0 < ((mDriftPos (Qc := Qc) L0 hu i j D R l)).eval y :=
              Set.mem_iInter.mp hP.2.1 l
            have hdb := driftBallX L0 hu i j D R hR y l hd0 hd1
            unfold ampHE
            refine ⟨trivial, ⟨trivial, ⟨fun _ => ?_, ?_⟩⟩⟩
            · unfold driftRateE
              exact ⟨trivial, ⟨trivial, by
                unfold lenE
                exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
            · exact hdb
          · show (((.constant (0 : ℝ)) : TerminalExpression _)).RegularAt y
            trivial
          · intro s
            show (((paramE (Qc := Qc) L0 hu i j D s))).RegularAt y
            unfold paramE
            trivial
        have hprev : ((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).RegularAt y :=
          hreg y hym
        have hRL : ∀ l, (fun _ : Fin 1 => ((rateLeftX
            (bundleShort (Qc := Qc) L0 hu i j D R hR) N m l)).eval y) ∈
            Metric.ball (expOp R hR).center (expOp R hR).radius := by
          intro l
          have h0 : 0 < ((mRateLNeg
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R N m l)).eval y :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.1 ⟨m, hm⟩) l
          have h1 : 0 < ((mRateLPos
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R N m l)).eval y :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.1 ⟨m, hm⟩) l
          exact rateBallX _ _ _ _ _ y l h0 h1
        have hRR : ∀ l, (fun _ : Fin 1 => ((rateRightX
            (bundleShort (Qc := Qc) L0 hu i j D R hR) N m l)).eval y) ∈
            Metric.ball (expOp R hR).center (expOp R hR).radius := by
          intro l
          have h0 : 0 < ((mRateRNeg
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R N m l)).eval y :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.1 ⟨m, hm⟩) l
          have h1 : 0 < ((mRateRPos
              (bundleShort (Qc := Qc) L0 hu i j D R hR) R N m l)).eval y :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hP.2.2.2.2.2.1 ⟨m, hm⟩) l
          exact rateBallRX _ _ _ _ _ y l h0 h1
        have hball : B.scale (stepPt N (bundleRoom
            (bundleShort (Qc := Qc) L0 hu i j D R hR) y) m
            (((iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m)).eval y)) ∈
            Metric.ball B.op.center B.op.radius :=
          opBall_of_mem_Vtower L0 hu i j D B R hR N (m + 1) m
            (Nat.lt_succ_self m) hmN hNr y hy
        have e1 : (iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N (m + 1))
            = stepNextX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m
              (iterExprX B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m) := rfl
        rw [e1]
        exact stepNextX_regular B (bundleShort (Qc := Qc) L0 hu i j D R hR) R hR N m
          hNr _ y hGreg hprev hRL hRR hball

end UglobS

end Hilbert16.TerminalAnnuli
