import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
import Hilbert16.TerminalAnnuli.StepSolve
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Step iterations over expression room arguments

At letter level the room arguments (length, slope, amplitudes, input state,
parameters) are expressions in the system coordinates, not coordinates: the
transfer equation must evaluate to the room transfer on every domain point,
so no tail coordinate may appear. Amplitudes decay by an exponential of an
expression rate; since that rate is not linear in the coordinates, the decay
is one bounded analytic operation (`expOp`) applied to the rate expression,
with its own ball margins.

`StepBundle` carries the six room-argument expressions. Everything else
mirrors the slot version: leaves, the expression vector, the nested transfer
expression, pair margins, and the ball conclusion, ending in the transfer
identity for an admitted room point.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-- The exponential as a bounded analytic operation on a ball. -/
def expOp (R : ℝ) (hR : 0 < R) : BoundedAnalyticOperation 1 where
  center := 0
  radius := R
  radius_positive := hR
  value := fun x => Real.exp (x 0)
  analytic := by
    intro s _
    have hc : AnalyticAt ℝ (fun x : Space 1 => x 0) s :=
      ((ContinuousLinearMap.proj (0 : Fin 1)) : Space 1 →L[ℝ] ℝ).analyticAt s
    exact hc.rexp

theorem expOp_eval (R : ℝ) (hR : 0 < R) (s : Space 1) :
    (expOp R hR).value s = Real.exp (s 0) := rfl

theorem expOp_mem (R : ℝ) (hR : 0 < R) (s : Space 1) :
    s ∈ Metric.ball (expOp R hR).center (expOp R hR).radius ↔ |s 0| < R := by
  have hc : (expOp R hR).center = 0 := rfl
  have hr : (expOp R hR).radius = R := rfl
  rw [hc, hr, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR]
  constructor
  · intro h
    have h0 := h 0
    rwa [Real.norm_eq_abs] at h0
  · intro h i
    fin_cases i
    rwa [Real.norm_eq_abs]

/-- Room arguments as expressions. -/
structure StepBundle (P : Fin c → PrimitiveCall D) (S : MixedSpec) where
  LE : TerminalExpression P
  WE : TerminalExpression P
  EE : Fin S.left.count → TerminalExpression P
  HE : Fin S.right.count → TerminalExpression P
  IE : TerminalExpression P
  PE : Fin S.ordinaryDimension → TerminalExpression P

/-- Regularity of all bundle expressions at a point. -/
structure BundleReg (G : StepBundle P S) (z : Space D) : Prop where
  len : G.LE.RegularAt z
  slope : G.WE.RegularAt z
  left : ∀ j, (G.EE j).RegularAt z
  right : ∀ j, (G.HE j).RegularAt z
  input : G.IE.RegularAt z
  param : ∀ j, (G.PE j).RegularAt z

/-- The room point read off from bundle values. -/
def bundleRoom (G : StepBundle P S) (z : Space D) : MixedPoint S :=
  mkMixed (G.LE.eval z) (G.WE.eval z) (fun j => (G.EE j).eval z)
    (fun j => (G.HE j).eval z) (G.IE.eval z) (fun j => (G.PE j).eval z)

theorem bundleLen (G : StepBundle P S) (z : Space D) :
    sLen S (bundleRoom G z) = G.LE.eval z := by
  simp only [bundleRoom, sLen_mk]

theorem bundleSlope (G : StepBundle P S) (z : Space D) :
    sSl S (bundleRoom G z) = G.WE.eval z := by
  simp only [bundleRoom, sSl_mk]

theorem bundleLeft (G : StepBundle P S) (z : Space D)
    (j : Fin S.left.count) :
    sE S (bundleRoom G z) j = (G.EE j).eval z := by
  simp only [bundleRoom, sE_mk]

theorem bundleRight (G : StepBundle P S) (z : Space D)
    (j : Fin S.right.count) :
    sH S (bundleRoom G z) j = (G.HE j).eval z := by
  simp only [bundleRoom, sH_mk]

theorem bundleInput (G : StepBundle P S) (z : Space D) :
    sIn S (bundleRoom G z) = G.IE.eval z := by
  simp only [bundleRoom, sIn_mk]

theorem bundleParam (G : StepBundle P S) (z : Space D)
    (j : Fin S.ordinaryDimension) :
    sPar S (bundleRoom G z) j = (G.PE j).eval z := by
  simp only [bundleRoom, sPar_mk]

/-! ## Bundle leaves -/

/-- Length leaf over an expression. -/
def lenX (B : StepBox S) (LE : TerminalExpression P) (N : ℕ) :
    TerminalExpression P :=
  .mul LE (.constant (((N : ℝ) * B.wL))⁻¹)

/-- Slope leaf over an expression. -/
def slopeX (B : StepBox S) (WE : TerminalExpression P) (N : ℕ) :
    TerminalExpression P :=
  .mul WE (.constant (((N : ℝ) * B.wW))⁻¹)

/-- Left decay rate as an expression. -/
def rateLeftX (G : StepBundle P S) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  .mul (.add (.mul (.constant ((S.left.intercept j : ℝ))) G.LE)
    (.mul (.constant ((S.left.slope j : ℝ))) G.WE))
    (.constant (-((k : ℝ) / (N : ℝ))))

/-- Right decay rate as an expression. -/
def rateRightX (G : StepBundle P S) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  .mul (.add (.mul (.constant ((S.right.intercept j : ℝ))) G.LE)
    (.mul (.constant ((S.right.slope j : ℝ))) G.WE))
    (.constant (-(1 - ((k : ℝ) + 1) / (N : ℝ))))

/-- Left decay factor via the exp operation. -/
def decayLeftX (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  .analytic _ (expOp R hR) (fun _ => rateLeftX G N k j)

/-- Right decay factor via the exp operation. -/
def decayRightX (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  .analytic _ (expOp R hR) (fun _ => rateRightX G N k j)

/-- Left amplitude leaf over expressions. -/
def leftX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.left.count) : TerminalExpression P :=
  .mul (G.EE j) (.mul ((decayLeftX (P := P) G R hR N k j)) (.constant B.wE⁻¹))

/-- Right amplitude leaf over expressions. -/
def rightX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.right.count) : TerminalExpression P :=
  .mul (G.HE j) (.mul ((decayRightX (P := P) G R hR N k j)) (.constant B.wE⁻¹))

/-- Input leaf over an expression previous state. -/
def inputX (B : StepBox S) (prev : TerminalExpression P) :
    TerminalExpression P :=
  .mul (.add prev (.constant (-S.stateCenter))) (.constant B.wZ⁻¹)

/-- Parameter leaf over an expression. -/
def paramX (B : StepBox S) (PE : TerminalExpression P)
    (c : ℝ) : TerminalExpression P :=
  .mul (.add PE (.constant (-c))) (.constant B.wP⁻¹)

/-- The step-argument expressions over a bundle. -/
def stepExprsX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) :
    Fin (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) →
      TerminalExpression P :=
  Fin.addCases (fun _ => lenX (P := P) B G.LE N)
    (Fin.addCases (fun _ => slopeX (P := P) B G.WE N)
      (Fin.addCases (fun j => leftX (P := P) B G R hR N k j)
        (Fin.addCases (fun j => rightX (P := P) B G R hR N k j)
          (Fin.addCases (fun _ => inputX (P := P) B prev)
            (fun j => paramX (P := P) B (G.PE j) (S.parameterCenter j))))))

theorem lenX_eval (B : StepBox S) (LE : TerminalExpression P) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    ((lenX (P := P) B LE N)).eval z = LE.eval z / N / B.wL := by
  have hw : B.wL ≠ 0 := ne_of_gt B.wL_pos
  simp only [lenX, TerminalExpression.eval]
  field_simp

theorem slopeX_eval (B : StepBox S) (WE : TerminalExpression P) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    ((slopeX (P := P) B WE N)).eval z = WE.eval z / N / B.wW := by
  have hw : B.wW ≠ 0 := ne_of_gt B.wW_pos
  simp only [slopeX, TerminalExpression.eval]
  field_simp

theorem rateLeftX_eval (G : StepBundle P S) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((rateLeftX (P := P) G N k j)).eval z =
      ((S.left.intercept j : ℝ) * G.LE.eval z +
        (S.left.slope j : ℝ) * G.WE.eval z) * (-((k : ℝ) / (N : ℝ))) := by
  simp only [rateLeftX, TerminalExpression.eval]

theorem rateRightX_eval (G : StepBundle P S) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((rateRightX (P := P) G N k j)).eval z =
      ((S.right.intercept j : ℝ) * G.LE.eval z +
        (S.right.slope j : ℝ) * G.WE.eval z) * (-(1 - ((k : ℝ) + 1) / (N : ℝ))) := by
  simp only [rateRightX, TerminalExpression.eval]

theorem decayLeftX_eval (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((decayLeftX (P := P) G R hR N k j)).eval z =
      Real.exp (((rateLeftX (P := P) G N k j)).eval z) := by
  simp only [decayLeftX, TerminalExpression.eval, expOp_eval]

theorem decayRightX_eval (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((decayRightX (P := P) G R hR N k j)).eval z =
      Real.exp (((rateRightX (P := P) G N k j)).eval z) := by
  simp only [decayRightX, TerminalExpression.eval, expOp_eval]

theorem leftX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (z : Space D) (j : Fin S.left.count) :
    ((leftX (P := P) B G R hR N k j)).eval z = (G.EE j).eval z *
      (Real.exp (((rateLeftX (P := P) G N k j)).eval z) * B.wE⁻¹) := by
  simp only [leftX, TerminalExpression.eval, decayLeftX_eval]

theorem rightX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (z : Space D) (j : Fin S.right.count) :
    ((rightX (P := P) B G R hR N k j)).eval z = (G.HE j).eval z *
      (Real.exp (((rateRightX (P := P) G N k j)).eval z) * B.wE⁻¹) := by
  simp only [rightX, TerminalExpression.eval, decayRightX_eval]

theorem inputX_eval (B : StepBox S) (prev : TerminalExpression P)
    (z : Space D) :
    ((inputX (P := P) B prev)).eval z = (prev.eval z - S.stateCenter) / B.wZ := by
  simp only [inputX, TerminalExpression.eval]
  ring

theorem paramX_eval (B : StepBox S) (PE : TerminalExpression P) (c : ℝ)
    (z : Space D) :
    ((paramX (P := P) B PE c)).eval z = (PE.eval z - c) / B.wP := by
  simp only [paramX, TerminalExpression.eval]
  ring

/-! ## Leaf regularity -/

theorem lenX_regular (B : StepBox S) (LE : TerminalExpression P) (N : ℕ)
    (z : Space D) (hLE : LE.RegularAt z) :
    ((lenX (P := P) B LE N)).RegularAt z := by
  unfold lenX
  exact ⟨hLE, trivial⟩

theorem slopeX_regular (B : StepBox S) (WE : TerminalExpression P) (N : ℕ)
    (z : Space D) (hWE : WE.RegularAt z) :
    ((slopeX (P := P) B WE N)).RegularAt z := by
  unfold slopeX
  exact ⟨hWE, trivial⟩

theorem rateLeftX_regular (G : StepBundle P S) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) (hG : BundleReg G z) :
    ((rateLeftX (P := P) G N k j)).RegularAt z := by
  unfold rateLeftX
  exact ⟨⟨⟨trivial, hG.len⟩, ⟨trivial, hG.slope⟩⟩, trivial⟩

theorem rateRightX_regular (G : StepBundle P S) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) (hG : BundleReg G z) :
    ((rateRightX (P := P) G N k j)).RegularAt z := by
  unfold rateRightX
  exact ⟨⟨⟨trivial, hG.len⟩, ⟨trivial, hG.slope⟩⟩, trivial⟩

theorem decayLeftX_regular (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (z : Space D) (j : Fin S.left.count) (hG : BundleReg G z)
    (hball : (fun _ : Fin 1 => ((rateLeftX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius) :
    ((decayLeftX (P := P) G R hR N k j)).RegularAt z := by
  refine ⟨fun _ => rateLeftX_regular G N k z j hG, ?_⟩
  exact hball

theorem decayRightX_regular (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (z : Space D) (j : Fin S.right.count) (hG : BundleReg G z)
    (hball : (fun _ : Fin 1 => ((rateRightX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius) :
    ((decayRightX (P := P) G R hR N k j)).RegularAt z := by
  refine ⟨fun _ => rateRightX_regular G N k z j hG, ?_⟩
  exact hball

theorem leftX_regular (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D)
    (j : Fin S.left.count) (hG : BundleReg G z)
    (hdecay : ((decayLeftX (P := P) G R hR N k j)).RegularAt z) :
    ((leftX (P := P) B G R hR N k j)).RegularAt z := by
  unfold leftX
  exact ⟨hG.left j, ⟨hdecay, trivial⟩⟩

theorem rightX_regular (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D)
    (j : Fin S.right.count) (hG : BundleReg G z)
    (hdecay : ((decayRightX (P := P) G R hR N k j)).RegularAt z) :
    ((rightX (P := P) B G R hR N k j)).RegularAt z := by
  unfold rightX
  exact ⟨hG.right j, ⟨hdecay, trivial⟩⟩

theorem inputX_regular (B : StepBox S) (prev : TerminalExpression P)
    (z : Space D) (hprev : prev.RegularAt z) :
    ((inputX (P := P) B prev)).RegularAt z := by
  unfold inputX
  exact ⟨⟨hprev, trivial⟩, trivial⟩

theorem paramX_regular (B : StepBox S) (PE : TerminalExpression P)
    (c : ℝ) (z : Space D) (hPE : PE.RegularAt z) :
    ((paramX (P := P) B PE c)).RegularAt z := by
  unfold paramX
  exact ⟨⟨hPE, trivial⟩, trivial⟩

/-! ## Chain evaluation -/

theorem stepX_len (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (hN : (N : ℝ) ≠ 0) (prev : TerminalExpression P) (z : Space D) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.castAdd
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))
      (0 : Fin 1))).eval z = G.LE.eval z / N / B.wL := by
  simp only [stepExprsX, Fin.addCases_left]
  exact lenX_eval (P := P) B G.LE N hN z

theorem stepX_slope (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (hN : (N : ℝ) ≠ 0) (prev : TerminalExpression P) (z : Space D) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.castAdd
      (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))
      (0 : Fin 1)))).eval z = G.WE.eval z / N / B.wW := by
  simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
  exact slopeX_eval (P := P) B G.WE N hN z

theorem stepX_left (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) (z : Space D)
    (j : Fin S.left.count) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.castAdd (S.right.count + (1 + S.ordinaryDimension)) j)))).eval z =
      (G.EE j).eval z * (Real.exp (((rateLeftX (P := P) G N k j)).eval z) *
        B.wE⁻¹) := by
  simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
  exact leftX_eval (P := P) B G R hR N k z j

theorem stepX_right (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) (z : Space D)
    (j : Fin S.right.count) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd S.left.count
        (Fin.castAdd (1 + S.ordinaryDimension) j))))).eval z =
      (G.HE j).eval z * (Real.exp (((rateRightX (P := P) G N k j)).eval z) *
        B.wE⁻¹) := by
  simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
  exact rightX_eval (P := P) B G R hR N k z j

theorem stepX_input (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) (z : Space D) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.castAdd
        S.ordinaryDimension (0 : Fin 1))))))).eval z =
      (prev.eval z - S.stateCenter) / B.wZ := by
  simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
  exact inputX_eval (P := P) B prev z

theorem stepX_param (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) (z : Space D)
    (j : Fin S.ordinaryDimension) :
    (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd S.left.count
        (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))).eval z =
      ((G.PE j).eval z - S.parameterCenter j) / B.wP := by
  simp only [stepExprsX, Fin.addCases_right]
  exact paramX_eval (P := P) B (G.PE j) (S.parameterCenter j) z

/-- The bundle expression vector is the scaled step point. -/
theorem stepExprsX_pt (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (hN : (N : ℝ) ≠ 0)
    (prev : TerminalExpression P) (z : Space D) :
    (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
      B.scale (stepPt N (bundleRoom G z) k (prev.eval z)) := by
  apply mixed_ext
  · have h : sLen S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (stepExprsX (P := P) B G R hR N k prev (Fin.castAdd
          (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))
          (0 : Fin 1))).eval z := rfl
    rw [h, stepX_len B G R hR N k hN prev z]
    simp only [StepBox.scale, sLen_mk, sLen_stepPt, bundleLen]
  · have h : sSl S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.castAdd
          (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))
          (0 : Fin 1)))).eval z := rfl
    rw [h, stepX_slope B G R hR N k hN prev z]
    simp only [StepBox.scale, sSl_mk, sSl_stepPt, bundleSlope]
  · have h : sE S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (fun j => (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1
          (Fin.natAdd 1 (Fin.castAdd
            (S.right.count + (1 + S.ordinaryDimension)) j)))).eval z) := rfl
    rw [h]
    funext j
    rw [stepX_left B G R hR N k prev z j]
    have hexp : -((S.left.intercept j : ℝ) * G.LE.eval z +
        (S.left.slope j : ℝ) * G.WE.eval z) * ((k : ℝ) / (N : ℝ)) =
        ((rateLeftX (P := P) G N k j)).eval z := by
      rw [rateLeftX_eval (P := P) G N k z j]
      ring
    simp only [StepBox.scale, sE_mk, sE_stepPt, bundleLeft, bundleLen,
      bundleSlope, Pi.smul_apply, smul_eq_mul, hexp]
    ring
  · have h : sH S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (fun j => (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1
          (Fin.natAdd 1 (Fin.natAdd S.left.count
            (Fin.castAdd (1 + S.ordinaryDimension) j))))).eval z) := rfl
    rw [h]
    funext j
    rw [stepX_right B G R hR N k prev z j]
    have hexp : -((S.right.intercept j : ℝ) * G.LE.eval z +
        (S.right.slope j : ℝ) * G.WE.eval z) *
        (1 - ((k : ℝ) + 1) / (N : ℝ)) =
        ((rateRightX (P := P) G N k j)).eval z := by
      rw [rateRightX_eval (P := P) G N k z j]
      ring
    simp only [StepBox.scale, sH_mk, sH_stepPt, bundleRight, bundleLen,
      bundleSlope, Pi.smul_apply, smul_eq_mul, hexp]
    ring
  · have h : sIn S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1 (Fin.natAdd 1
          (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.castAdd
            S.ordinaryDimension (0 : Fin 1))))))).eval z := rfl
    rw [h, stepX_input B G R hR N k prev z]
    simp only [StepBox.scale, sIn_mk, sIn_stepPt]
  · have h : sPar S (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
        (fun j => (stepExprsX (P := P) B G R hR N k prev (Fin.natAdd 1
          (Fin.natAdd 1 (Fin.natAdd S.left.count
            (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))).eval z) := rfl
    rw [h]
    funext j
    rw [stepX_param B G R hR N k prev z j]
    simp only [StepBox.scale, sPar_mk, sPar_stepPt, bundleParam,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring

/-! ## Chain regularity -/

theorem stepExprsX_regular (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (prev : TerminalExpression P) (z : Space D)
    (hG : BundleReg G z) (hprev : prev.RegularAt z)
    (hRL : ∀ j, (fun _ : Fin 1 => ((rateLeftX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius)
    (hRR : ∀ j, (fun _ : Fin 1 => ((rateRightX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius)
    (i) : ((stepExprsX (P := P) B G R hR N k prev i)).RegularAt z := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
    (Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
      (Fin.addCases (fun _ => ?_) (fun _ => ?_))))) i
  · simp only [stepExprsX, Fin.addCases_left]
    exact lenX_regular B G.LE N z hG.len
  · simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
    exact slopeX_regular B G.WE N z hG.slope
  · simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
    exact leftX_regular B G R hR N k z _ hG
      (decayLeftX_regular G R hR N k z _ hG (hRL _))
  · simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
    exact rightX_regular B G R hR N k z _ hG
      (decayRightX_regular G R hR N k z _ hG (hRR _))
  · simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
    exact inputX_regular B prev z hprev
  · simp only [stepExprsX, Fin.addCases_right, Fin.addCases_left]
    exact paramX_regular B (G.PE _) _ z (hG.param _)

/-- One bundle step as an expression. -/
def stepNextX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (prev : TerminalExpression P) : TerminalExpression P :=
  .analytic _ B.op (stepExprsX (P := P) B G R hR N k prev)

theorem stepNextX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (hN : (N : ℝ) ≠ 0)
    (prev : TerminalExpression P) (z : Space D) :
    ((stepNextX (P := P) B G R hR N k prev)).eval z =
      B.op.value (B.scale (stepPt N (bundleRoom G z) k (prev.eval z))) := by
  have h : (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
      B.scale (stepPt N (bundleRoom G z) k (prev.eval z)) :=
    stepExprsX_pt B G R hR N k hN prev z
  simp only [stepNextX, TerminalExpression.eval, h]

theorem stepNextX_regular (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (hN : (N : ℝ) ≠ 0)
    (prev : TerminalExpression P) (z : Space D) (hG : BundleReg G z)
    (hprev : prev.RegularAt z)
    (hRL : ∀ j, (fun _ : Fin 1 => ((rateLeftX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius)
    (hRR : ∀ j, (fun _ : Fin 1 => ((rateRightX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius)
    (hball : B.scale (stepPt N (bundleRoom G z) k (prev.eval z)) ∈
      Metric.ball B.op.center B.op.radius) :
    ((stepNextX (P := P) B G R hR N k prev)).RegularAt z := by
  refine ⟨stepExprsX_regular B G R hR N k prev z hG hprev hRL hRR, ?_⟩
  have h : (fun i => (stepExprsX (P := P) B G R hR N k prev i).eval z) =
      B.scale (stepPt N (bundleRoom G z) k (prev.eval z)) :=
    stepExprsX_pt B G R hR N k hN prev z
  rw [h]
  exact hball

/-! ## Iterated transfer expressions -/

/-- The `k`-th sample as a nested bundle expression. -/
def iterExprX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N : ℕ) : (k : ℕ) → TerminalExpression P
  | 0 => G.IE
  | k + 1 => stepNextX (P := P) B G R hR N k (iterExprX B G R hR N k)

theorem iterExprX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N : ℕ) (hN : (N : ℝ) ≠ 0) (z : Space D) (k : ℕ) :
    ((iterExprX (P := P) B G R hR N k)).eval z =
      stepIter B N (bundleRoom G z) k := by
  induction k with
  | zero =>
      simp only [iterExprX, stepIter, bundleInput]
  | succ k ih =>
      have e1 : ((iterExprX (P := P) B G R hR N (k + 1))).eval z =
          ((stepNextX (P := P) B G R hR N k
            ((iterExprX (P := P) B G R hR N k)))).eval z := rfl
      rw [e1, stepNextX_eval (P := P) B G R hR N k hN
        ((iterExprX (P := P) B G R hR N k)) z, ih, StepBox.op_value_scale,
        show stepIter B N (bundleRoom G z) (k + 1) = B.map
          (stepPt N (bundleRoom G z) k (stepIter B N (bundleRoom G z) k))
          from rfl]

theorem iterExprX_regular (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N : ℕ) (hN : (N : ℝ) ≠ 0) (z : Space D) (k : ℕ)
    (hG : BundleReg G z)
    (hRb : ∀ l, l ≤ k → (∀ j, (fun _ : Fin 1 =>
        ((rateLeftX (P := P) G N l j)).eval z) ∈
        Metric.ball (expOp R hR).center (expOp R hR).radius) ∧
      (∀ j, (fun _ : Fin 1 => ((rateRightX (P := P) G N l j)).eval z) ∈
        Metric.ball (expOp R hR).center (expOp R hR).radius))
    (hball : ∀ j, j ≤ k → B.scale (stepPt N (bundleRoom G z) j
      (((iterExprX (P := P) B G R hR N j)).eval z)) ∈
      Metric.ball B.op.center B.op.radius) :
    ((iterExprX (P := P) B G R hR N k)).RegularAt z := by
  induction k with
  | zero =>
      simp only [iterExprX]
      exact hG.input
  | succ k ih =>
      have e1 : (iterExprX (P := P) B G R hR N (k + 1))
          = stepNextX (P := P) B G R hR N k
            (iterExprX (P := P) B G R hR N k) := rfl
      rw [e1]
      exact stepNextX_regular B G R hR N k hN _ z hG
        (ih (fun l hl => hRb l (le_trans hl (Nat.le_succ _)))
          (fun j hj => hball j (le_trans hj (Nat.le_succ _))))
        (fun j => ((hRb k (Nat.le_succ k)).1 j))
        (fun j => ((hRb k (Nat.le_succ k)).2 j))
        (hball k (Nat.le_succ k))

/-! ## Rate margins -/

def mRateLNeg (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  negOne (.mul ((rateLeftX (P := P) G N k j)) (.constant R⁻¹))

def mRateLPos (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  posOne (.mul ((rateLeftX (P := P) G N k j)) (.constant R⁻¹))

def mRateRNeg (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  negOne (.mul ((rateRightX (P := P) G N k j)) (.constant R⁻¹))

def mRateRPos (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  posOne (.mul ((rateRightX (P := P) G N k j)) (.constant R⁻¹))

theorem mRateLNeg_eval (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((mRateLNeg (P := P) G R N k j)).eval z = 1 + -1 *
      (((rateLeftX (P := P) G N k j)).eval z * R⁻¹) := by
  simp only [mRateLNeg, negOne_eval, TerminalExpression.eval]

theorem mRateLPos_eval (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((mRateLPos (P := P) G R N k j)).eval z = 1 +
      (((rateLeftX (P := P) G N k j)).eval z * R⁻¹) := by
  simp only [mRateLPos, posOne_eval, TerminalExpression.eval]

theorem mRateRNeg_eval (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((mRateRNeg (P := P) G R N k j)).eval z = 1 + -1 *
      (((rateRightX (P := P) G N k j)).eval z * R⁻¹) := by
  simp only [mRateRNeg, negOne_eval, TerminalExpression.eval]

theorem mRateRPos_eval (G : StepBundle P S) (R : ℝ) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((mRateRPos (P := P) G R N k j)).eval z = 1 +
      (((rateRightX (P := P) G N k j)).eval z * R⁻¹) := by
  simp only [mRateRPos, posOne_eval, TerminalExpression.eval]

/-- Positive rate margins put the rate in the exp-operation ball. -/
theorem rateBallX (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count)
    (h0 : 0 < ((mRateLNeg (P := P) G R N k j)).eval z)
    (h1 : 0 < ((mRateLPos (P := P) G R N k j)).eval z) :
    (fun _ : Fin 1 => ((rateLeftX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius := by
  rw [mRateLNeg_eval (P := P) G R N k z j] at h0
  rw [mRateLPos_eval (P := P) G R N k z j] at h1
  have habs : |(((rateLeftX (P := P) G N k j)).eval z) * R⁻¹| < 1 :=
    abs_lt_one_of_pairs _ h0 h1
  have hRabs : |(((rateLeftX (P := P) G N k j)).eval z)| < R := by
    have e : |(((rateLeftX (P := P) G N k j)).eval z) * R⁻¹| =
        |(((rateLeftX (P := P) G N k j)).eval z)| / R := by
      rw [abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
    rw [e, div_lt_one hR] at habs
    exact habs
  rw [expOp_mem R hR]
  simpa using hRabs

/-- Positive rate margins put the right rate in the exp-operation ball. -/
theorem rateBallRX (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count)
    (h0 : 0 < ((mRateRNeg (P := P) G R N k j)).eval z)
    (h1 : 0 < ((mRateRPos (P := P) G R N k j)).eval z) :
    (fun _ : Fin 1 => ((rateRightX (P := P) G N k j)).eval z) ∈
      Metric.ball (expOp R hR).center (expOp R hR).radius := by
  rw [mRateRNeg_eval (P := P) G R N k z j] at h0
  rw [mRateRPos_eval (P := P) G R N k z j] at h1
  have habs : |(((rateRightX (P := P) G N k j)).eval z) * R⁻¹| < 1 :=
    abs_lt_one_of_pairs _ h0 h1
  have hRabs : |(((rateRightX (P := P) G N k j)).eval z)| < R := by
    have e : |(((rateRightX (P := P) G N k j)).eval z) * R⁻¹| =
        |(((rateRightX (P := P) G N k j)).eval z)| / R := by
      rw [abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
    rw [e, div_lt_one hR] at habs
    exact habs
  rw [expOp_mem R hR]
  simpa using hRabs

/-! ## Substituted block values -/

theorem subLenX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sLen S (B.scale (stepPt N (bundleRoom G z) k w)) =
      G.LE.eval z / N / B.wL := by
  simp only [StepBox.scale, sLen_mk, sLen_stepPt, bundleLen]

theorem subSlopeX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sSl S (B.scale (stepPt N (bundleRoom G z) k w)) =
      G.WE.eval z / N / B.wW := by
  simp only [StepBox.scale, sSl_mk, sSl_stepPt, bundleSlope]

theorem subLeftX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.left.count) :
    sE S (B.scale (stepPt N (bundleRoom G z) k w)) j =
      B.wE⁻¹ * ((G.EE j).eval z * Real.exp (-((S.left.intercept j : ℝ) *
        G.LE.eval z + (S.left.slope j : ℝ) * G.WE.eval z) *
        ((k : ℝ) / (N : ℝ)))) := by
  simp only [StepBox.scale, sE_mk, sE_stepPt, bundleLeft, bundleLen,
    bundleSlope, Pi.smul_apply, smul_eq_mul]

theorem subRightX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.right.count) :
    sH S (B.scale (stepPt N (bundleRoom G z) k w)) j =
      B.wE⁻¹ * ((G.HE j).eval z * Real.exp (-((S.right.intercept j : ℝ) *
        G.LE.eval z + (S.right.slope j : ℝ) * G.WE.eval z) *
        (1 - ((k : ℝ) + 1) / (N : ℝ)))) := by
  simp only [StepBox.scale, sH_mk, sH_stepPt, bundleRight, bundleLen,
    bundleSlope, Pi.smul_apply, smul_eq_mul]

theorem subInputX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sIn S (B.scale (stepPt N (bundleRoom G z) k w)) =
      (w - S.stateCenter) / B.wZ := by
  simp only [StepBox.scale, sIn_mk, sIn_stepPt]

theorem subParamX (B : StepBox S) (G : StepBundle P S) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    sPar S (B.scale (stepPt N (bundleRoom G z) k w)) j =
      B.wP⁻¹ * ((G.PE j).eval z - S.parameterCenter j) := by
  simp only [StepBox.scale, sPar_mk, sPar_stepPt, bundleParam,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-! ## Pair margins over the bundle -/

def mLenNegX (B : StepBox S) (G : StepBundle P S) (N : ℕ) :
    TerminalExpression P := negOne (lenX (P := P) B G.LE N)

def mLenPosX (B : StepBox S) (G : StepBundle P S) (N : ℕ) :
    TerminalExpression P := posOne (lenX (P := P) B G.LE N)

def mSlopeNegX (B : StepBox S) (G : StepBundle P S) (N : ℕ) :
    TerminalExpression P := negOne (slopeX (P := P) B G.WE N)

def mSlopePosX (B : StepBox S) (G : StepBundle P S) (N : ℕ) :
    TerminalExpression P := posOne (slopeX (P := P) B G.WE N)

def mLeftNegX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.left.count) : TerminalExpression P :=
  negOne (leftX (P := P) B G R hR N k j)

def mLeftPosX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.left.count) : TerminalExpression P :=
  posOne (leftX (P := P) B G R hR N k j)

def mRightNegX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.right.count) : TerminalExpression P :=
  negOne (rightX (P := P) B G R hR N k j)

def mRightPosX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (j : Fin S.right.count) : TerminalExpression P :=
  posOne (rightX (P := P) B G R hR N k j)

def mInputNegX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) : TerminalExpression P :=
  negOne (inputX (P := P) B ((iterExprX (P := P) B G R hR N k)))

def mInputPosX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) : TerminalExpression P :=
  posOne (inputX (P := P) B ((iterExprX (P := P) B G R hR N k)))

def mParamNegX (B : StepBox S) (G : StepBundle P S)
    (j : Fin S.ordinaryDimension) : TerminalExpression P :=
  negOne (paramX (P := P) B (G.PE j) (S.parameterCenter j))

def mParamPosX (B : StepBox S) (G : StepBundle P S)
    (j : Fin S.ordinaryDimension) : TerminalExpression P :=
  posOne (paramX (P := P) B (G.PE j) (S.parameterCenter j))

theorem mLenNegX_eval (B : StepBox S) (G : StepBundle P S) (N : ℕ)
    (z : Space D) :
    ((mLenNegX (P := P) B G N)).eval z =
      1 + -1 * (lenX (P := P) B G.LE N).eval z := by
  simp only [mLenNegX, negOne_eval]

theorem mLenPosX_eval (B : StepBox S) (G : StepBundle P S) (N : ℕ)
    (z : Space D) :
    ((mLenPosX (P := P) B G N)).eval z =
      1 + (lenX (P := P) B G.LE N).eval z := by
  simp only [mLenPosX, posOne_eval]

theorem mSlopeNegX_eval (B : StepBox S) (G : StepBundle P S) (N : ℕ)
    (z : Space D) :
    ((mSlopeNegX (P := P) B G N)).eval z =
      1 + -1 * (slopeX (P := P) B G.WE N).eval z := by
  simp only [mSlopeNegX, negOne_eval]

theorem mSlopePosX_eval (B : StepBox S) (G : StepBundle P S) (N : ℕ)
    (z : Space D) :
    ((mSlopePosX (P := P) B G N)).eval z =
      1 + (slopeX (P := P) B G.WE N).eval z := by
  simp only [mSlopePosX, posOne_eval]

theorem mLeftNegX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) (j : Fin S.left.count) :
    ((mLeftNegX (P := P) B G R hR N k j)).eval z =
      1 + -1 * (leftX (P := P) B G R hR N k j).eval z := by
  simp only [mLeftNegX, negOne_eval]

theorem mLeftPosX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) (j : Fin S.left.count) :
    ((mLeftPosX (P := P) B G R hR N k j)).eval z =
      1 + (leftX (P := P) B G R hR N k j).eval z := by
  simp only [mLeftPosX, posOne_eval]

theorem mRightNegX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) (j : Fin S.right.count) :
    ((mRightNegX (P := P) B G R hR N k j)).eval z =
      1 + -1 * (rightX (P := P) B G R hR N k j).eval z := by
  simp only [mRightNegX, negOne_eval]

theorem mRightPosX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) (j : Fin S.right.count) :
    ((mRightPosX (P := P) B G R hR N k j)).eval z =
      1 + (rightX (P := P) B G R hR N k j).eval z := by
  simp only [mRightPosX, posOne_eval]

theorem mInputNegX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) :
    ((mInputNegX (P := P) B G R hR N k)).eval z = 1 + -1 *
      (inputX (P := P) B ((iterExprX (P := P) B G R hR N k))).eval z := by
  simp only [mInputNegX, negOne_eval]

theorem mInputPosX_eval (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N k : ℕ) (z : Space D) :
    ((mInputPosX (P := P) B G R hR N k)).eval z = 1 +
      (inputX (P := P) B ((iterExprX (P := P) B G R hR N k))).eval z := by
  simp only [mInputPosX, posOne_eval]

theorem mParamNegX_eval (B : StepBox S) (G : StepBundle P S)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    ((mParamNegX (P := P) B G j)).eval z =
      1 + -1 * (paramX (P := P) B (G.PE j) (S.parameterCenter j)).eval z := by
  simp only [mParamNegX, negOne_eval]

theorem mParamPosX_eval (B : StepBox S) (G : StepBundle P S)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    ((mParamPosX (P := P) B G j)).eval z =
      1 + (paramX (P := P) B (G.PE j) (S.parameterCenter j)).eval z := by
  simp only [mParamPosX, posOne_eval]

/-- Positive pair margins put the substituted scaled arguments in the ball. -/
theorem substBallX (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R)
    (N k : ℕ) (hN : (N : ℝ) ≠ 0) (z : Space D)
    (hL : 0 < ((mLenNegX (P := P) B G N)).eval z ∧
      0 < ((mLenPosX (P := P) B G N)).eval z)
    (hW : 0 < ((mSlopeNegX (P := P) B G N)).eval z ∧
      0 < ((mSlopePosX (P := P) B G N)).eval z)
    (hE : ∀ j, 0 < ((mLeftNegX (P := P) B G R hR N k j)).eval z ∧
      0 < ((mLeftPosX (P := P) B G R hR N k j)).eval z)
    (hH : ∀ j, 0 < ((mRightNegX (P := P) B G R hR N k j)).eval z ∧
      0 < ((mRightPosX (P := P) B G R hR N k j)).eval z)
    (hZ : 0 < ((mInputNegX (P := P) B G R hR N k)).eval z ∧
      0 < ((mInputPosX (P := P) B G R hR N k)).eval z)
    (hP : ∀ j, 0 < ((mParamNegX (P := P) B G j)).eval z ∧
      0 < ((mParamPosX (P := P) B G j)).eval z) :
    B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z)) ∈
      Metric.ball B.op.center B.op.radius := by
  have hc : B.op.center = 0 := rfl
  have hr : B.op.radius = 1 := rfl
  rw [hc, hr, Metric.mem_ball, dist_zero_right, mixed_norm_lt_iff _ one_pos]
  have eL : sLen S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) =
      (lenX (P := P) B G.LE N).eval z := by
    rw [subLenX B G N k _ z, lenX_eval (P := P) B G.LE N hN z]
  have eW : sSl S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) =
      (slopeX (P := P) B G.WE N).eval z := by
    rw [subSlopeX B G N k _ z, slopeX_eval (P := P) B G.WE N hN z]
  have eE : ∀ j, sE S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) j =
      (leftX (P := P) B G R hR N k j).eval z := by
    intro j
    have hexp : -((S.left.intercept j : ℝ) * G.LE.eval z +
        (S.left.slope j : ℝ) * G.WE.eval z) * ((k : ℝ) / (N : ℝ)) =
        ((rateLeftX (P := P) G N k j)).eval z := by
      rw [rateLeftX_eval (P := P) G N k z j]
      ring
    rw [subLeftX B G N k _ z j, leftX_eval (P := P) B G R hR N k z j, hexp]
    ring
  have eH : ∀ j, sH S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) j =
      (rightX (P := P) B G R hR N k j).eval z := by
    intro j
    have hexp : -((S.right.intercept j : ℝ) * G.LE.eval z +
        (S.right.slope j : ℝ) * G.WE.eval z) *
        (1 - ((k : ℝ) + 1) / (N : ℝ)) =
        ((rateRightX (P := P) G N k j)).eval z := by
      rw [rateRightX_eval (P := P) G N k z j]
      ring
    rw [subRightX B G N k _ z j, rightX_eval (P := P) B G R hR N k z j, hexp]
    ring
  have eZ : sIn S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) =
      (inputX (P := P) B ((iterExprX (P := P) B G R hR N k))).eval z := by
    rw [subInputX B G N k _ z, inputX_eval (P := P) B _ z]
  have eP : ∀ j, sPar S (B.scale (stepPt N (bundleRoom G z) k
      (((iterExprX (P := P) B G R hR N k)).eval z))) j =
      (paramX (P := P) B (G.PE j) (S.parameterCenter j)).eval z := by
    intro j
    rw [subParamX B G N k _ z j, paramX_eval (P := P) B _ _ z]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < 1 + -1 * (lenX (P := P) B G.LE N).eval z := by
      rw [← mLenNegX_eval (P := P) B G N z]
      exact hL.1
    have h1 : 0 < 1 + (lenX (P := P) B G.LE N).eval z := by
      rw [← mLenPosX_eval (P := P) B G N z]
      exact hL.2
    rw [eL]
    exact abs_lt_one_of_pairs _ h0 h1
  · have h0 : 0 < 1 + -1 * (slopeX (P := P) B G.WE N).eval z := by
      rw [← mSlopeNegX_eval (P := P) B G N z]
      exact hW.1
    have h1 : 0 < 1 + (slopeX (P := P) B G.WE N).eval z := by
      rw [← mSlopePosX_eval (P := P) B G N z]
      exact hW.2
    rw [eW]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hE j
    have h0 : 0 < 1 + -1 * (leftX (P := P) B G R hR N k j).eval z := by
      rw [← mLeftNegX_eval (P := P) B G R hR N k z j]
      exact hj0
    have h1 : 0 < 1 + (leftX (P := P) B G R hR N k j).eval z := by
      rw [← mLeftPosX_eval (P := P) B G R hR N k z j]
      exact hj1
    rw [Real.norm_eq_abs, eE j]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hH j
    have h0 : 0 < 1 + -1 * (rightX (P := P) B G R hR N k j).eval z := by
      rw [← mRightNegX_eval (P := P) B G R hR N k z j]
      exact hj0
    have h1 : 0 < 1 + (rightX (P := P) B G R hR N k j).eval z := by
      rw [← mRightPosX_eval (P := P) B G R hR N k z j]
      exact hj1
    rw [Real.norm_eq_abs, eH j]
    exact abs_lt_one_of_pairs _ h0 h1
  · have h0 : 0 < 1 + -1 *
        (inputX (P := P) B ((iterExprX (P := P) B G R hR N k))).eval z := by
      rw [← mInputNegX_eval (P := P) B G R hR N k z]
      exact hZ.1
    have h1 : 0 < 1 +
        (inputX (P := P) B ((iterExprX (P := P) B G R hR N k))).eval z := by
      rw [← mInputPosX_eval (P := P) B G R hR N k z]
      exact hZ.2
    rw [eZ]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hP j
    have h0 : 0 < 1 + -1 *
        (paramX (P := P) B (G.PE j) (S.parameterCenter j)).eval z := by
      rw [← mParamNegX_eval (P := P) B G z j]
      exact hj0
    have h1 : 0 < 1 +
        (paramX (P := P) B (G.PE j) (S.parameterCenter j)).eval z := by
      rw [← mParamPosX_eval (P := P) B G z j]
      exact hj1
    rw [Real.norm_eq_abs, eP j]
    exact abs_lt_one_of_pairs _ h0 h1

/-! ## Transfer capstone -/

/-- The nested expression evaluates to the room transfer at admitted points. -/
theorem iterTransferX (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N : ℕ) (hN : 0 < N) (M : MixedRoom S)
    (x : MixedPoint S) (hx : x ∈ M.domain) (z : Space D)
    (hRoom : bundleRoom G z = x)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hP : M.pSlack ≤ B.wP)
    (hζ : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ 2 * B.wZ) :
    ((iterExprX (P := P) B G R hR N N)).eval z = M.kernel.transfer x := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hbig : ∀ k < N, stepPt N x k (M.solution x ((k : ℝ) / (N : ℝ))) ∈ B.big :=
    fun k hk => stepPt_sample_big M B N hN x hx k hk hL hW hE hP hζ
  have heval := iterExprX_eval B G R hR N hNr z N
  rw [heval, hRoom, stepIter_eq M B N hN x hx hbig N le_rfl]
  exact (stepIter_eq M B N hN x hx hbig N le_rfl).symm.trans
    (transfer_eq_stepIter M B N hN x hx hbig).symm

#print axioms iterExprX_eval
#print axioms iterExprX_regular
#print axioms substBallX
#print axioms iterTransferX

end Hilbert16.TerminalAnnuli
