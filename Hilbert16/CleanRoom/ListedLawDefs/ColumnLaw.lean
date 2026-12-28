import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Definitions of safe columns read on the real input

The definitions of `Hilbert16.CleanRoom.Calculus.ColumnLaw` which the law of a list reads: the column windows, slow
real curves at a column, the curves met by a set of real inputs, and column growth. They stand below the joint law
(`Hilbert16.CleanRoom.JointLaw`); the theorems about them stay in `Hilbert16.CleanRoom.Calculus.ColumnLaw`.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`; `08-mixed.tex:579–644,1285–1297`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The columns read together with `u`: `u` itself and the entering windows about it of the bands whose
exceptional constant is not paid by their scale. Source: `03-separation.tex:157–169`. -/
def ColumnWindow {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} (T : PacketTest F n₁ b₁ R₁)
    (Cw u v : ℝ) : Prop :=
  v = u ∨ ∃ (j : Fin m) (_ : 0 < j.val),
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
        T.path.enteringExceptional j ∧
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ v - T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        Cw * Real.log (2 + T.path.enteringExceptional j)

/-- The real inputs which a column `u` reads, band by band: the input at `u` lies in the good set of the column
(`Good none`), and at the given times on the entering window about `u` of every band whose exceptional constant is not
paid by its scale, the input lies in the good set of that band (`Good (some j)`). A good set of a band need not hold on
the windows of the other bands. Source: `03-separation.tex:155–169`; `02-flags.tex:852–877`. -/
structure GoodWindows {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} (T : PacketTest F n₁ b₁ R₁) (Cw : ℝ)
    (times : Set ℝ) (input : ℝ → Space (n + k)) (Good : Option (Fin m) → Set (Space (n + k))) (u : ℝ) : Prop where
  column : input u ∈ Good none
  window : ∀ (j : Fin m) (_ : 0 < j.val),
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) < T.path.enteringExceptional j →
    ∀ v ∈ times, |T.path.referenceLog ⟨j.val - 1, by omega⟩ v - T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
      Cw * Real.log (2 + T.path.enteringExceptional j) → input v ∈ Good (some j)

/-- A slow real curve in a chart over a free path, at one column. It need not be the restriction of a
holomorphic test on a fixed strip. The path carries the real backgrounds of the chart along the curve.
Source: `04-calculus.tex:36–57,101–127`. -/
structure RealCurveAt (C : PacketCore Tag F n b) (P : FreePath F) (x : ℝ → Space n) (box : Set (ComplexSpace n))
    (order : ℕ) (bound : ℝ) (u : ℝ) : Prop where
  smooth : ContDiffAt ℝ order x u
  inside : complexify (x u) ∈ box
  jets : ∀ a, 0 < a → a ≤ order → ‖iteratedDeriv a x u‖ ≤ bound
  real_room : freePathInput P x u ∈ C.realDomain
  background : P.referenceBackground u = C.realBackgroundFunction (freePathInput P x u)

/-- Every slow real curve meets the sets of its free path in each interval of the given length far along the
path, band by band: the column in the set of the column, and on the entering window of each band the set of that band.
The curve is read near the interval only.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`; `08-mixed.tex:606–644,1285–1297`. -/
def MeetsCurves (C : PacketCore Tag F n b) (Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space (n + k)))
    (near : Set (ComplexSpace n)) (order : ℕ) (length Cw : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
    order ≤ R₁.jetOrder → order ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
    ∀ (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near → ∀ M : ℝ,
      ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (x : ℝ → Space n) (a : ℝ),
        (A.test i).geometry.commonStart < a - length →
        (∀ u ∈ Icc (a - length) (a + 2 * length),
          far.Ready (A.test i).path u ∧ RealCurveAt C (A.test i).path x box order M u) →
        ∃ u ∈ Icc a (a + length), GoodWindows (A.test i) Cw (Icc (a - length) (a + 2 * length))
          (freePathInput (A.test i).path x) (Good (A.test i).path.freeLog) u

/-- The raws of a request have no exceptional growth at a point.
Source: `03-separation.tex:149–172`. -/
structure ColumnGrowth {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (R : PacketRequest m n k b) (E : PacketEvaluation C T) (K : ℝ) (z : ℂ) : Prop where
  raw : ∀ sign (j : Fin m) (α : Space j.val), ∀ word ∈ R.derivatives,
    z ∈ (T.geometry.room sign j).belowSide → T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      z ∈ E.domain sign ⟨j.castSucc, α⟩ →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤ K * ((T.geometry.determination sign j).scale j z).re
  background : ∀ sign (j : Fin m) (α : Space j.val) l, RequestedBackgroundLabel R sign j α l →
    ∀ word ∈ R.derivatives, z ∈ (T.geometry.room sign j).belowSide →
      T.BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z → z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
      logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

end Hilbert16.CleanRoom
