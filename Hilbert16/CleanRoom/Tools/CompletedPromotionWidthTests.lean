import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedCorrectedSensitivity
import Hilbert16.CleanRoom.Tools.CompletedLogSensitivity
import Hilbert16.CleanRoom.Tools.CompletedWidthLogBound
/-! # Growth and the direct tests of a corrected promotion width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {w : StageWidth X}

/-- A finite increasing chain starting at a nonzero exponent
coordinate has the intrinsic logarithmic bound for the actual
regular width. An empty chain needs no exponent test. -/
theorem Regular.chain_log_growth (reg : w.Regular X) (node : Fin r ↪o Fin X.m)
    (first : ∀ i : Fin r, i.val = 0 → w.exponent (node i) ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      X.field.scale (X.anchors.point a) (node i) ≤ K * (1 + |Real.log (w.current X (X.anchors.point a))|) := by
  cases r with
  | zero =>
    exact ⟨1,one_pos,Eventually.of_forall fun _ i => Fin.elim0 i⟩
  | succ r =>
    obtain ⟨K,hK,bound⟩ := reg.scale_log_tail (node 0) (first 0 rfl)
    exact ⟨K,hK,bound.mono fun a h i => h (node i) (node.monotone (Fin.zero_le i))⟩

/-- The optional relative correction leaves the normalized ratio
unchanged. The margin is one for the original width and one half
when a relative correction is present. -/
theorem corrected_ratio_option (reg : w.Regular X) (v : Option X.Expression)
    (correction : Correction X v) (calculus : Packages.FormulaPacketClosure source)
    (ξ : Fin (X.n+X.k)) (node : Fin r ↪o Fin X.m) :
    let direct (v : StageWidth X) a := fderiv ℝ (Real.log ∘ v.current X) (X.anchors.point a) (Pi.single ξ 1)
    let size a := ∏ i, X.field.scale (X.anchors.point a) (node i)
    (Tendsto (fun a => |direct (w.corrected v) a| / size a) atTop (𝓝 1) ↔
      Tendsto (fun a => |direct w a| / size a) atTop (𝓝 1)) ∧
    ((∀ᶠ a in atTop, 1 ≤ |direct w a|) →
      ∀ᶠ a in atTop, (if v.isSome then 1/2 else 1) ≤ |direct (w.corrected v) a|) := by
  cases v with
  | none => exact ⟨Iff.rfl,fun h => h⟩
  | some f => exact corrected_chain_ratio reg correction calculus ξ node

/-- Combining the normalized derivative of the opening width with its
actual relative correction gives all the numerical reference tests
required for the corrected regular width. -/
theorem corrected_promotion_tests (raw : w.Regular X) (v : Option X.Expression)
    (correction : Correction X v) (reg : (w.corrected v).Regular X)
    (calculus : Packages.FormulaPacketClosure source)
    (ξ z : Fin (X.n+X.k)) (node : Fin r ↪o Fin X.m)
    (first : ∀ i : Fin r, i.val = 0 → w.exponent (node i) ≠ 0)
    (ratio : Tendsto (fun a => |fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single ξ 1)| /
      ∏ i, X.field.scale (X.anchors.point a) (node i)) atTop (𝓝 1))
    (lower : ∀ᶠ a in atTop, 1 ≤ |fderiv ℝ (Real.log ∘ w.current X) (X.anchors.point a) (Pi.single ξ 1)|) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      X.field.scale (X.anchors.point a) (node i) ≤ K * (1 + |Real.log ((w.corrected v).current X (X.anchors.point a))|)) ∧
    Tendsto (fun a => |fderiv ℝ (Real.log ∘ (w.corrected v).current X) (X.anchors.point a) (Pi.single ξ 1)| /
      ∏ i, X.field.scale (X.anchors.point a) (node i)) atTop (𝓝 1) ∧
    LogSensitivity X (w.corrected v) ξ z (if v.isSome then 1/2 else 1) := by
  obtain ⟨same,margin⟩ := corrected_ratio_option raw v correction calculus ξ node
  have coeff : (w.corrected v).exponent = w.exponent := by cases v <;> rfl
  have growth := reg.chain_log_growth node (fun i h => by rw [coeff]; exact first i h)
  have limit := same.mpr ratio
  exact ⟨growth,limit,reg.log_sensitivity_of_ratio calculus ξ z node _ limit growth (margin lower)⟩

#print axioms Regular.chain_log_growth
#print axioms corrected_ratio_option
#print axioms corrected_promotion_tests

end Hilbert16.CleanRoom.Width
