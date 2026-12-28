import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Record derivatives in the actual inverse neighborhood -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open ContinuousLinearMap
open scoped Topology

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

/-- Differentiate the two inverse identities at an interior image
point to identify the inverse Jacobian at the corrected input.
Source: `05-elimination.tex:184–200,383–400`. -/
theorem inverse_square_derivative (L : Layout C e r) {a order loss : ℕ}
    {scale sourceRadius imageRadius correctionConstant inverseConstant : ℝ}
    {inversePower : ℕ → ℕ}
    (B : PowerInverse (L.square a) (L.anchor a) scale sourceRadius imageRadius
      correctionConstant order loss inversePower inverseConstant)
    (orderPositive : 1 ≤ order) {y : Space (X.n + e)}
    (inside : y ∈ ball (L.square a (L.anchor a)) imageRadius)
    (squareDiff : DifferentiableAt ℝ (L.square a) (B.inverse y)) :
    DifferentiableAt ℝ B.inverse y ∧
    (fderiv ℝ (L.square a) (B.inverse y)).IsInvertible ∧
    (fderiv ℝ (L.square a) (B.inverse y)).inverse = fderiv ℝ B.inverse y := by
  let f := L.square a
  let g := B.inverse
  let D := fderiv ℝ f (g y)
  let K := fderiv ℝ g y
  have imageRoom : ball (f (L.anchor a)) imageRadius ∈ 𝓝 y := isOpen_ball.mem_nhds inside
  have gDiff : DifferentiableAt ℝ g y :=
    (B.smooth.contDiffAt imageRoom).differentiableAt
      (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_one.trans_le orderPositive)))
  have hit : f (g y) = y := B.right_inverse y inside
  have atHit : HasFDerivAt g K (f (g y)) := by
    rw [hit]
    exact gDiff.hasFDerivAt
  have right : (f ∘ g) =ᶠ[𝓝 y] id := by
    filter_upwards [imageRoom] with v hv
    exact B.right_inverse v hv
  have left : (g ∘ f) =ᶠ[𝓝 (g y)] id := by
    have sourceRoom : ball (L.anchor a) sourceRadius ∈ 𝓝 (g y) :=
      isOpen_ball.mem_nhds (B.maps_to y inside)
    have imageAt : ball (f (L.anchor a)) imageRadius ∈ 𝓝 (f (g y)) := hit.symm ▸ imageRoom
    filter_upwards [sourceRoom, squareDiff.continuousAt.preimage_mem_nhds imageAt] with x hx hfx
    exact B.left_inverse x hx hfx
  have rightLinear : D ∘L K = .id ℝ (Space (X.n + e)) :=
    ((squareDiff.hasFDerivAt.comp y gDiff.hasFDerivAt).congr_of_eventuallyEq right.symm).unique
      (hasFDerivAt_id y)
  have leftLinear : K ∘L D = .id ℝ (Space (X.n + e)) :=
    ((atHit.comp (g y) squareDiff.hasFDerivAt).congr_of_eventuallyEq left.symm).unique
      (hasFDerivAt_id (g y))
  exact ⟨gDiff, IsInvertible.of_inverse rightLinear leftLinear, inverse_eq rightLinear leftLinear⟩

/-- At an image point, return the actual record derivative through the
inverse of the actual square map. The exogenous direction has zero
physical block. Source lines `05-elimination.tex:352–383,646–649,943–968`. -/
theorem inverseRecords_eq (L : Layout C e r) {a order loss : ℕ}
    {scale sourceRadius imageRadius correctionConstant inverseConstant : ℝ}
    {inversePower : ℕ → ℕ}
    (B : PowerInverse (L.square a) (L.anchor a) scale sourceRadius imageRadius
      correctionConstant order loss inversePower inverseConstant)
    (orderPositive : 1 ≤ order) {y : Space (X.n + e)}
    (inside : y ∈ ball (L.square a (L.anchor a)) imageRadius)
    (squareDiff : DifferentiableAt ℝ (L.square a) (B.inverse y))
    (outputDiff : DifferentiableAt ℝ (L.output a) (B.inverse y)) :
    let pack := (appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap
    let D := fderiv ℝ (L.square a) (B.inverse y)
    L.inverseRecords a B.inverse y =
      fderiv ℝ (L.output a) (B.inverse y) ∘L (D.inverse ∘L (pack ∘L inr ℝ (Space X.n) (Space e))) := by
  let f := L.square a
  let g := B.inverse
  let D := fderiv ℝ f (g y)
  let K := fderiv ℝ g y
  obtain ⟨gDiff, _, inverseLinear⟩ :=
    L.inverse_square_derivative B orderPositive inside squareDiff
  change D.inverse = K at inverseLinear
  let pack := (appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap
  let insert (v : Space e) := Fin.append (CleanRoom.sourceBlock y) v
  let v₀ := CleanRoom.unknownBlock y
  have fixedBase : insert v₀ = y := (Fin.appendEquiv X.n e).apply_symm_apply y
  have insertDiff : HasFDerivAt insert (pack ∘L inr ℝ (Space X.n) (Space e)) v₀ :=
    pack.hasFDerivAt.comp v₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (CleanRoom.sourceBlock y) v₀)
  have gAtInsert : HasFDerivAt g K (insert v₀) := by
    rw [fixedBase]
    exact gDiff.hasFDerivAt
  have recordAtInsert : HasFDerivAt (L.output a) (fderiv ℝ (L.output a) (g y)) (g (insert v₀)) := by
    rw [fixedBase]
    exact outputDiff.hasFDerivAt
  change fderiv ℝ (fun v => L.output a (g (insert v))) v₀ =
    fderiv ℝ (L.output a) (g y) ∘L (D.inverse ∘L (pack ∘L inr ℝ (Space X.n) (Space e)))
  rw [inverseLinear]
  exact (recordAtInsert.comp v₀ (gAtInsert.comp v₀ insertDiff)).fderiv

#print axioms inverse_square_derivative
#print axioms inverseRecords_eq

end Hilbert16.CleanRoom.Layout
