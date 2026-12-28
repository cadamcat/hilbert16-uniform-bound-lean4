import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SchurColumn
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PassivePromotionSchur
import Hilbert16.EliminationNumerics.Blocks
/-! # Exact Schur estimates for passive record outputs

In the visible unbounded case the old square and record outputs
are independent of the newly inserted residual. A local inverse
therefore changes no old record when its new residual image varies.
Source: `05-elimination.tex:233–249,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- On an inverse ball of a product square, the derivative of the
old record output in the independent residual image is zero. -/
theorem Layout.inverseRecords_eq_zero_of_product {a order loss : ℕ}
    {scale sourceRadius imageRadius correctionConstant inverseConstant : ℝ} {inversePower : ℕ → ℕ}
    (B : PowerInverse (L.square a) (L.anchor a) scale sourceRadius imageRadius correctionConstant order loss
      inversePower inverseConstant)
    (room : ball (L.anchor a) sourceRadius ⊆ L.domain a)
    (f : Space Y.n → Space Y.n) (g : Space Y.n → Space r)
    (square : ∀ z ∈ L.domain a, L.square a z = Fin.append (f (Elimination.sourceBlock z)) (Elimination.unknownBlock z))
    (records : ∀ z ∈ L.domain a, L.output a z = g (Elimination.sourceBlock z))
    {y : Space (Y.n+e)} (inside : y ∈ ball (L.square a (L.anchor a)) imageRadius) :
    L.inverseRecords a B.inverse y = 0 := by
  let x := B.inverse y
  let u := Elimination.sourceBlock x
  let ins : Space e → Space (Y.n+e) := fun v => Fin.append u v
  have actual := (square x (room (B.maps_to y inside))).symm.trans (B.right_inverse y inside)
  have low : f u = Elimination.sourceBlock y := by simpa only [sourceBlock_append] using congrArg Elimination.sourceBlock actual
  have extra : Elimination.unknownBlock x = Elimination.unknownBlock y := by simpa only [unknownBlock_append] using congrArg Elimination.unknownBlock actual
  have var : ins (Elimination.unknownBlock y) = x := by
    rw [← extra]
    exact (Fin.appendEquiv Y.n e).apply_symm_apply x
  have continuous_ins : Continuous ins := by
    change Continuous ((appendCoordinates Y.n e) ∘ fun v : Space e => (u,v))
    exact (appendCoordinates Y.n e).continuous.comp (continuous_const.prodMk continuous_id)
  have sourceNear : ∀ᶠ v in 𝓝 (Elimination.unknownBlock y), ins v ∈ ball (L.anchor a) sourceRadius := by
    apply continuous_ins.continuousAt.eventually_mem
    rw [var]
    exact isOpen_ball.mem_nhds (B.maps_to y inside)
  have targetNear : ∀ᶠ v in 𝓝 (Elimination.unknownBlock y), Fin.append (Elimination.sourceBlock y) v ∈
      ball (L.square a (L.anchor a)) imageRadius := by
    have c : Continuous (fun v : Space e => Fin.append (Elimination.sourceBlock y) v) := by
      change Continuous ((appendCoordinates Y.n e) ∘ fun v : Space e => (Elimination.sourceBlock y,v))
      exact (appendCoordinates Y.n e).continuous.comp (continuous_const.prodMk continuous_id)
    apply c.continuousAt.eventually_mem
    have eq : Fin.append (Elimination.sourceBlock y) (Elimination.unknownBlock y) = y :=
      (Fin.appendEquiv Y.n e).apply_symm_apply y
    rw [eq]
    exact isOpen_ball.mem_nhds inside
  have steady : (fun v => L.output a (B.inverse (Fin.append (Elimination.sourceBlock y) v))) =ᶠ[𝓝 (Elimination.unknownBlock y)]
      Function.const (Space e) (g u) := by
    filter_upwards [sourceNear,targetNear] with v src img
    have same : L.square a (ins v) = Fin.append (Elimination.sourceBlock y) v := by
      rw [square _ (room src)]
      simp only [ins,sourceBlock_append,unknownBlock_append,low]
    have left := B.left_inverse (ins v) src (same ▸ img : L.square a (ins v) ∈ _)
    rw [← same,left,records _ (room src)]
    exact congrArg g (sourceBlock_append u v)
  change fderiv ℝ (fun v => L.output a (B.inverse (Fin.append (Elimination.sourceBlock y) v)))
    (Elimination.unknownBlock y) = 0
  rw [steady.fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℝ) (g u) (Elimination.unknownBlock y)).fderiv

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Exact independence gives the required Schur estimate at every
precision from the same existing inverse balls, with arbitrary old
record count. -/
theorem schur_of_passive_records {powers : Powers} {order : ℕ}
    (bounds : L.Bounds R.referenceTransverse order powers none)
    (positive : ∀ᶠ a in atTop, 0 < R.referenceTransverse a)
    (product : ∀ᶠ a in atTop, ∃ (f : Space Y.n → Space Y.n) (g : Space Y.n → Space r),
      (∀ z ∈ L.domain a, L.square a z = Fin.append (f (Elimination.sourceBlock z)) (Elimination.unknownBlock z)) ∧
      ∀ z ∈ L.domain a, L.output a z = g (Elimination.sourceBlock z)) :
    ∀ precision, R.SchurAt powers order precision := by
  intro precision
  cases mode : R.mode with
  | thickness => simp only [SchurAt,mode]
  | promotion d c p ξ =>
    rw [SchurAt,mode]
    obtain ⟨_,r₀,r₁,K,_,hr₀,hr₁,hK,all⟩ := bounds
    refine ⟨r₀,r₁,K,hr₀,hr₁,hK,?_⟩
    filter_upwards [all,positive,product] with a ha hp independent
    obtain ⟨_,room,_,_,_,inv,_⟩ := ha
    obtain ⟨f,g,square,records⟩ := independent
    refine ⟨inv,fun y hy => ?_⟩
    rw [L.inverseRecords_eq_zero_of_product inv room f g square records hy]
    simp only [zero_apply,norm_zero]
    exact mul_nonneg hK.le (pow_nonneg hp.le _)

#print axioms Layout.inverseRecords_eq_zero_of_product
#print axioms schur_of_passive_records

end LiftRequest
end Hilbert16.CleanRoom
