import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationAssembly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
/-! # Affine constraints of the ordinary chart tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators Topology

/-- All real affine equations through the germ that hold on the original
ordinary function also hold on the selected function. -/
def PreservesOrdinaryAffineEquations {n : ℕ} (b : Space n)
    (original selected : ℂ → ComplexSpace n) : Prop :=
  ∀ w : Space n,
    (∀ z, interpolationComplexForm w (original z) = (interpolationRealForm w b : ℂ)) →
    ∀ z, interpolationComplexForm w (selected z) = (interpolationRealForm w b : ℂ)

/-- When both targets come from one ordinary test, the interpolation
equations retain every affine relation of that test.
Source: `04-calculus.tex:695–745,775–784`. -/
theorem originalAuxiliaryInterpolation_preservesAffine
    {n N : ℕ} {b : Space n} (Q : OrdinaryInterpolationRequest n b) (T : OrdinaryTest n b N)
    (z w : ℂ) (height room remainder) (realDomain : (z.re : ℂ) ∈ T.domain)
    {value : ℂ → ComplexSpace n}
    (rows : PreservesInterpolationAffineEquations (originalTrialDatum Q T z height room remainder)
      (T.value w) value) :
    PreservesOrdinaryAffineEquations b T.value value := by
  intro row old
  obtain ⟨valueRow, positiveRows, primaryRow⟩ :=
    originalTrialDatum_affine_inputs Q T z height room remainder realDomain row old
  exact rows row valueRow positiveRows primaryRow (old w)

/-- The selected ordinary test preserves the finite affine constraints and
every globally zero coordinate. Individual return of the original test
makes the germ coordinate zero in the latter case.
Source: `04-calculus.tex:46–57,110–127,695–745`. -/
theorem initialSelectedOrdinary_affine_and_zero
    {m n k N : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {R : PacketRequest (m + 1) n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (i : ι)
    (U : OrdinaryTest n b N) (realDomain : ∀ u : ℝ, (u : ℂ) ∈ U.domain)
    (preserves : PreservesOrdinaryAffineEquations b (A.test i).ordinary.value U.value) :
    (∀ j : Fin n, (∀ z, (A.test i).ordinary.value z j = 0) →
      (∀ z, U.value z j = 0) ∧ (∀ u, U.real_reference u j = 0)) ∧
    ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
      (∀ z, OrdinaryConstraint b M (U.value z)) ∧
      ∀ u, OrdinaryConstraint b M (fun j => (U.real_reference u j : ℂ)) := by
  let T := A.test i
  constructor
  · intro j oldZero
    classical
    have tendsto : Tendsto T.ordinary.real_reference atTop (𝓝 b) := by
      apply Metric.tendsto_nhds.2
      intro ε positive
      obtain ⟨start, near⟩ := A.individual_return (Metric.ball b ε) Metric.isOpen_ball
        (Metric.mem_ball_self positive) i
      exact (eventually_ge_atTop start).mono near
    have zeros : (fun u => T.ordinary.real_reference u j) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [eventually_ge_atTop T.workingAnchor] with u hu
      have inside := T.root_ray_of_anchor_le (0 : Fin (m + 1)) rfl true hu
      have domain := (T.room_ordinary_range inside).1
      exact Complex.ofReal_injective
        ((congrFun (T.ordinary.real_agreement u domain) j).symm.trans (oldZero (u : ℂ)))
    have limit : Tendsto (fun u => T.ordinary.real_reference u j) atTop (𝓝 (b j)) :=
      (continuous_apply j).continuousAt.tendsto.comp tendsto
    have limitZero : Tendsto (fun u => T.ordinary.real_reference u j) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' zeros.symm
    have germZero := tendsto_nhds_unique limit limitZero
    let row : Space n := Pi.single j (1 : ℝ)
    have coordinate (x : ComplexSpace n) : interpolationComplexForm row x = x j := by
      change ∑ l, (row l : ℂ) * x l = x j
      rw [Finset.sum_eq_single j]
      · simp [row]
      · intro l _ different
        simp [row, Pi.single_eq_of_ne different]
      · simp
    have rowZero : (interpolationRealForm row b : ℂ) = 0 := by
      rw [← interpolationComplexForm_real, coordinate, germZero, Complex.ofReal_zero]
    have newZero (z : ℂ) : U.value z j = 0 := by
      rw [← coordinate (U.value z), preserves row (fun s => by rw [coordinate, oldZero s, rowZero]) z,
        rowZero]
    exact ⟨newZero, fun u =>
      Complex.ofReal_injective ((congrFun (U.real_agreement u (realDomain u)) j).symm.trans (newZero u))⟩
  · intro p M oldRows
    have row (x : ComplexSpace n) (e : Fin p) :
        (∑ j, (M e j : ℂ) * (x j - (b j : ℂ))) =
          interpolationComplexForm (M e) x - (interpolationRealForm (M e) b : ℂ) := by
      rw [← interpolationComplexForm_real]
      simp only [interpolationComplexForm, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
    have newRows (z : ℂ) : OrdinaryConstraint b M (U.value z) := by
      intro e
      rw [row, preserves (M e) (fun w => sub_eq_zero.mp ((row (T.ordinary.value w) e).symm.trans (oldRows w e))),
        sub_self]
    exact ⟨newRows, fun u => U.real_agreement u (realDomain u) ▸ newRows (u : ℂ)⟩

#print axioms originalAuxiliaryInterpolation_preservesAffine
#print axioms initialSelectedOrdinary_affine_and_zero

end Hilbert16.FramePolynomial.ChartRoomAssembly
