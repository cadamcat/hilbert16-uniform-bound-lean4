import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.OrdinaryTaylor
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineOrdinaryDrift
import Hilbert16.RequestRooms.AngularRooms
/-! # The quantitative class of affine reference families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom (OrdinaryDerivativeTaylorWith)
open private positive_realJet_affine_sum from Hilbert16.OrdinaryPacketPackages.Affine.Tests
open scoped Topology ContDiff

variable {m n k : ℕ} {F : FlagSignature m k} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- At fixed order the affine comparison multiplies the given Taylor
constant by the coefficient bound of the linear part.
Source: `04-calculus.tex:46–77,95–127,407–429`. -/
theorem affineDerivativeTaylorWith {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {K : ℝ}
    (hard : OrdinaryDerivativeTaylorWith (fun i => (A.test i).ordinary)
      (fun i sign j => ((A.test i).geometry.room sign j).domain) R.taylorOrder K) :
    OrdinaryDerivativeTaylorWith (fun i => (pullPacketTest b c L (A.test i)).ordinary)
      (fun i sign j => (((pullPacketTest b c L (A.test i)).geometry).room sign j).domain)
      R.taylorOrder (inverseBound L * K) := by
  obtain ⟨hK, bound⟩ := hard
  refine ⟨mul_nonneg (inverseBound_pos L).le hK, ?_⟩
  intro i sign band j u v inside
  let T := A.test i
  let O := T.ordinary
  let z := fun y : ℝ => (u : ℂ) + Complex.I * y
  let d : Space n := c - L.symm b
  let coeff : Fin n → ℂ := fun l => (L.symm.toContinuousLinearMap (Pi.single l 1) j : ℝ)
  have here : z v ∈ (T.geometry.room sign band).domain := inside
  have ordinary : z v ∈ O.domain := (T.room_ordinary_range here).1
  have after : T.workingAnchor - R.backstep < u := by
    simpa [z] using T.cut_lt_re_of_mem_room here
  have real : (u : ℂ) ∈ O.domain := A.ordinary_forward_strip i _
    (by change T.geometry.commonStart < u; rwa [T.geometry_backstep])
    (by simpa only [Complex.ofReal_re] using after.le) (by simpa using O.halfWidth_positive)
  have value (y : ℝ) : (affineOrdinaryTest b c L O).value (z y) j =
      (d j : ℂ) + ∑ l, coeff l * O.value (z y) l := by
    change complexAffineOrdinary c b L.symm (O.value (z y)) j = _
    simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, coeff, d]
  refine ⟨?_, ?_⟩
  · intro p positive order
    have pos : 0 < p := positive
    change ‖realJet p (fun x => ((((d + L.symm.toContinuousLinearMap (O.real_reference x)) j : ℝ) : ℂ))) u‖ ≤ _
    rw [realJet_affine_image (testRealDomain_open O) real (testReference_smooth O)
      d L.symm.toContinuousLinearMap j pos]
    exact sum_coeff_le L j (fun l => (bound i sign band l u v here).1 p positive order) hK
  · intro q p hq positive hp
    have pos : 0 < p := positive
    let polynomial := fun l : Fin n => realTaylor q (fun x => (O.real_reference x l : ℂ)) u
    have smooth (l : Fin n) : ContDiffAt ℝ p (fun y => O.value (z y) l) v := by
      have hol : AnalyticAt ℂ (fun w => O.value w l) (z v) :=
        ((ContinuousLinearMap.proj l : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
          (O.holomorphic _ ordinary)
      have line : ContDiffAt ℝ p z v := by
        change ContDiffAt ℝ p (fun y : ℝ => (u : ℂ) + Complex.I * Complex.ofRealCLM y) v
        exact (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
      exact (hol.restrictScalars (𝕜 := ℝ)).contDiffAt.comp v line
    have polySmooth (l : Fin n) : ContDiffAt ℝ p (polynomial l) v := by
      change ContDiffAt ℝ p (fun y : ℝ => ∑ a ∈ Finset.range (q + 1),
        (Complex.I * Complex.ofRealCLM y) ^ a / (a.factorial : ℂ) *
          realJet a (fun x => (O.real_reference x l : ℂ)) u) v
      have line : ContDiff ℝ p (fun y : ℝ => Complex.I * Complex.ofRealCLM y) :=
        contDiff_const.mul Complex.ofRealCLM.contDiff
      exact (ContDiff.sum fun a _ => ((line.pow a).div_const _).mul contDiff_const).contDiffAt
    have taylor (y : ℝ) :
        realTaylor q (fun x => ((affineOrdinaryTest b c L O).real_reference x j : ℂ)) u y =
          (d j : ℂ) + ∑ l, coeff l * polynomial l y := by
      rw [affineOrdinaryTest_realTaylor L O q u y real j]
      simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, coeff, d, polynomial]
    change ‖realJet p (fun y => (affineOrdinaryTest b c L O).value (z y) j) v -
      realJet p (realTaylor q (fun x => ((affineOrdinaryTest b c L O).real_reference x j : ℂ)) u) v‖ ≤ _
    rw [funext value, funext taylor, positive_realJet_affine_sum p pos v _ coeff _ smooth,
      positive_realJet_affine_sum p pos v _ coeff polynomial polySmooth, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact (sum_coeff_le L j (fun l => (bound i sign band l u v here).2 q p hq positive hp)
      (mul_nonneg hK (pow_nonneg (abs_nonneg v) _))).trans_eq (by ring)


#print axioms affineDerivativeTaylorWith

end Hilbert16.OrdinaryPacketPackages

namespace Hilbert16.CleanRoom.AffineListed

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {m n k : ℕ} {F : FlagSignature m k} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- The new bounds are fixed by the affine substitution and the old
quantitative class, before any choice of numerical angles.
Source: `04-calculus.tex:46–77,95–127,407–429`. -/
def affineFamilyBounds (family : ScheduledFamilyBounds m) : ScheduledFamilyBounds m :=
  { family with
    common := ‖b - L.symm.symm c‖ + inverseBound L.symm * family.common
    jets := ‖b - L.symm.symm c‖ + inverseBound L.symm * family.jets
    smallJets := fun w => scaleModulus (family.smallJets w) (inverseBound L.symm) (inverseBound_pos _).le
    drift := (affineOrdinaryTest_drift_le c b L.symm).choose * family.drift
    taylor := inverseBound L.symm * family.taylor }

theorem scheduledFamily_affine_push {family : ScheduledFamilyBounds m}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F c (pullRequest b c L W) ι}
    (first : Fin m) (zero : first.val = 0) (within : family.Contains A) :
    (affineFamilyBounds b c L family).Contains (pushControlled b c L A) := by
  obtain ⟨back, ⟨p, side, hard⟩, T, jets, small⟩ := within
  have pos := (inverseBound_pos L.symm).le
  refine ⟨back, ⟨p, side, ?_, hard.polylog, hard.buffer, hard.start, hard.anchor, hard.side, hard.rooms,
    hard.rates, hard.error, ?_, hard.cap, ?_, ?_⟩,
    affinePushTaylorControl L A first zero _ T, ?_, ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hard.common pos)
  · intro w u
    exact mul_le_mul_of_nonneg_left (hard.smallJets w u) pos
  · intro i sign j z hz start thin
    have d := (affineOrdinaryTest_drift_le c b L.symm).choose_spec
    exact (d.2 (A.test i).ordinary z z.re).trans
      ((mul_le_mul_of_nonneg_left (hard.drift i sign j z hz start thin) d.1).trans_eq
        (mul_assoc _ _ _).symm)
  · exact affineDerivativeTaylorWith c b L.symm A hard.taylor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left jets pos)
  · intro w u
    exact mul_le_mul_of_nonneg_left (small w u) pos

#print axioms affineFamilyBounds
#print axioms scheduledFamily_affine_push

end Hilbert16.CleanRoom.AffineListed
