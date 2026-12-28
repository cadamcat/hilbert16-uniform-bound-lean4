import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateLower
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Rate lower bounds from the actual bounded background jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R W : PacketRequest m n k b} {ι κ : Type}

theorem boundedFamily_realBackgroundBounds (B : ControlledPacketTests F b R κ) (i : κ) {t : ℝ}
    (cut : (B.test i).workingAnchor - R.backstep < t) (l : Fin m) :
    |(B.test i).path.referenceBackground t l| ≤ B.commonBound ∧
      |deriv (fun u => (B.test i).path.referenceBackground u l) t| ≤ B.commonBound := by
  have value := reference_jet_le B i cut l (a := 0) (by omega)
  have slope := reference_jet_le B i cut l (a := 1) (by omega)
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, iteratedDeriv_zero, Complex.norm_real] at value
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, iteratedDeriv_one, Complex.norm_real] at slope
  exact ⟨value, slope⟩

/-- The selected histories satisfy the logarithm-to-speed bound whenever
one common threshold of their actual family is ready. The real background
bounds of that family supply the two jets used in the estimate.
Source: `02-flags.tex:366–387,409–424,501–507`; `04-calculus.tex:46–77,795–812`. -/
theorem boundedFamily_rateLowerFrom (regime : PacketRegimeWitness C) (A : ControlledPacketTests F b W ι)
    (B : ControlledPacketTests F b R κ) (index : κ → ι)
    (free : ∀ i, (B.test i).path.freeLog = (A.test (index i)).path.freeLog)
    (cut : ∀ i, (A.test (index i)).workingAnchor - W.backstep ≤ (B.test i).workingAnchor - R.backstep) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (B.test i).workingAnchor - R.backstep < t → H.Ready (A.test (index i)).path t →
        ∀ j, (B.test i).path.referenceLog j t ≤ 2 * (B.test i).path.rate j t := by
  obtain ⟨H, common, lower⟩ := controlledFamily_preparedRateLower regime A B.commonBound_positive
  refine ⟨H, common, fun i t past ready j => ?_⟩
  let P := (A.test (index i)).path
  let Q := (B.test i).path
  let U := FreePath.withReferenceBackground P Q.referenceBackground Q.referenceBackground_smooth
  have pastA := (cut i).trans_lt past
  have pStart : P.start < t := (A.test (index i)).path_backstep.trans_lt pastA
  have qStart : Q.start < t := (B.test i).path_backstep.trans_lt past
  have same : Q.referenceLog j =ᶠ[𝓝 t] U.referenceLog j := by
    filter_upwards [Ioi_mem_nhds qStart, Ioi_mem_nhds pStart] with u hq hp
    exact FreePath.referenceLog_eq_of_commonRay Q U (free i) rfl hq hp j
  change Q.referenceLog j t ≤ 2 * Q.rate j t
  rw [same.eq_of_nhds, show Q.rate j t = U.rate j t from same.deriv_eq]
  have bound : U.referenceLog j t / 2 ≤ U.rate j t := lower (index i) t pastA ready Q.referenceBackground
    Q.referenceBackground_smooth (boundedFamily_realBackgroundBounds B i past) j
  linarith

/-- The same estimate can be read on one family itself. -/
theorem boundedFamily_rateLower (regime : PacketRegimeWitness C) (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ j, (A.test i).path.referenceLog j t ≤ 2 * (A.test i).path.rate j t :=
  boundedFamily_rateLowerFrom regime A A id (fun _ => rfl) (fun _ => le_rfl)

#print axioms boundedFamily_rateLowerFrom
#print axioms boundedFamily_rateLower

end Hilbert16.CleanRoom.JointGrowth
