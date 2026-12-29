import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.RetainedBufferWeights
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.CombinedOldOperands
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Calculus.ReadyRay
/-! # The angular estimates at the points of the trials which a chart serves

A chart that serves its frame evaluates a scalar with this frame along the trials at all far points of a
family. The angular law of the scalar then reads its band raw at the point, at the determination of the free
path, with the logarithms of the reference member. Above the lower edge of the own collar the next raw is
read too. The determination belongs to the chart, so finitely many scalars are read at the same one.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–122,197–205,494–605,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

end Serving

/-- Finitely many thresholds of one family have a common one. -/
theorem exists_commonFar_finite {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} [Fintype κ]
    (A : ControlledPacketTests F b₁ R₁ ι) (H : κ → RateThreshold m) (common : ∀ e, CommonFar A (H e)) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ e (P : FreePath F) (u : ℝ), far.Ready P u → (H e).Ready P u := by
  classical
  refine ⟨⟨(Finset.univ : Finset κ).toList.flatMap fun e => (H e).comparisons⟩, fun e he => ?_, fun e P u ready c hc => ?_⟩
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp he
    exact common a e ha
  · exact ready c (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hc⟩)

theorem BandRead.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {M M' weight ε : ℝ} {logs : Fin k → ℝ}
    {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y} (h : BandRead K R M weight ε logs r) (le : M ≤ M') :
    BandRead K R M' weight ε logs r :=
  ⟨fun word mem ordinary => (h.ordinary word mem ordinary).trans le, h.close, h.free⟩

theorem BandSeam.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {error error' : ℝ}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y} (h : BandSeam K R error lift r)
    (le : error ≤ error') : BandSeam K R error' lift r :=
  ⟨fun next => by
    obtain ⟨r', same⟩ := h.next next
    exact ⟨r', fun word mem => (same word mem).trans le⟩, fun last word mem => (h.last last word mem).trans le⟩

/-- The seam in terms of the own logarithm of a chart at the same point: the error is exponentially small in the real
part of its exponential. Source: `04-calculus.tex:95–109,494–605,971–996`. -/
def OwnSeam (C K : PacketCore Tag F n b) (R : PacketRequest m n k b) (M p : ℝ) (lift : Bool → Fin m → Tag) {sign : Bool}
    {j : Fin m} {Y : ComplexSpace (n + k)} (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y) : Prop :=
  ∀ f : RepresentativeAt (C.logarithm sign j j) (lift sign j) Y, 0 ≤ (Complex.exp f.value).re ∧
    BandSeam K R (M * Real.exp (-p * (Complex.exp f.value).re)) lift r

theorem OwnSeam.weaken {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {M M' p p' : ℝ} {lift : Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)} {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y}
    (h : OwnSeam C K R M p lift r) (M0 : 0 ≤ M) (le : M ≤ M') (slow : p' ≤ p) : OwnSeam C K R M' p' lift r := fun f => by
  obtain ⟨positive, seam⟩ := h f
  refine ⟨positive, seam.weaken ?_⟩
  have : -p * (Complex.exp f.value).re ≤ -p' * (Complex.exp f.value).re :=
    mul_le_mul_of_nonneg_right (neg_le_neg slow) positive
  exact mul_le_mul le (Real.exp_le_exp.mpr this) (Real.exp_nonneg _) (M0.trans le)

/-- The request at which the first band of the chart is read for a request of finitely many scalars: its joins and
backstep. -/
def jointReadRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { (ExactZeroCharts.packet_request_nonempty m n k b).some with
    maximumJoinEpsilon := R.maximumJoinEpsilon
    maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
    backstep := R.backstep
    backstep_positive := R.backstep_positive }

end Hilbert16.CleanRoom
