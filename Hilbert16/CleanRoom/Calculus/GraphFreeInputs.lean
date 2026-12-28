import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
/-! # The entire free inputs of a graph comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)} {far : RateThreshold m}

/-- The two comparison free-log functions agree as entire functions. Their open
overlap contains any sufficiently late real column.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:36–42,795–811`. -/
theorem GraphEvaluationFamily.freeLog_eq_global (B : GraphEvaluationFamily oldSource oldFree A far) (i : ι) :
    (B.actual.test i).path.freeLog = (A.test i).path.freeLog := by
  let P := (B.actual.test i).path
  let Q := (A.test i).path
  let a := max P.start Q.start + 1
  have onP : (a : ℂ) ∈ P.domain := P.ray a (by dsimp [a]; linarith [le_max_left P.start Q.start])
  have onQ : (a : ℂ) ∈ Q.domain := Q.ray a (by dsimp [a]; linarith [le_max_right P.start Q.start])
  have nearby : P.freeLog =ᶠ[𝓝 (a : ℂ)] Q.freeLog := by
    filter_upwards [(P.domain_open.inter Q.domain_open).mem_nhds ⟨onP, onQ⟩] with z hz
    exact B.free_log_eq i hz
  exact (followsFreeRules_freeLog_entire P (B.actual.free_rules i)).eq_of_eventuallyEq
    (followsFreeRules_freeLog_entire Q (A.free_rules i)) nearby

/-- Once the two complete real flag references agree, the comparison has the same
independent inputs as the caller's test. Source: `04-calculus.tex:46–77,795–811`. -/
theorem GraphEvaluationFamily.sameInputs_of_real_references
    (B : GraphEvaluationFamily oldSource oldFree A far)
    (log : ∀ i, (B.actual.test i).path.referenceLog = (A.test i).path.referenceLog)
    (background : ∀ i, (B.actual.test i).path.referenceBackground = (A.test i).path.referenceBackground) :
    ∀ i, (A.test i).SameInputs (B.actual.test i) := by
  intro i
  exact ⟨(B.freeLog_eq_global i).symm, (log i).symm, (background i).symm,
    (B.uncapped_anchor_eq i).symm, (B.free_anchor_eq i).symm, congrArg OrdinaryTest.value (B.ordinary_eq i).symm⟩

/-- The entire free continuation and unchanged ordinary test supply the same real
jets at every order needed for the comparison's packet coherence.
Source: `04-calculus.tex:223–241,795–811,927–939`. -/
theorem GraphEvaluationFamily.jetEquivalent_global (B : GraphEvaluationFamily oldSource oldFree A far)
    (i : ι) (order : ℕ) (z : ℂ) : TestsJetEquivalent order (B.actual.test i) (A.test i) z := by
  refine ⟨B.freeLog_eq_global i, ?_, ?_⟩
  · rw [B.ordinary_eq i]
  · intros
    rw [B.ordinary_eq i]

#print axioms GraphEvaluationFamily.freeLog_eq_global
#print axioms GraphEvaluationFamily.sameInputs_of_real_references
#print axioms GraphEvaluationFamily.jetEquivalent_global

end Hilbert16.CleanRoom
