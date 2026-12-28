import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A common numerical floor for a finite child transition

Raising the existing finite comparisons preserves packet and room readiness.
The smallest reference logarithm forces every ready point of the closed path
ray beyond any prescribed numerical floor.
Source: 03-separation.tex:91–112,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies.ChildRecordThresholds
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Retain the old threshold and increase every named reference comparison. -/
noncomputable def raiseComparisonThreshold {m : ℕ}
    (base reference : RateThreshold m) (level : ℝ) : RateThreshold m :=
  ⟨base.comparisons ++ reference.comparisons.map (fun e => (e.1, max e.2 level))⟩

theorem raiseComparisonThreshold_ready_base {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u) : base.Ready P u := by
  intro e he
  exact h e (List.mem_append_left _ he)

theorem raiseComparisonThreshold_level {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u)
    {e : RateExpression m × ℝ} (he : e ∈ reference.comparisons) :
    level ≤ e.1.eval P u := by
  have hmem : (e.1, max e.2 level) ∈ (raiseComparisonThreshold base reference level).comparisons :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact (le_max_right _ _).trans (h _ hmem)

/-- Membership in an original angular band lies on the working path ray. -/
theorem path_start_lt_of_band_mem {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) : P.start < z.re := by
  apply geometry.path_start.trans_lt
  simpa only [geometry.common_start] using hz.1

/-- The coupled domain also lies on the working path ray. -/
theorem path_start_lt_of_coupledDomain_mem {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ coupledDomain geometry sign p) : P.start < z.re := by
  obtain ⟨j, _, hband, _⟩ := hz
  exact path_start_lt_of_band_mem geometry hband

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Increasing the original named comparisons preserves packet and room
readiness and introduces no new comparison expression. -/
noncomputable def enlargeCoupledFarThreshold (base : CoupledFarThreshold G) (level : ℝ) :
    CoupledFarThreshold G where
  threshold := raiseComparisonThreshold base.threshold A.threshold level
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  packet_ready := fun i u h => base.packet_ready i u (raiseComparisonThreshold_ready_base h)

variable {P : FreePath F}

/-- Smooth reference logarithms extend the smallest-log clock identity
to the left endpoint of the real path ray. -/
theorem smallest_log_of_start_le (P : FreePath F) {u : ℝ} (hu : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : EqOn (P.referenceLog P.smallestNode) Real.exp (Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, mem_Ici] using hu

/-- Every prescribed numerical floor can be imposed by the existing
smallest-log comparison, uniformly even at a path's left endpoint. -/
theorem exists_coupled_threshold_real_floor (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far := enlargeCoupledFarThreshold base (Real.exp (U + 1))
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hstart hready
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
  rw [smallest_log_of_start_le (A.test i).path hstart] at hclock
  have hu := Real.exp_le_exp.mp hclock
  linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies.ChildRecordThresholds
