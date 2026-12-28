import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# A far threshold that waits for the forward window

On a selected history family the forward thresholds hold from one backstep before the working
anchors on late members, while the geometries start up to one more unit earlier. Raising every
family comparison, the anchor clock among them, past the anchor offset puts the far-ready times
of every member beyond its working anchor, so on late members readiness of the far threshold
implies readiness of every clock-free threshold over the family's expressions. The anchor clock
exists at every number of scales, so one argument serves every `m`.
Source: 03-separation.tex:91–112,1335–1374,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- On late members, readiness of `far` past the common start implies readiness of every
clock-free threshold over the family's expressions.
Source: 03-separation.tex:91–112,1335–1374. -/
def LateFarDominance {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (far : RateThreshold m) : Prop :=
  ∀ H : RateThreshold m, H.ClockFree → familyGate A H →
    ∃ N : ℕ, ∀ q, N ≤ q → ∀ u, (A.test q).geometry.commonStart < u →
      far.Ready (A.test q).path u → H.Ready (A.test q).path u


/-- A far threshold stronger than a given one whose readiness, on late members, implies every
clock-free threshold over the family's expressions.
Source: 03-separation.tex:91–112,1335–1374,1380–1392. -/
theorem exists_late_far_threshold {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (floor : S.StartFloor)
    (clock : ∃ t ∈ S.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor)
    (offset : ∃ M : ℝ, ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ q u, far.threshold.Ready (S.family.test q).path u →
        base.threshold.Ready (S.family.test q).path u) ∧
      LateFarDominance S.family far.threshold := by
  classical
  obtain ⟨M, hM⟩ := offset
  let far := enlargeCoupledFarThreshold base (M + 1)
  refine ⟨far, ?_, ?_⟩
  · intro q u hready
    exact raiseComparisonThreshold_ready_base hready
  · intro H hH hgate
    obtain ⟨N, hN⟩ := S.forward H hH hgate (R.backstep + 1) le_rfl
    refine ⟨N, ?_⟩
    intro q hq u _ hready
    obtain ⟨t, ht, htexpr⟩ := clock
    have hlevel : M + 1 ≤ u - (S.family.test q).path.anchor := by
      have h := raiseComparisonThreshold_level hready ht
      change M + 1 ≤ t.1.eval (S.family.test q).path u at h
      rw [htexpr] at h
      simpa [RateExpression.eval] using h
    have hoffset := hM q
    have hanchor : (S.family.test q).workingAnchor + 1 ≤ u := by
      linarith
    apply hN q hq u
    · linarith [R.backstep_nonnegative]

end Hilbert16.Separation
