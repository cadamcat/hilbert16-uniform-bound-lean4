import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CapPaths
import Hilbert16.FlagPaths.PathConstruction
/-! # The cap estimate on trials following the selected free paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

private theorem agree_after {P Q : FreePath F} (same : P.freeLog = Q.freeLog) {u : ℝ}
    (hp : P.start < u) (hq : Q.start < u) (l : Fin k) :
    P.referenceLog (F.freeNode l) u = Q.referenceLog (F.freeNode l) u ∧
    P.rate (F.freeNode l) u = Q.rate (F.freeNode l) u := by
  have eq : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u] Q.referenceLog (F.freeNode l) := by
    filter_upwards [lt_mem_nhds hp,lt_mem_nhds hq] with t pt qt
    rw [P.free_agreement l t pt,Q.free_agreement l t qt,same]
  exact ⟨eq.self_of_nhds,eq.deriv_eq⟩

private theorem agree {P Q : FreePath F} (same : P.freeLog = Q.freeLog) {u : ℝ}
    (hp : P.start ≤ u) (hq : Q.start < u) (l : Fin k) :
    P.referenceLog (F.freeNode l) u = Q.referenceLog (F.freeNode l) u ∧
    P.rate (F.freeNode l) u = Q.rate (F.freeNode l) u := by
  have above : ∀ᶠ v : ℝ in 𝓝[>] u, u < v := self_mem_nhdsWithin
  have lift {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (eq : ∀ v, u < v → f v = g v) : f u = g u :=
    tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousWithinAt (s := Ioi u)) hg.continuousWithinAt (above.mono eq)
  exact ⟨lift (P.referenceLog_smooth _).continuous (Q.referenceLog_smooth _).continuous
    (fun _ hv => (agree_after same (hp.trans_lt hv) (hq.trans hv) l).1),
    lift ((P.referenceLog_smooth _).continuous_deriv (by simp))
      ((Q.referenceLog_smooth _).continuous_deriv (by simp))
      (fun _ hv => (agree_after same (hp.trans_lt hv) (hq.trans hv) l).2)⟩

/-- All members of the explicit family are available for
reindexing, including repetitions. The ordinary paths may
differ. The original upper end of the backstep is retained.
Source: `02-flags.tex:288–322,470–487`, `04-calculus.tex:46–57`. -/
theorem tests (sat : Saturated A) (hm : 0 < m) (hB : 0 ≤ B)
    (T : ι → PacketTest F n b R) (q : ι → ℕ)
    (same : ∀ i, (T i).path.freeLog =
      ((explicitFlagPaths A sat hm B hB).path (q i)).freeLog)
    (early : ∀ i, ((explicitFlagPaths A sat hm B hB).path (q i)).start <
      (T i).workingAnchor - R.backstep) :
    ∀ d e c : Fin m, e.val = d.val + 1 → e ∈ Set.range F.freeNode →
    c ∈ Set.range F.freeNode → e < c → LeadingChild F d c →
    ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ i u, U ≤ u → (T i).workingAnchor - R.backstep ≤ u →
      (T i).path.referenceLog e u - (T i).path.referenceLog c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) ∧
      (T i).path.rate e u - (T i).path.rate c u ≤
        ε * Real.exp ((T i).path.referenceLog c u) * (T i).path.rate c u := by
  rintro d e c next ⟨l,rfl⟩ ⟨j,rfl⟩ lt lead ε pos
  obtain ⟨U,far⟩ := eventually_atTop.mp
    (explicit_sum sat hm hB next ⟨l,rfl⟩ lt lead ε pos)
  refine ⟨U,?_⟩
  intro i u hu start
  have pin : (T i).path.start ≤ u := (T i).path_backstep.trans start
  have old := (early i).trans_le start
  obtain ⟨he,de⟩ := agree (same i) pin old l
  obtain ⟨hc,dc⟩ := agree (same i) pin old j
  rw [he,de,hc,dc]
  exact far u hu (q i) old

#print axioms tests

end Hilbert16.CleanRoom.Cap
