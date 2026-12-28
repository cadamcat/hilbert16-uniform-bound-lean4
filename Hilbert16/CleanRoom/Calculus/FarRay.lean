import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # The forward rays of far columns

The free points of a tuned family stay in a far region on the forward ray of a column which passes one common
threshold.
Source: `02-flags.tex:289–336,409–419`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The free points of a tuned family stay in a far region on a ray which begins before the far column.
Source: `02-flags.tex:305–336,467–493`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_farRay {S : FlagSequence F} (sat : Saturated S) (A : ControlledPacketTests F b R ι)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) {T : ℝ} (nonneg : 0 ≤ T) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).workingAnchor - R.backstep < u →
      H.Ready (A.test i).path u → ∃ lower, (A.test i).workingAnchor - R.backstep ≤ lower ∧ lower < u ∧
        ∀ t, lower < t → pathFreePoint (A.test i).path t ∈ farFree F T := by
  obtain ⟨H₁, common₁, inside⟩ := controlledFamily_farFree sat A tuned nonneg
  obtain ⟨H, common, ray⟩ := common₁.exists_readyRay A
  refine ⟨H, common, fun i u cut ready => ?_⟩
  let P := (A.test i).path
  have later (t : ℝ) (le : u ≤ t) : pathFreePoint P t ∈ farFree F T :=
    inside i t (cut.trans_le le) (ray i u cut ready t le)
  have past : P.start < u := (A.test i).path_backstep.trans_lt cut
  have continuous : ContinuousAt (pathFreePoint P) u := by
    refine continuousAt_pi.mpr fun l => ?_
    have value : ContinuousAt P.freeLog (u : ℂ) := (P.freeLog_analytic _ (P.ray u past)).continuousAt
    have line : ContinuousAt (fun s : ℝ => P.freeLog (s : ℂ) l) u :=
      ((continuous_apply l).continuousAt.comp value).comp Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (Complex.continuous_exp.continuousAt.comp line)
  obtain ⟨l, r, hit, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (continuous.eventually ((isOpen_farFree F T).mem_nhds (later u le_rfl)))
  refine ⟨max l ((A.test i).workingAnchor - R.backstep), le_max_right _ _, max_lt hit.1 cut, fun t ht => ?_⟩
  rcases lt_or_ge t u with before | after
  · exact sub ⟨(le_max_left _ _).trans_lt ht, before.trans hit.2⟩
  · exact later t after

#print axioms controlledFamily_farRay

end Hilbert16.CleanRoom
