import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedFirst
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Logarithms at most twice their speeds on paths which start earlier

On every path over a member of an explicit family which starts no later than the member, with the free logarithms of the
member and the backgrounds of the chart after a lower end, the logarithms are at most twice their speeds beyond a common
threshold: the member's path with the same backgrounds has the same logarithms near every column past both starts.
Source: `02-flags.tex:366–387,409–505`; `03-separation.tex:1335–1374`; `04-calculus.tex:46–77,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- On every path over a member of an explicit family which starts no later than the member, with its free logarithms and
the backgrounds of the chart after a lower end, the logarithms are at most twice their speeds beyond a common threshold.
Source: `02-flags.tex:366–387,409–505`; `03-separation.tex:1335–1374`; `04-calculus.tex:46–77,663–694`. -/
theorem exists_firstRates_below (S : RoomService V near) (anchors : PacketRegimeWitness C₀) :
    ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAfter O.start →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (lower t : ℝ) (Q : FreePath F), lower < t →
          (A.test i).workingAnchor - R₁.backstep ≤ lower → O.start i ≤ lower → FreeRay V.chart (A.test i).path lower →
          H.Ready (A.test i).path t → Q.freeLog = (A.test i).path.freeLog → Q.start ≤ (A.test i).path.start →
          (∀ u, lower < u → Q.referenceBackground u =
            V.chart.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) u)) →
          ∀ j, Q.referenceLog j t ≤ 2 * Q.rate j t := by
  obtain ⟨jets, rates⟩ := exists_firstRates S anchors
  refine ⟨jets, fun A jet taylor tuned O box compact inside range slow => ?_⟩
  obtain ⟨H, common, bound⟩ := rates A jet taylor tuned O box compact inside range slow
  refine ⟨H, common, fun i lower t Q past cut started ray ready free start background j => ?_⟩
  let P := FreePath.withReferenceBackground (A.test i).path Q.referenceBackground Q.referenceBackground_smooth
  have h : P.referenceLog j t ≤ 2 * P.rate j t :=
    bound i lower t P past cut started ray ready rfl rfl (fun u late => background u late) j
  have base : (A.test i).path.start < t := ((A.test i).path_backstep.trans cut).trans_lt past
  have logs : Q.referenceLog j =ᶠ[𝓝 t] P.referenceLog j := by
    filter_upwards [Ioi_mem_nhds base] with u hu
    exact FreePath.referenceLog_eq_of_commonRay Q P free rfl (start.trans_lt hu) hu j
  have rate : Q.rate j t = P.rate j t := logs.deriv_eq
  rw [logs.eq_of_nhds, rate]
  exact h

#print axioms exists_firstRates_below

end Hilbert16.CleanRoom.JointGrowth
