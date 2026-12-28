import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Blocks
/-! # Cap comparisons after retaining the free logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- Choose one real floor for the cap comparisons. Saturation places the
successor and leading child in the free run, so changing the backgrounds
leaves both participating real logarithms and rates unchanged.
Source `02-flags.tex:51–71,305–322,470–492` and `03-separation.tex:91–112`. -/
theorem initialFamily_cap_transfer_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {V : FlagSequence F} (saturated : Saturated V)
    (tolerance : Fin m → ℝ) (positive : ∀ d, 0 < tolerance d) :
    ∃ U : ℝ, ∀ (i : ι) (P : FreePath F) (u : ℝ), U ≤ u → P.start < u →
      (A.test i).workingAnchor - R.backstep < u → P.freeLog = (A.test i).path.freeLog →
      ∀ (d : Fin m) (h : d.val + 1 < m) lead, let e : Fin m := ⟨d.val + 1, h⟩
        e ∈ Set.range F.freeNode → LeadingChild F d lead →
        P.referenceLog e u - P.referenceLog lead u ≤ tolerance d * P.scale lead u ∧
        P.rate e u - P.rate lead u ≤ tolerance d * P.scale lead u * P.rate lead u := by
  have oldCap : ∀ triple : Fin m × Fin m × Fin m, ∃ U : ℝ,
      ∀ i u, U ≤ u → (A.test i).workingAnchor - R.backstep ≤ u →
        triple.2.1.val = triple.1.val + 1 → triple.2.1 < triple.2.2 →
        triple.2.1 ∈ Set.range F.freeNode → LeadingChild F triple.1 triple.2.2 →
        (A.test i).path.referenceLog triple.2.1 u - (A.test i).path.referenceLog triple.2.2 u ≤
          tolerance triple.1 * (A.test i).path.scale triple.2.2 u ∧
        (A.test i).path.rate triple.2.1 u - (A.test i).path.rate triple.2.2 u ≤
          tolerance triple.1 * (A.test i).path.scale triple.2.2 u * (A.test i).path.rate triple.2.2 u := by
    rintro ⟨d, e, lead⟩
    by_cases active : e.val = d.val + 1 ∧ e < lead ∧ e ∈ Set.range F.freeNode ∧ LeadingChild F d lead
    · obtain ⟨adjacent, strict, free, child⟩ := active
      have freeRun (s : Fin m) (lower : e ≤ s) (upper : s ≤ lead) : s ∈ Set.range F.freeNode :=
        free_of_between_leading saturated child.1 adjacent free child
          ((show d < e by rw [Fin.lt_def, adjacent]; omega).trans_le lower) upper
      obtain ⟨U, cap⟩ := A.cap_control d e lead adjacent strict child freeRun (tolerance d) (positive d)
      exact ⟨U, fun i u late cut _ _ _ _ => cap i u late cut⟩
    · exact ⟨0, fun _ _ _ _ adjacent strict free child => (active ⟨adjacent, strict, free, child⟩).elim⟩
  choose floor cap using oldCap
  obtain ⟨U, allFloors⟩ := eventually_atTop.mp
    (eventually_all.mpr fun t : Fin m × Fin m × Fin m => eventually_ge_atTop (floor t))
  refine ⟨U, ?_⟩
  intro i P u late pathLate oldCut freeLog d h lead e free child
  let T := A.test i
  have oldPathLate := T.path_backstep.trans_lt oldCut
  have agree (j : Fin m) (jFree : j ∈ Set.range F.freeNode) :
      P.referenceLog j u = T.path.referenceLog j u ∧ P.rate j u = T.path.rate j u := by
    obtain ⟨l, rfl⟩ := jFree
    have same : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u] T.path.referenceLog (F.freeNode l) := by
      filter_upwards [Ioi_mem_nhds pathLate, Ioi_mem_nhds oldPathLate] with v hv hvOld
      rw [P.free_agreement l v hv, T.path.free_agreement l v hvOld, freeLog]
    exact ⟨same.eq_of_nhds, same.deriv_eq⟩
  have adjacent : e.val = d.val + 1 := rfl
  have leadOrder : e ≤ lead := by
    rw [Fin.le_def, adjacent]
    exact Nat.succ_le_of_lt child.2.1
  have leadFree : lead ∈ Set.range F.freeNode :=
    free_of_between_leading saturated child.1 adjacent free child child.2.1 le_rfl
  obtain ⟨refE, rateE⟩ := agree e free
  obtain ⟨refLead, rateLead⟩ := agree lead leadFree
  have scale : P.scale lead u = T.path.scale lead u := congrArg Real.exp refLead
  rcases leadOrder.eq_or_lt with same | strict
  · have oldLate : (T.geometry.room true lead).start < u := by
      rwa [T.geometry.common_start true lead, T.geometry_backstep]
    have rate : 0 < P.rate lead u := rateLead.symm ▸ T.geometry.rates_positive true lead u oldLate
    simp only [same, sub_self]
    exact ⟨mul_nonneg (positive d).le (Real.exp_pos _).le,
      mul_nonneg (mul_nonneg (positive d).le (Real.exp_pos _).le) rate.le⟩
  · rw [refE, refLead, rateE, rateLead, scale]
    exact cap (d, e, lead) i u (allFloors u late _) oldCut.le adjacent strict free child

#print axioms initialFamily_cap_transfer_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
