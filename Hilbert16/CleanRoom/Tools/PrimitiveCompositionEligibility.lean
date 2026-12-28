import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Tools.PrimitiveChartComposition
import Hilbert16.CleanRoom.Tools.PrimitiveSaturationComposition
import Hilbert16.FlagSequences.FlagOperations
/-! # Eligible successive insertions on the retained analytic chart

When both insertions have their additional ordinary inputs in the
centered initial block, composition preserves this placement. Old
inserted dependent backgrounds read the corresponding earlier block;
new ones read the latest block. Source: `02-flags.tex:94–130`,
`04-calculus.tex:1121–1137`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
  (S : FlagSaturation A) {B : OrdinaryFlag S.signature S.ordinaryCount}
  (t : ℕ → ℕ) (ht : StrictMono t)
  (scales : ∀ a i, B.sequence.scale a i = S.flag.sequence.scale (t a) i)
  (ordinary : ∀ a i, B.ordinary a i = S.flag.ordinary (t a) i)
  (W : FlagSaturation B) (free : Fin k ↪o Fin S.freeCount) (next : Fin S.freeCount ↪o Fin W.freeCount)
  (first : eligible S free) (second : eligible W next)

private abbrev restoredChart := S.retainingPriorChart t scales ordinary W next second.1
private abbrev composedChart := S.composeAlong t ht scales ordinary (S.retainingPriorChart t scales ordinary W next second.1)
local notation "V" => (restoredChart S t scales ordinary W next second)
local notation "C" => (composedChart S t ht scales ordinary W next second)

include ht ordinary in
private theorem retainedLimit : ∀ i, W.flag.ordinaryLimit (W.retainedOrdinary i) = S.flag.ordinaryLimit i := by
  intro i
  have h := tendsto_pi_nhds.mp W.flag.ordinary_converges (W.retainedOrdinary i)
  have old := (tendsto_pi_nhds.mp S.flag.ordinary_converges i).comp
    (ht.comp W.strictMono).tendsto_atTop
  exact tendsto_nhds_unique h (old.congr (fun a => (W.retained_values a i).trans (ordinary _ i) |>.symm))

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
include first in
/-- The composite numerical saturation with the preceding analytic
chart retained is eligible for a new root test. -/
theorem eligible_retainingPriorChart : eligible C (free.comp next) := by
  have nle : n ≤ S.ordinaryCount := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retainedOrdinary
  have sle : S.ordinaryCount ≤ W.ordinaryCount := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding W.retainedOrdinary
  have gap : W.ordinaryCount - n = (W.ordinaryCount - S.ordinaryCount) + (S.ordinaryCount - n) := by omega
  let π := coordinateSelector (𝕜 := ℝ) W.retainedOrdinary
  have πlim : π W.flag.ordinaryLimit = S.flag.ordinaryLimit := funext (retainedLimit S t ht ordinary W)
  have oldFresh (j : Fin S.scaleCount) (fresh : W.oldNode j ∉ range (C).oldNode) : j ∉ range S.oldNode := by
    rintro ⟨i,rfl⟩
    exact fresh ⟨i,rfl⟩
  have oldDep (j : Fin S.scaleCount) (dep : W.oldNode j ∉ range W.signature.freeNode) : j ∉ range S.signature.freeNode := by
    rintro ⟨i,rfl⟩
    exact dep ⟨next i,(second.1 i).symm⟩
  refine ⟨S.composeAlong_preserves_free t ht scales ordinary V free next first.1 second.1,?_,?_,?_,?_⟩
  · obtain ⟨U,hU,baseU,firstBg⟩ := first.2.1
    obtain ⟨U',hU',baseU',secondBg⟩ := second.2.1
    refine ⟨U' ∩ π ⁻¹' U,hU'.inter (hU.preimage π.continuous),⟨baseU',by change π W.flag.ordinaryLimit ∈ U; rw [πlim]; exact baseU⟩,?_⟩
    intro i fresh dep
    by_cases earlier : i ∈ range W.oldNode
    · obtain ⟨j,rfl⟩ := earlier
      obtain ⟨f,an,eq⟩ := firstBg j (oldFresh j fresh) (oldDep j dep)
      refine ⟨f ∘ π,fun x hx => (an _ hx.2).comp (π.analyticAt x),?_⟩
      intro y hy room
      change y ∈ (V).flag.chart at hy
      change (S.retainingPriorChart t scales ordinary W next second.1).flag.backgroundValue (W.oldNode j) y =
        f (π (fun j => y (Fin.castAdd W.scaleCount j)))
      rw [S.retainingPriorChart_old t scales ordinary W next second.1]
      have pulled : S.priorChartProjection W y ∈ S.flag.chart := hy.2
      have argument : (fun j => (S.priorChartProjection W y) (Fin.castAdd S.scaleCount j)) =
          π (fun j => y (Fin.castAdd W.scaleCount j)) := by
        funext q
        change Fin.append (fun j => y (Fin.castAdd W.scaleCount (W.retainedOrdinary j)))
          (fun j => y (Fin.natAdd W.ordinaryCount (W.oldNode j))) (Fin.castAdd S.scaleCount q) =
          y (Fin.castAdd W.scaleCount (W.retainedOrdinary q))
        exact Fin.append_left _ _ _
      rw [eq _ pulled (argument.symm ▸ room.2),argument]
    · obtain ⟨f,an,eq⟩ := secondBg i earlier dep
      refine ⟨f,fun x hx => an _ hx.1,?_⟩
      intro y hy room
      change y ∈ (V).flag.chart at hy
      change (S.retainingPriorChart t scales ordinary W next second.1).flag.backgroundValue i y =
        f (fun j => y (Fin.castAdd W.scaleCount j))
      rw [S.retainingPriorChart_new t scales ordinary W next second.1 i earlier]
      exact eq _ hy.1 room.1
  · intro j
    change (W.retainedOrdinary (S.retainedOrdinary j)).val = W.ordinaryCount - n + j.val
    rw [second.2.2.1,first.2.2.1,gap]
    omega
  · intro j fresh
    change W.flag.ordinaryLimit j = 0
    by_cases earlier : j ∈ range W.retainedOrdinary
    · obtain ⟨i,rfl⟩ := earlier
      rw [retainedLimit S t ht ordinary W]
      apply first.2.2.2.1
      rintro ⟨q,rfl⟩
      exact fresh ⟨q,rfl⟩
    · exact second.2.2.2.1 j earlier
  · intro i fresh dep
    let L := W.ordinaryCount - n
    let L₁ := S.ordinaryCount - n
    let L₂ := W.ordinaryCount - S.ordinaryCount
    by_cases earlier : i ∈ range W.oldNode
    · obtain ⟨j,rfl⟩ := earlier
      obtain ⟨f,an,eq,_⟩ := first.2.2.2.2 j (oldFresh j fresh) (oldDep j dep)
      let e : Fin L₁ → Fin L := fun j => ⟨L₂+j.val,by have := j.isLt; omega⟩
      let pr := coordinateSelector (𝕜 := ℝ) e
      refine ⟨f ∘ pr,?_,?_,trivial⟩
      · exact (show AnalyticAt ℝ f (pr 0) by rw [map_zero]; exact an).comp (pr.analyticAt 0)
      · have pull : Tendsto π (𝓝 W.flag.ordinaryLimit) (𝓝 S.flag.ordinaryLimit) := πlim ▸ π.continuous.continuousAt
        filter_upwards [pull.eventually eq] with u hu z hz
        change Fin.append u z ∈ (V).flag.chart at hz
        change (S.retainingPriorChart t scales ordinary W next second.1).flag.backgroundValue (W.oldNode j) (Fin.append u z) =
          f (pr (additions (C) u))
        rw [S.retainingPriorChart_old t scales ordinary W next second.1 _ _, FlagSaturation.priorChartProjection,coordinatePullback_append]
        have pulled := hz.2
        change S.priorChartProjection W (Fin.append u z) ∈ S.flag.chart at pulled
        rw [FlagSaturation.priorChartProjection,coordinatePullback_append] at pulled
        have read := hu (z ∘ W.oldNode) pulled
        change S.flag.backgroundValue j (Fin.append (π u) (z ∘ W.oldNode)) = _
        rw [read]
        apply congrArg f
        funext q
        change u (W.retainedOrdinary (Fin.castLE (Nat.sub_le S.ordinaryCount n) q)) = u (Fin.castLE (Nat.sub_le W.ordinaryCount n) (e q))
        congr 1
        apply Fin.ext
        exact second.2.2.1 _
    · obtain ⟨f,an,eq,_⟩ := second.2.2.2.2 i earlier dep
      let e : Fin L₂ → Fin L := Fin.castLE (by omega)
      let pr := coordinateSelector (𝕜 := ℝ) e
      refine ⟨f ∘ pr,?_,?_,trivial⟩
      · exact (show AnalyticAt ℝ f (pr 0) by rw [map_zero]; exact an).comp (pr.analyticAt 0)
      · filter_upwards [eq] with u hu z hz
        change Fin.append u z ∈ (V).flag.chart at hz
        change (S.retainingPriorChart t scales ordinary W next second.1).flag.backgroundValue i (Fin.append u z) =
          f (pr (additions (C) u))
        rw [S.retainingPriorChart_new t scales ordinary W next second.1 i earlier _]
        rw [hu z hz.1]
        rfl

#print axioms eligible_retainingPriorChart

end Hilbert16.CleanRoom.FloorPlan
