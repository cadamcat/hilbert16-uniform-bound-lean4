import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:691–705,724–753`.

If the main charge is absent, or the slope group is empty, the term is identically0. Otherwise W.cone_margin puts the sector in the original pole room, so W.analytic composes with the first projection. The tree weight is analytic on the ordinary room by G.analytic and N.room_inside. Multiply by the slow-exponential power of the other projection.
Constants: joint analyticity only on the open transverse sector times the original damping/ordinary room. -/
theorem mixedSmall_actualTerm_analytic {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (N : MixedSmallNormalCoefficients G lamRoom) (W : MixedSmallRegularComponents S) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ l i,
    AnalyticOnNhd ℂ (mixedSmallActualTerm S ν l i) (mixedSmallActualRoom G lamRoom) := by
  intro ν hν l i
  let U := mixedSmallActualRoom G lamRoom
  have hfst : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.1) U :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × MixedCoefficientPoint S)).analyticOnNhd U
  have hsnd : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.2) U :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × MixedCoefficientPoint S)).analyticOnNhd U
  have hpoint : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.2.2) U := by
    have hsecond : AnalyticOnNhd ℂ
        (fun y : ℂ × MixedCoefficientPoint S => y.2) Set.univ :=
      (ContinuousLinearMap.snd ℂ ℂ (MixedCoefficientPoint S)).analyticOnNhd Set.univ
    simpa only [Function.comp_def] using
      hsecond.comp hsnd (fun _ _ => Set.mem_univ _)
  have hslow : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.2.1) U := by
    have hfirst : AnalyticOnNhd ℂ
        (fun y : ℂ × MixedCoefficientPoint S => y.1) Set.univ :=
      (ContinuousLinearMap.fst ℂ ℂ (MixedCoefficientPoint S)).analyticOnNhd Set.univ
    simpa only [Function.comp_def] using
      hfirst.comp hsnd (fun _ _ => Set.mem_univ _)
  intro w hw
  change w.1 ∈ mixedSmallTransverse ∧
    w.2 ∈ mixedSmallDampingRoom G lamRoom at hw
  rcases hw with ⟨hwcone, hwdamp⟩
  have hwu : w ∈ U := ⟨hwcone, hwdamp⟩
  by_cases hcharge : ν ∈ mixedMainCharges i.2.cost 0
  · by_cases hgroup : (mixedSlopeGroup i.2.cost 0 ν
        (mixedSmallSlopeIndex S ν i.1)).Nonempty
    · have hreg : AnalyticOnNhd ℂ
          (fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
            mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l w.1) U := by
        simpa only [Function.comp_def] using
          (W.analytic ν i.2 (mixedSmallSlopeIndex S ν i.1) l).comp hfst
            (fun z hz => (W.cone_margin ν hν i.2 (mixedSmallSlopeIndex S ν i.1)
              hgroup z.1 hz.1).1)
      have hweight : AnalyticOnNhd ℂ
          (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => i.2.weight w.2.2) U := by
        simpa only [Function.comp_def] using
          (G.analytic i.2).comp hpoint (fun z hz => by
            exact N.room_inside hz.2.2)
      have hterm : AnalyticOnNhd ℂ
          (fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
            (i.2.weight w.2.2 *
              mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l w.1) *
                w.2.1 ^ i.1) U := by
        exact (hweight.mul hreg).mul (hslow.pow i.1)
      change AnalyticAt ℂ
        (fun z : ℂ × (ℂ × MixedCoefficientPoint S) =>
          (if ν ∈ mixedMainCharges i.2.cost 0 then
            i.2.weight z.2.2 *
              mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l z.1
           else 0) * z.2.1 ^ i.1) w
      simp only [if_pos hcharge]
      exact hterm w hwu
    · have hcard : (mixedSlopeGroup i.2.cost 0 ν
          (mixedSmallSlopeIndex S ν i.1)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hgroup)
      have hzero : ∀ z : ℂ,
          mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l z = 0 := by
        intro z
        simp [mixedSmallRegularized, hcard]
      change AnalyticAt ℂ
        (fun z : ℂ × (ℂ × MixedCoefficientPoint S) =>
          (if ν ∈ mixedMainCharges i.2.cost 0 then
            i.2.weight z.2.2 *
              mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l z.1
           else 0) * z.2.1 ^ i.1) w
      simpa only [if_pos hcharge, hzero, mul_zero, zero_mul] using
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ℂ × (ℂ × MixedCoefficientPoint S) => (0 : ℂ)) w)
  · change AnalyticAt ℂ
      (fun z : ℂ × (ℂ × MixedCoefficientPoint S) =>
        (if ν ∈ mixedMainCharges i.2.cost 0 then
          i.2.weight z.2.2 *
            mixedSmallRegularized S ν i.2 (mixedSmallSlopeIndex S ν i.1) l z.1
         else 0) * z.2.1 ^ i.1) w
    simpa only [if_neg hcharge, zero_mul] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ℂ × (ℂ × MixedCoefficientPoint S) => (0 : ℂ)) w)

end Hilbert16.MixedLayers
