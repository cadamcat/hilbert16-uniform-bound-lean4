import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffCostLarge
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.FringeCosine
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.RoomSeparation
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Source dominance on chart rooms

At a ready point of the room of band `j` and a cutoff node `r` of the band (`r < j`, dependent, its
row vanishing before `j`), the simple cost `U = |Z_r| = exp (Re f_r)` dominates, with one vanishing
modulus for a controlled family, the logarithmic size and the real part of every current scale of
every band room containing the point: `U / |Z_j| → ∞` and the fringe comparison for the scales of
the earlier band whose room meets the band room.
Source: `06-additive.tex:1458–1495` (Equation additive-source-dominance and its four cases);
`04-calculus.tex:455–489`; `02-flags.tex:581–727`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Source dominance on the chart rooms of a controlled family whose side weights dominate the
coefficient ratios of every dependent row. Source: `06-additive.tex:1458–1495`;
`04-calculus.tex:455–489`; `02-flags.tex:581–727`. -/
theorem chart_sourceDominance {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight) :
    ∃ ψ : VanishingModulus, ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j r : Fin m), r ∈ cutoffNodes F j → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        1 ≤ ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ ∧
        ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
          |(flagScales E ((T.test i).input z) l).re| +
              logPlusNorm (flagScales E ((T.test i).input z) l) ≤
            ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  obtain ⟨H₂, hH₂, hsep⟩ := chart_roomSeparation E T hrooms
  obtain ⟨ψ₃, H₃, hH₃, hcos⟩ := chart_fringeCosine E T hrooms
  obtain ⟨ψ₁, H₁, hH₁, hcost⟩ := chart_cutoffCost_large E T hrooms hside
  obtain ⟨ψ₄, H₄, hH₄, hdom⟩ := chart_sourceDominance_band E T hrooms hside
  let ψ : VanishingModulus :=
    { value := fun u => ψ₁.value u + ψ₃.value u + ψ₄.value u
      nonnegative := fun u => add_nonneg (add_nonneg (ψ₁.nonnegative u) (ψ₃.nonnegative u))
        (ψ₄.nonnegative u)
      tends_zero := by
        simpa using (ψ₁.tends_zero.add ψ₃.tends_zero).add ψ₄.tends_zero }
  refine ⟨ψ, ⟨((H₁.comparisons ++ H₂.comparisons) ++ H₃.comparisons) ++ H₄.comparisons⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hH₁ e he
    · exact hH₂ e he
    · exact hH₃ e he
    · exact hH₄ e he
  intro H hH i sign j r hr z hz hready
  have h1 : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl he)))
  have h2 : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have h3 : ∀ e ∈ H₃.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_append]; exact Or.inl (Or.inr he))
  have h4 : ∀ e ∈ H₄.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (by simp only [List.mem_append]; exact Or.inr he)
  set S := flagScales E ((T.test i).input z) with hS
  have hU0 : 0 ≤ ‖S r‖ := norm_nonneg _
  obtain ⟨hc1, hclog⟩ := hcost H h1 i sign j r hr z hz hready
  have hψ1 : ψ₁.value z.re * ‖S r‖ ≤ ψ.value z.re * ‖S r‖ := by
    apply mul_le_mul_of_nonneg_right _ hU0
    show ψ₁.value z.re ≤ ψ₁.value z.re + ψ₃.value z.re + ψ₄.value z.re
    linarith [ψ₃.nonnegative z.re, ψ₄.nonnegative z.re]
  have hψ4 : ψ₄.value z.re * ‖S r‖ ≤ ψ.value z.re * ‖S r‖ := by
    apply mul_le_mul_of_nonneg_right _ hU0
    show ψ₄.value z.re ≤ ψ₁.value z.re + ψ₃.value z.re + ψ₄.value z.re
    linarith [ψ₁.nonnegative z.re, ψ₃.nonnegative z.re]
  have hrj := (mem_cutoffNodes.mp hr)
  have hj0 : 0 < j.val := by
    have : r.val < j.val := hrj.1
    omega
  refine ⟨hc1.trans hψ1, ?_⟩
  intro sign' j' l hjl hz'
  obtain ⟨hsign, hjj'⟩ := hsep H h2 i sign sign' j j' hj0 z hz hz' hready
  rw [hsign] at hz'
  by_cases hjl' : j ≤ l
  · exact (hdom H h4 i sign j r hr z hz hready l hjl').trans hψ4
  · -- `l = j' = j − 1`
    have hl : l.val + 1 = j.val := by
      have := Fin.le_def.mp hjl
      have := Fin.lt_def.mp (lt_of_not_ge hjl')
      omega
    have hl' : l = j' := by
      apply Fin.ext
      have := Fin.le_def.mp hjl
      omega
    subst hl'
    by_cases hrl : r = l
    · subst hrl
      have hz'' : z ∈ ((T.test i).geometry.room sign ⟨r.val + 1, by omega⟩).domain := by
        have : (⟨r.val + 1, by omega⟩ : Fin m) = j := Fin.ext hl
        rw [this]; exact hz
      have hc3 := hcos H h3 i sign r (by omega) z hz' hz'' hready
      have hψ3 : ψ₃.value z.re * ‖S r‖ ≤ ψ.value z.re * ‖S r‖ - ψ₁.value z.re * ‖S r‖ := by
        have : ψ.value z.re * ‖S r‖ - ψ₁.value z.re * ‖S r‖ =
            (ψ₃.value z.re + ψ₄.value z.re) * ‖S r‖ := by
          show (ψ₁.value z.re + ψ₃.value z.re + ψ₄.value z.re) * ‖S r‖ - _ = _
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith [ψ₄.nonnegative z.re]) hU0
      linarith
    · have hrl' : r < l := by
        have h1' : r.val < j.val := hrj.1
        have h2' : r.val ≠ l.val := fun h => hrl (Fin.ext h)
        exact Fin.lt_def.mpr (by omega)
      have hrl'' : r ∈ cutoffNodes F l := by
        refine mem_cutoffNodes.mpr ⟨hrl', hrj.2.1, fun l' hl' => hrj.2.2 l' ?_⟩
        exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hl'; omega)
      exact (hdom H h4 i sign l r hrl'' z hz' hready l le_rfl).trans hψ4

end Hilbert16.AdditiveA
