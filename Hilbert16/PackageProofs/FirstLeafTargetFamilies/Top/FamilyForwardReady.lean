import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Uniform readiness after the original common starts

The common forward condition handles the eventual tail of a selected
family. Its start floor pays the anchor offset; individual divergence
handles the finite initial segment without an extra uniformity premise.
Source: 03-separation.tex:91–112,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Every allowed threshold becomes ready after one common offset from
these same members' starts, including the finite initial segment. -/
theorem leaf_selected_forward_ready
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (floor : S.StartFloor) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i u, (S.family.test i).geometry.commonStart + s ≤ u →
      H.Ready (S.family.test i).path u := by
  classical
  let Hfree : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfree : Hfree.ClockFree := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hfreeH : ∀ e ∈ Hfree.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact hH e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := S.forward Hfree hfree hfreeH 0 (by linarith [R.backstep_nonnegative])
  obtain ⟨Nfloor, hNfloor⟩ := eventually_atTop.mp floor
  let Nall := max N Nfloor
  have h_each : ∀ i : Fin Nall, ∀ᶠ s : ℝ in atTop,
      ∀ u, (S.family.test i.val).geometry.commonStart + s ≤ u →
        H.Ready (S.family.test i.val).path u := by
    intro i
    have hready : ∀ᶠ u in atTop, H.Ready (S.family.test i.val).path u := by
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := hH e he
      exact (hte ▸ S.family.comparisons_diverge i.val t ht).eventually
        (eventually_ge_atTop e.2)
    obtain ⟨U, hU⟩ := eventually_atTop.mp hready
    exact eventually_atTop.mpr ⟨U - (S.family.test i.val).geometry.commonStart,
      fun s hs u hu => hU u (by linarith)⟩
  obtain ⟨sFin, hFin⟩ := eventually_atTop.mp (eventually_all.mpr h_each)
  obtain ⟨L, hL⟩ := (H.comparisons.finite_toSet.image Prod.snd).bddAbove
  let s : ℝ := max sFin (max 0 (R.backstep + 2 + max L 0))
  have hs0 : 0 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsFin : sFin ≤ s := le_max_left _ _
  have hslarge : R.backstep + 2 + max L 0 ≤ s :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s, hs0, ?_⟩
  intro i u hu
  by_cases hi : i < Nall
  · exact hFin s hsFin ⟨i, hi⟩ u hu
  · have hiN : N ≤ i := (le_max_left N Nfloor).trans (Nat.le_of_not_gt hi)
    have hiFloor : Nfloor ≤ i := (le_max_right N Nfloor).trans (Nat.le_of_not_gt hi)
    have hf := hNfloor i hiFloor
    have hanchor := (S.family.test i).working_anchor_after_tuning
    have huanchor : (S.family.test i).workingAnchor ≤ u := by
      linarith [le_max_right L 0]
    intro e he
    obtain ⟨t, ht, hte⟩ := hH e he
    rcases S.clock_split t ht with hclockfree | hclock
    · have hcf : e.1.ClockFree := hte ▸ hclockfree
      exact hN i hiN u (by simpa using huanchor) e
        (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
    · have heclock : e.1 = RateExpression.sinceAnchor := hte.trans hclock
      have heL : e.2 ≤ L := hL ⟨e, he, rfl⟩
      rw [heclock]
      change e.2 ≤ u - (S.family.test i).path.anchor
      linarith [le_max_left L 0]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
