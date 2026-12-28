import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common forward readiness from the working anchors

The clock-free family condition covers the infinite tail. The finite
initial segment uses its actual divergent comparisons, while the anchor
clock is paid by one fixed offset from the working anchors.
Source: 03-separation.tex:91–112,410–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- A permitted finite threshold is ready on every member's full forward
ray after one common offset from its original working anchor. -/
theorem leaf_anchor_forward_ready
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (H : RateThreshold m)
    (expressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) :
    ∃ offset : ℝ, 0 ≤ offset ∧ ∀ q u,
      (S.family.test q).workingAnchor + offset ≤ u → H.Ready (S.family.test q).path u := by
  classical
  let free : RateThreshold m := ⟨H.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfree : free.ClockFree := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hfree_expr : ∀ e ∈ free.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact expressions e (List.mem_filter.mp he).1
  obtain ⟨N, hN⟩ := S.forward free hfree hfree_expr 0 (by linarith [R.backstep_nonnegative])
  have head : ∀ q : Fin N, ∀ᶠ s : ℝ in atTop,
      ∀ u, (S.family.test q.val).workingAnchor + s ≤ u →
        H.Ready (S.family.test q.val).path u := by
    intro q
    have late : ∀ᶠ u in atTop, H.Ready (S.family.test q.val).path u := by
      apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
      intro e he
      obtain ⟨t, ht, hte⟩ := expressions e he
      exact (hte ▸ S.family.comparisons_diverge q.val t ht).eventually
        (eventually_ge_atTop e.2)
    obtain ⟨U, hU⟩ := eventually_atTop.mp late
    exact eventually_atTop.mpr ⟨U - (S.family.test q.val).workingAnchor,
      fun s hs u hu => hU u (by linarith)⟩
  obtain ⟨headOffset, headReady⟩ := eventually_atTop.mp (eventually_all.mpr head)
  obtain ⟨L, hL⟩ := (H.comparisons.finite_toSet.image Prod.snd).bddAbove
  let offset := max headOffset (max 0 L)
  have nonnegative : 0 ≤ offset := (le_max_left 0 L).trans (le_max_right _ _)
  refine ⟨offset, nonnegative, ?_⟩
  intro q u hu
  by_cases hq : q < N
  · exact headReady offset (le_max_left _ _) ⟨q, hq⟩ u hu
  · have hanchor : (S.family.test q).workingAnchor ≤ u := by linarith
    intro e he
    obtain ⟨t, ht, hte⟩ := expressions e he
    rcases S.clock_split t ht with hclockfree | hclock
    · have hcf : e.1.ClockFree := hte ▸ hclockfree
      exact hN q (Nat.le_of_not_gt hq) u (by simpa using hanchor) e
        (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
    · have heclock : e.1 = RateExpression.sinceAnchor := hte.trans hclock
      have heL : e.2 ≤ L := hL ⟨e, he, rfl⟩
      have hLo : L ≤ offset := (le_max_right 0 L).trans (le_max_right _ _)
      rw [heclock]
      change e.2 ≤ u - (S.family.test q).path.anchor
      linarith [(S.family.test q).working_anchor_after_tuning]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
