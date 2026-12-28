import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinatePaths
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalRecords
/-!
# Fixed backsteps at the original probe anchors

The common start bound is relative to the original path anchor. A lead
tending to infinity therefore places every fixed later start allowance
before a column at a fixed distance from the original target anchor.
Source: 03-separation.tex:1128–1166,1335–1374,1410–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A receding lead pays one fixed start allowance and absolute floor,
while the comparison column remains a prescribed distance from the target. -/
theorem probe_fixed_backstep_windows
    (anchor lead start : ℕ → ℝ) (allowance common offset floor backstep : ℝ)
    (anchor_far : Tendsto anchor atTop atTop) (lead_far : Tendsto lead atTop atTop)
    (starts : ∀ q, start q ≤ max (anchor q + allowance) common) :
    ∃ N : ℕ,
      Tendsto (fun q => anchor (q + N) + lead (q + N)) atTop atTop ∧
      ∀ q, max (start (q + N) + offset) floor <
        anchor (q + N) + lead (q + N) - backstep := by
  have target_far : Tendsto (fun q => anchor q + lead q) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ anchor_far
    filter_upwards [lead_far.eventually (eventually_ge_atTop 0)] with q hq
    linarith
  have columns : ∀ᶠ q in atTop,
      max (start q + offset) floor < anchor q + lead q - backstep := by
    filter_upwards
      [lead_far.eventually (eventually_gt_atTop (allowance + offset + backstep)),
        target_far.eventually (eventually_gt_atTop (max (common + offset) floor + backstep))]
      with q hlead htarget
    apply max_lt
    · have hs : start q < anchor q + lead q - backstep - offset :=
        (starts q).trans_lt (max_lt (by linarith)
          (by linarith [le_max_left (common + offset) floor]))
      linarith
    · linarith [le_max_right (common + offset) floor]
  obtain ⟨N, hN⟩ := eventually_atTop.mp columns
  exact ⟨N, target_far.comp (tendsto_add_atTop_nat N),
    fun q => hN (q + N) (Nat.le_add_left N q)⟩

/-- Both bounds in the original uniform family controls collapse to a
common start measured from the unchanged path anchor. -/
theorem probe_selected_start_from_path_anchor
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (offset : ℝ)
    (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∀ q, (S.family.test q).geometry.commonStart ≤
      max ((S.family.test q).path.anchor + (offset - R.backstep)) S.controls.start := by
  intro q
  have hstart : (S.family.test q).geometry.commonStart ≤
      max ((S.family.test q).workingAnchor - R.backstep) S.controls.start :=
    (S.controls.start_bound q).trans (max_le
      (max_le (S.controls.path_bound q) (le_max_left _ _)) (le_max_right _ _))
  exact hstart.trans (max_le_max (by linarith [anchor q]) le_rfl)

/-- The original targets, without reanchoring, have a single tail on
which every common terminal allowance fits before the chosen left column. -/
theorem probe_selected_window_placement
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (anchor : ℕ → ℝ) (anchor_far : Tendsto anchor atTop atTop)
    (path_anchor : ∀ q, (S.family.test q).path.anchor = anchor q)
    (anchorOffset : ℝ)
    (working_anchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + anchorOffset)
    (lead : ℕ → ℝ) (lead_far : Tendsto lead atTop atTop)
    (offset floor backstep : ℝ) :
    ∃ N : ℕ,
      Tendsto (fun q => anchor (q + N) + lead (q + N)) atTop atTop ∧
      ∀ q, max ((S.family.test (q + N)).geometry.commonStart + offset) floor <
        anchor (q + N) + lead (q + N) - backstep := by
  apply probe_fixed_backstep_windows anchor lead
    (fun q => (S.family.test q).geometry.commonStart)
    (anchorOffset - R.backstep) S.controls.start offset floor backstep anchor_far lead_far
  intro q
  simpa only [path_anchor q] using probe_selected_start_from_path_anchor S anchorOffset working_anchor q

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
