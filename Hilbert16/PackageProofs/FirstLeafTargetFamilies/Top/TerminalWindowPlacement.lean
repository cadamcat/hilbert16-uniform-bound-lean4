import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeTestTransport
/-!
# Fixed terminal windows at the original centers

The original target recession pays all shared terminal offsets and an
absolute floor. The comparison columns stay a fixed distance from the
unchanged centers, with forward readiness on the same selected paths.
Source: 03-separation.tex:1128–1166,1335–1392,1410–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- A fixed backward window of centers lying eventually past the shared offset and the window is
eventually beyond the shared offset and absolute floor, without changing the target centers. -/
theorem leaf_window_tail (center start : ℕ → ℝ)
    (center_far : Tendsto center atTop atTop) (offset floor backstep : ℝ)
    (relative : ∀ᶠ q in atTop, start q + offset + backstep < center q) :
    ∃ N : ℕ, Tendsto (fun q => center (q + N)) atTop atTop ∧
      ∀ q, max (start (q + N) + offset) floor < center (q + N) - backstep := by
  have late : ∀ᶠ q in atTop, max (start q + offset) floor < center q - backstep := by
    filter_upwards [relative, center_far.eventually_gt_atTop (floor + backstep)] with q hr hf
    exact max_lt (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp late
  exact ⟨N, center_far.comp (tendsto_add_atTop_nat N),
    fun q => hN (q + N) (Nat.le_add_left N q)⟩

/-- Real points past the common start are in the first pure band. -/
theorem leaf_real_first_interior {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (u : ℝ) (hu : G.commonStart < u) :
    (u : ℂ) ∈ coupledInterior G sign C.firstBand p := by
  have hstart : (G.room sign C.firstBand).start < u := by
    rw [G.common_start]
    exact hu
  have hr := G.root_ray C.firstBand C.firstBand_zero sign u hstart
  have hgood : 0 < (G.room sign C.firstBand).good u -
      (G.room sign C.firstBand).collarWidth u := by
    rcases (G.room sign C.firstBand).collar_small u hstart with ⟨hgood, hwidth⟩
    nlinarith
  refine ⟨hr, ?_, ?_⟩
  · intro h
    rw [C.firstBand_zero] at h
    omega
  · intro _
    simpa [signedHeight] using hgood

/-- One late subfamily supplies the full forward comparison rays, their
readiness, and both domains needed by the original normalization identity. -/
theorem leaf_terminal_window_placement
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (startFloor : S.StartFloor)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : ∀ q, EarlierTerminalZero (parent q) a)
    (I : ∀ q, TerminalIsolation (parent q) a last (earlier q))
    (next : ∀ q, (I q).next = P.selected q)
    (offset floor : ℝ) (hoffset : 0 ≤ offset)
    (left : ∀ q, (I q).left = max ((S.family.test q).workingAnchor + offset) floor)
    (H : RateThreshold m)
    (gate : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) :
    ∃ Λ : ℝ, ∀ center : ℕ → ℝ, Tendsto center atTop atTop →
      (∀ᶠ q in atTop, (S.family.test q).workingAnchor + Λ < center q) →
    ∃ N : ℕ, Tendsto (fun q => center (q + N)) atTop atTop ∧
      ∀ q, (I (q + N)).left < center (q + N) - 3 ∧
        (∀ u, center (q + N) - 3 < u →
          H.Ready (I (q + N)).next.test.path u) ∧
        (∀ sign u, center (q + N) - 3 < u →
          (u : ℂ) ∈ coupledInterior (I (q + N)).next.test.geometry sign C.firstBand p) ∧
        ∀ sign u, center (q + N) - 3 < u →
          (u : ℂ) ∈ terminalCoupledDomain (I (q + N)).narrowing.geometry sign p := by
  obtain ⟨readyOffset, hreadyOffset, ready⟩ := leaf_selected_forward_ready S startFloor H gate
  refine ⟨max offset readyOffset + 3, fun center center_far relative => ?_⟩
  obtain ⟨N, hcenter, placement⟩ := leaf_window_tail center
    (fun q => (S.family.test q).workingAnchor) center_far (max offset readyOffset) floor 3
    (relative.mono fun q h => by linarith)
  have column (q : ℕ) : (S.family.test (q + N)).workingAnchor < center (q + N) - 3 := by
    have h := (le_max_left ((S.family.test (q + N)).workingAnchor + max offset readyOffset) floor).trans_lt
      (placement q)
    linarith [(le_max_left offset readyOffset).trans' hoffset]
  have common (q : ℕ) : (P.selected (q + N)).test.geometry.commonStart <
      (S.family.test (q + N)).workingAnchor := by
    have h := (P.selected (q + N)).test.geometry_backstep
    rw [leaf_test_anchor_of_heq (P.request (q + N)) (P.tests (q + N))] at h
    linarith [(P.selected (q + N)).request.backstep_positive]
  refine ⟨N, hcenter, ?_⟩
  intro q
  have hleft : (I (q + N)).left < center (q + N) - 3 := by
    rw [left]
    exact (max_le_max (add_le_add le_rfl (le_max_left offset readyOffset)) le_rfl).trans_lt (placement q)
  refine ⟨hleft, ?_, ?_, ?_⟩
  · intro u hu
    rw [next, leaf_test_path_of_heq (P.request (q + N)) (P.tests (q + N))]
    apply ready (q + N) u
    have h := (le_max_left ((S.family.test (q + N)).workingAnchor + max offset readyOffset) floor).trans_lt
      (placement q)
    have hs := (S.family.test (q + N)).geometry_backstep
    linarith [R.backstep_positive, le_max_right offset readyOffset]
  · intro sign u hu
    rw [next]
    exact leaf_real_first_interior _ sign u ((common q).trans ((column q).trans hu))
  · intro sign u hu
    exact (I (q + N)).ray_covered sign u (hleft.trans hu)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
