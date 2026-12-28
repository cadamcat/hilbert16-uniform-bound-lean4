import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Eligible backstep windows on the same independent path -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- Actual free and ordinary functions with their finite angular controls
give a test after choosing a buffered working anchor; its rooms are the given rooms cut to begin at
the prescribed backstep before that anchor. The backstep margin is constructed, rather than
assumed. Source: 02-flags.tex:286–291; 03-separation.tex:78–112. -/
def PacketTest.ofBufferedGeometry (P : FreePath F) (O : OrdinaryTest n b R.jetOrder)
    (G : AngularGeometry P) (horder : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (hweight : R.minimumSideWeight ≤ G.sideWeight)
    (hjoin : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (hrange : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ O.domain ∧ O.value z ∈ R.ordinary.larger) : PacketTest F n b R :=
  let M := max P.anchor (max O.start (max P.start G.commonStart))
  have hP : P.anchor ≤ M := le_max_left _ _
  have hO : O.start ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hstart : P.start ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hG : G.commonStart ≤ M + 1 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_add_of_nonneg_right zero_le_one)
  have hB := R.backstep_nonnegative
  { path := P
    ordinary := O
    workingAnchor := M + R.backstep + 1
    working_anchor_after_tuning := by linarith
    geometry := G.restrictStart (M + 1) hG
    geometry_order := by rw [G.restrictStart_jetOrder]; exact horder
    side_weight_guard := by rw [G.restrictStart_sideWeight]; exact hweight
    join_epsilon_guard := by rw [G.restrictStart_epsilon]; exact hjoin
    full_ordinary_range := fun sign j z hz _ =>
      hrange sign j z (G.restrictStart_domain_subset _ hG hz)
    backstep_room := by linarith
    path_backstep := by linarith
    geometry_backstep := by rw [G.restrictStart_commonStart]; ring }

/-- The actual test retains the supplied path and ordinary test, and its rooms are the supplied
rooms from the prescribed backstep before its working anchor on, even though no anchor margin was
an input. -/
theorem buffered_packet_test_nonvacuity (P : FreePath F) (O : OrdinaryTest n b R.jetOrder)
    (G : AngularGeometry P) (horder : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (hweight : R.minimumSideWeight ≤ G.sideWeight)
    (hjoin : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (hrange : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ O.domain ∧ O.value z ∈ R.ordinary.larger) :
    ∃ T : PacketTest F n b R, T.path = P ∧ T.ordinary = O ∧
      ∀ sign j, (T.geometry.room sign j).domain =
        (G.room sign j).domain ∩ {z | T.workingAnchor - R.backstep < z.re} := by
  refine ⟨PacketTest.ofBufferedGeometry P O G horder hweight hjoin hrange, rfl, rfl, ?_⟩
  intro sign j
  have h := G.restrictStart_domain
    (max P.anchor (max O.start (max P.start G.commonStart)) + 1)
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_add_of_nonneg_right zero_le_one)) sign j
  have hcut : max P.anchor (max O.start (max P.start G.commonStart)) + R.backstep + 1 -
      R.backstep = max P.anchor (max O.start (max P.start G.commonStart)) + 1 := by ring
  change _ = _ ∩ {z : ℂ | max P.anchor (max O.start (max P.start G.commonStart)) + R.backstep + 1 -
      R.backstep < z.re}
  rw [hcut]
  exact h

/-- A backstep window has its rooms begin before the working anchor and a spare ready interval
before its left endpoint. This is an anchor condition, separate from
pointwise readiness. Source: 03-separation.tex:91–112,321–433,1378–1392. -/
def PacketTest.BackstepEligible (T : PacketTest F n b R) (H : RateThreshold m) : Prop :=
  T.geometry.commonStart < T.workingAnchor ∧
    ∀ u, T.workingAnchor - R.backstep - 1 ≤ u → H.Ready T.path u

/-- Finitely many divergent actual comparisons are ready on a whole ray. -/
theorem RateThreshold.eventually_ready {P : FreePath F} (H : RateThreshold m)
    (hdiv : ∀ e ∈ H.comparisons, Tendsto (e.1.eval P) atTop atTop) :
    ∀ᶠ u in atTop, H.Ready P u := by
  apply (eventually_all_finite (List.finite_toSet H.comparisons)).mpr
  intro e he
  exact (hdiv e he).eventually (eventually_ge_atTop e.2)

/-- The exact eligibility condition is satisfiable at arbitrarily late
anchors of the same actual test, without any proxy-existence premise. -/
theorem PacketTest.cofinal_backstep_eligible (T : PacketTest F n b R)
    (H : RateThreshold m)
    (hdiv : ∀ e ∈ H.comparisons, Tendsto (e.1.eval T.path) atTop atTop) (a : ℝ) :
    ∃ a' : ℝ, ∃ ha : T.workingAnchor ≤ a', a ≤ a' ∧
      (T.reanchor a' ha).BackstepEligible H := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (H.eventually_ready hdiv)
  let a' := max a (max T.workingAnchor
    (max (T.geometry.commonStart + R.backstep + 1) (U + R.backstep + 1)))
  have ha : a ≤ a' := le_max_left _ _
  have hold : T.workingAnchor ≤ a' := (le_max_left _ _).trans (le_max_right _ _)
  have hg : T.geometry.commonStart + R.backstep + 1 ≤ a' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfar : U + R.backstep + 1 ≤ a' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a', hold, ha, (T.reanchor a' hold).commonStart_lt_workingAnchor, ?_⟩
  · intro u hu
    exact hU u (by change a' - R.backstep - 1 ≤ u at hu; linarith)

/-- Allowed thresholds use the actual diverging comparison functions of
the controlled family. Their eligible anchors are therefore cofinal. -/
theorem ControlledPacketTests.cofinal_backstep_eligible {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m)
    (hallowed : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (i : ι) (a : ℝ) :
    ∃ a' : ℝ, ∃ ha : (A.test i).workingAnchor ≤ a', a ≤ a' ∧
      ((A.test i).reanchor a' ha).BackstepEligible H := by
  apply PacketTest.cofinal_backstep_eligible
  intro e he
  obtain ⟨t, ht, hexpr⟩ := hallowed e he
  rw [hexpr]
  exact A.comparisons_diverge i t ht

/-- The coupled domain admits every real point after its actual common
start, at every coupling depth. -/
theorem real_mem_coupled_domain {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (p : Fin m) (u : ℝ) (hu : G.commonStart < u) :
    (u : ℂ) ∈ coupledDomain G sign p := by
  let root : Fin m := ⟨0, by have h := p.isLt; omega⟩
  have hstart : (G.room sign root).start < u := by rw [G.common_start]; exact hu
  have hr := G.root_ray root rfl sign u hstart
  have hgood := (G.room sign root).collar_small u hstart
  have hwidth := (G.room sign root).collar_positive u hstart
  have hordered := (G.room sign root).ordered u hstart
  have hside := (G.room sign root).side_positive u hstart
  have hrootle : root ≤ p := by change 0 ≤ p.val; omega
  refine ⟨root, hrootle, hr, ?_⟩
  by_cases h : root < p
  · simp only [if_pos h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith
  · have heq : root = p := le_antisymm hrootle (le_of_not_gt h)
    have hpositive : (0 : ℝ) < (G.room sign root).side u := by
      linarith [hordered.2.1, hgood.1]
    have hpSide : (0 : ℝ) < (G.room sign p).side u := by simpa only [heq] using hpositive
    simpa only [if_neg h, signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using hpSide

/-- On any actual narrowing, both eligibility and the entire advertised
backstep cover can be realized by moving only the working anchor. This
checks the coverage clause without assuming holomorphic proxies.
Source: 03-separation.tex:91–112,321–433. -/
theorem narrowed_forward_window_nonvacuity {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m)
    (hallowed : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (i : ι) (p : Fin m) (N : AngularNarrowing (A.test i).geometry p) (a : ℝ) :
    ∃ a' : ℝ, ∃ ha : (A.test i).workingAnchor ≤ a', a ≤ a' ∧
      ((A.test i).reanchor a' ha).BackstepEligible H ∧
      ∀ u, a' - R.backstep ≤ u → ∀ sign,
        (u : ℂ) ∈ coupledDomain N.geometry sign p := by
  obtain ⟨a', ha, hlower, heligible⟩ := A.cofinal_backstep_eligible H hallowed i
    (max a (N.geometry.commonStart + R.backstep + 1))
  refine ⟨a', ha, (le_max_left _ _).trans hlower, heligible, ?_⟩
  intro u hu sign
  apply real_mem_coupled_domain
  have h := (le_max_right a (N.geometry.commonStart + R.backstep + 1)).trans hlower
  linarith

#print axioms PacketTest.cofinal_backstep_eligible
#print axioms ControlledPacketTests.cofinal_backstep_eligible
#print axioms narrowed_forward_window_nonvacuity
#print axioms PacketTest.ofBufferedGeometry
#print axioms buffered_packet_test_nonvacuity

end Hilbert16.Blueprint
