import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.ProvisionalFamily
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialAdmission
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The provisional family over the trials of a pulled chart

Over the trials of a chart pulled back along the graph of the recorded sheets, with slow backgrounds, the real
backgrounds of the chart along the trials, extended smoothly before a start chosen just before each point, give a
provisional family. It is served by the graph. All constants and one threshold are chosen before the selection of
the trials.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The provisional tests over the trials of a pulled chart with slow backgrounds, at the real backgrounds of the
chart along the trials. One threshold and all constants are chosen before the selection.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
theorem exists_trialProvisional (anchors : PacketRegimeWitness C₀)
    {Qz : RealPacketField Tag F (n + q) (Fin.append b u)} {Z : PacketCore G.graph.Lift F n b}
    (slot : Stage.PulledSlot G.graph Qz Z) (slowZ : SlowBackgrounds Z)
    (R : PacketRequest m n k b) {N : ℕ} (one : 1 ≤ N) (deep : R.jetOrder + R.taylorOrder ≤ N) {e : ℝ} (e0 : 0 ≤ e)
    {weight₀ least basePower p₂ p₁ : ℝ} {join : Fin m → ℝ}
    (weightLarge : 2 ≤ weight₀) (requested : R.minimumSideWeight ≤ weight₀)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight₀)
    (baseLower : 2 ≤ basePower) (lower₂ : basePower < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4) (outer : p₁ ≤ G.outer)
    (least0 : 0 < least) (leastSmall : least ≤ 1 / 2)
    (joins : ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1) (ceiling : ∀ j, 4 * join j ≤ R.maximumJoinEpsilon j) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), RealNeighbourhood Z near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → 2 ≤ R₁.jetOrder → max N 2 ≤ R₁.jetOrder + R₁.taylorOrder →
        R₁.backstep < R.backstep → (∀ i, TunedFreeRules (A.test i).path) →
        ∀ {near' : Set (ComplexSpace n)} {order : ℕ} (Y : FrameTrials Z near' order A), Y.box ⊆ near →
          Y.box ⊆ R.ordinary.larger →
          ∃ (H : RateThreshold m) (c : ContourSettings m) (error : VanishingModulus) (thin M : ℝ),
            CommonFar A H ∧ c.weight = weight₀ ∧ c.power = basePower ∧ c.join = join ∧ c.least = least ∧
            0 < thin ∧ thin ≤ 1 ∧ thin ≤ Y.tests.width / 2 ∧ 0 < M ∧
            ∀ (κ : Type) (index : κ → ι), (∀ a, H.Ready (A.test (index a)).path (Y.point (index a)).re) →
              ∃ (lower : κ → ℝ) (g : κ → ℝ → Space m) (smooth : ∀ a, ContDiff ℝ ∞ (g a))
                (Pm : ∀ a, ProvisionalMember c R (A.test (index a)).path (A.free_rules (index a))
                  ((Y.tests.reindex index).test R.jetOrder a) (g a) (smooth a) N e M p₂ p₁ thin error (lower a)
                  (Y.point (index a)).re)
                (B : ControlledPacketTests F b R κ),
                B.test = (fun a => (Pm a).test) ∧ G.Family B ∧
                (∀ a, Y.start (index a) < lower a ∧ lower a < (Y.point (index a)).re) ∧
                (∀ a (t : ℝ), lower a ≤ t → g a t = Z.realBackgroundFunction
                  (freePathInput (A.test (index a)).path (Y.tests.reference (index a)) t)) ∧
                ∀ a (t : ℝ), lower a < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun s => g a s l) t| ≤ M := by
  classical
  obtain ⟨near, jets₀, realN, jetsBound⟩ := slowZ.trialJets (N + 1)
  refine ⟨near, max jets₀ 2, realN, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht second orders shorter tuned near' order Y held box
  obtain ⟨M, Hs, M0, commonS, slowJets⟩ := jetsBound A (le_of_max_le_left hj) (le_of_max_le_left ht) tuned Y held
  obtain ⟨Ks, commonK, slack⟩ := commonS.ready_with_left_slack
  obtain ⟨Hp, c, error, thin, commonP, cW, cP, cJ, cL, thin0, thinOne, thinWidth, serve⟩ :=
    controlledFamily_provisionalFamily anchors A R second tuned one orders deep M0 e0 weightLarge requested
      dominance baseLower lower₂ lower₁ top least0 leastSmall joins ceiling Y.tests.width_positive
  refine ⟨⟨Hp.comparisons ++ Ks.comparisons⟩, c, error, thin, M, commonP.append commonK, cW, cP, cJ, cL, thin0,
    thinOne, thinWidth, M0, fun κ index ready => ?_⟩
  have both (a : κ) := (RateThreshold.ready_append Hp Ks).mp (ready a)
  -- a start just before each point, beyond which the jets of the real backgrounds are bounded
  have starts (a : κ) := slack (index a) (Y.start (index a)) (Y.point (index a)).re
    ((Y.start_after _).trans_lt (Y.start_before _)) (Y.start_before _) (both a).2
  choose lower cutLower afterStart beforePoint readyBeyond using starts
  -- the real backgrounds along the trials, extended smoothly before the start
  let f (a : κ) : ℝ → Space m := fun t =>
    Z.realBackgroundFunction (freePathInput (A.test (index a)).path (Y.tests.reference (index a)) t)
  have fSmooth (a : κ) : ContDiffOn ℝ ∞ (f a) (Ioi (Y.start (index a))) := by
    intro t ht
    refine ContDiffAt.contDiffWithinAt ?_
    have past : (A.test (index a)).workingAnchor - R₁.backstep < t := (Y.start_after _).trans_lt ht
    have mem := Y.real_room (index a) t ht
    rw [contDiffAt_infty]
    intro r
    have inner := freePathInput_contDiffAt (A.test (index a)) ⟨0, (A.test (index a)).path.smallestNode.pos⟩ rfl past
      (Y.tests.reference_contDiffAt (index a) r t)
    exact ((Z.realBackground_analytic _ mem).contDiffAt).comp t inner
  have extension (a : κ) := exists_smooth_extension (fSmooth a) (afterStart a)
  choose g smooth agree using extension
  have jetsG (a : κ) (t : ℝ) (past : lower a < t) (l : Fin m) (r : ℕ) (small : r ≤ N + 1) :
      |iteratedDeriv r (fun s => g a s l) t| ≤ M := by
    have germ : (fun s => g a s l) =ᶠ[𝓝 t] fun s => f a s l := by
      filter_upwards [eventually_gt_nhds past] with s hs
      rw [agree a s hs.le]
    rw [germ.iteratedDeriv_eq r]
    exact slowJets (index a) (lower a) t past (afterStart a).le (readyBeyond a t past.le) l r small
  obtain ⟨Pm, B, tests, angular, taylor⟩ := serve κ index (fun a => (Y.point (index a)).re) lower g smooth
    (Y.tests.reindex index) rfl (fun a => (Y.range (index a)).mono_right box)
    (fun a => (Y.tests_started (index a)).trans (afterStart a).le)
    (((Y.slow.reindex index).later fun a => (afterStart a).le).slowAbout _) (fun a => (both a).1) beforePoint
    (fun a => (cutLower a).le)
    (fun a => by have := (A.test (index a)).working_anchor_after_tuning; have := cutLower a; linarith) jetsG
  have testAt (a : κ) : B.test a = (Pm a).test := congrFun tests a
  have input (a : κ) (t : ℝ) : packetRealSourcePath (Pm a).test t =
      freePathInput (A.test (index a)).path (Y.tests.reference (index a)) t := by
    have ref : ((Pm a).test.ordinary).real_reference = Y.tests.reference (index a) :=
      (Y.tests.reindex index).test_reference R.jetOrder a
    simp only [packetRealSourcePath, freePathInput, ref]
    rfl
  have family : G.Family B := by
    refine G.family_of_pulled slot B (fun a => ?_) (fun a t cut => ?_) angular taylor (fun a => ?_)
    · rw [testAt]
      exact curvePath_tuned (tuned (index a))
    · rw [testAt] at cut ⊢
      have late : lower a < t := by
        have h : (Pm a).wide.commonStart + R.backstep - R.backstep ≤ t := cut
        rw [add_sub_cancel_right] at h
        exact ((Pm a).lower_lt.trans (Pm a).start_lt).trans_le h
      rw [input]
      refine ⟨Y.real_room (index a) t ((afterStart a).trans late), ?_⟩
      change g a t = _
      exact agree a t late.le
    · rw [testAt]
      change (Pm a).cut.sidePower ≤ G.outer
      rw [(Pm a).cut_power]
      exact outer
  exact ⟨lower, g, smooth, Pm, B, tests, family, fun a => ⟨afterStart a, beforePoint a⟩, fun a t ht => agree a t ht,
    jetsG⟩

end SheetGraph

end Hilbert16.CleanRoom
