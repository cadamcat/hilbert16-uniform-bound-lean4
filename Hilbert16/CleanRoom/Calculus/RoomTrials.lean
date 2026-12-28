import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.ProvisionalFamily
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialAdmission
import Hilbert16.CleanRoom.Calculus.TrialProvisional
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The provisional family over the trials of a chart over a sheet room

A core of the graph over a sheet room has the logarithms of the context pulled back along the band sheets, a real room
inside the sheet room, the tag of the graph as real determination and the real backgrounds of the wide frame at the
wide branch. Families whose real inputs lie in its room, with its real backgrounds as references, are families of the
graph over the sheet room; so the provisional family over its trials is served by the graph. The wide chart of the
solved slots is such a core over the whole wide room.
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

/-- The same trials from earlier starts, where the tests are slow and the real inputs lie in the real room of the
chart from those starts on, and the starts lie after the cuts of the members. -/
def FrameTrials.earlier {Tag' : Type} {C : PacketCore Tag' F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (Y : FrameTrials C near order A) (start : ι → ℝ) (early : ∀ i, start i ≤ Y.start i)
    (after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i)
    (slow : Y.tests.SlowAfter start)
    (real : ∀ i (t : ℝ), start i < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ C.realDomain) :
    FrameTrials C near order A where
  tests := Y.tests.withStart start
  box := Y.box
  box_compact := Y.box_compact
  box_near := Y.box_near
  range := Y.range
  sign := Y.sign
  band := Y.band
  point := Y.point
  usable := Y.usable
  upward := Y.upward
  start := start
  start_before i := (early i).trans_lt (Y.start_before i)
  start_after := after
  tests_started _ := le_rfl
  slow := slow
  real_room := real
  background_jets := Y.background_jets

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A core of the graph over a sheet room: the pulled logarithms of the context, a real room inside the sheet room, the
tag of the graph as real determination and the real backgrounds of the wide frame at the wide branch.
Source: `04-calculus.tex:95–127,223–241,675–687,795–811`. -/
structure RoomSlot (σ : G.SheetRoom) (Z : PacketCore G.graph.Lift F n b) : Prop where
  logarithm : ∀ sign band l, LocalLiftedInclusion (Z.logarithm sign band l)
    ((G.graph.atDepth sign band.castSucc).pullback G.graph.erase (S.context.logarithm sign band l))
  room : Z.realDomain ⊆ σ.realDomain
  lift : ∀ x ∈ Z.realDomain, Z.realLift x = ((G.tag, none) : PathLift Tag k)
  background : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
    W.chart.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x))

/-- The wide chart of the solved slots is a core of the graph over the whole wide room. -/
theorem wideChartCore_roomSlot : G.RoomSlot G.wideSheetRoom G.wideChartCore where
  logarithm sign band l := by
    show LocalLiftedInclusion
      ((G.graph.atDepth sign band.castSucc).pullback G.graph.erase (W.chart.logarithm sign band l)) _
    rw [W.logarithm]
    exact Stage.LocalLiftedInclusion.self _
  room _ hy := ⟨hy.1, mem_univ _, hy.2⟩
  lift _ _ := rfl
  background _ _ := rfl

/-- A family whose real inputs lie in the real room of a core over a sheet room, with the real backgrounds of that core
as references, is a family of the graph over the sheet room. Source: `04-calculus.tex:36–57,223–241,795–811`. -/
theorem family_of_room {σ : G.SheetRoom} {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    {R : PacketRequest m n k b} {κ : Type} (B : ControlledPacketTests F b R κ)
    (tuned : ∀ a, TunedFreeRules (B.test a).path)
    (real : ∀ a (t : ℝ), (B.test a).workingAnchor - R.backstep ≤ t →
      packetRealSourcePath (B.test a) t ∈ Z.realDomain ∧
        (B.test a).path.referenceBackground t = Z.realBackgroundFunction (packetRealSourcePath (B.test a) t))
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B R.taylorOrder))
    (powers : ∀ a, (B.test a).geometry.sidePower ≤ G.outer) : G.RoomFamily σ B where
  tuned := tuned
  references a t cut _ := by
    rw [(real a t cut.le).2]
    exact slot.background _ (real a t cut.le).1
  free a t cut := (slot.room (real a t cut).1).2.1
  angular := angular
  taylor := taylor
  powers := powers

/-- The real backgrounds of a chart with slow backgrounds up to one order in a neighbourhood have bounded jets along the
trials of a family in that neighbourhood beyond one common threshold. Source: `04-calculus.tex:46–57,663–694`. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.SlowBackgroundsIn.trialJets {Tag' : Type} {C : PacketCore Tag' F n b}
    {near : Set (ComplexSpace n)} {J : ℕ} (slow : JointGrowth.SlowBackgroundsIn C near J) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), slow.jets ≤ R₁.jetOrder → slow.jets ≤ R₁.taylorOrder →
      (∀ i, TunedFreeRules (A.test i).path) →
      ∀ {near' : Set (ComplexSpace n)} {order : ℕ} (Y : FrameTrials C near' order A), Y.box ⊆ near →
        ∃ (M : ℝ) (H : RateThreshold m), 0 < M ∧ CommonFar A H ∧
          ∀ i (lower t : ℝ), lower < t → Y.start i ≤ lower → H.Ready (A.test i).path t →
            ∀ l a, a ≤ J → |iteratedDeriv a (fun s : ℝ => C.realBackgroundFunction
              (freePathInput (A.test i).path (Y.tests.reference i) s) l) t| ≤ M := by
  intro n₁ b₁ R₁ ι A hj ht tuned near' order Y held
  obtain ⟨M, H, M0, common, bound⟩ := Classical.choose_spec slow A hj ht tuned (Y.tests.restart Y.start Y.tests_started) Y.box
    Y.box_compact held Y.range Y.slow
  refine ⟨M, H, M0, common, fun i lower t past late ready l a small => ?_⟩
  refine bound i lower t past ((Y.start_after i).trans late) late (fun s hs => ?_) ready l a small
  have h := ((C.real_domain_product _).mp (Y.real_room i s (late.trans_lt hs))).2
  simpa only [freePathInput, Fin.append_right] using h

/-- The provisional tests over the trials of a chart in a neighbourhood, after the orders and the backstep of the
family. Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
def TrialProvisionalIn (σ : G.SheetRoom) (Z : PacketCore G.graph.Lift F n b) (R : PacketRequest m n k b) (N : ℕ)
    (e weight₀ least basePower p₂ p₁ : ℝ) (join : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → 2 ≤ R₁.jetOrder → max N 2 ≤ R₁.jetOrder + R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        ∀ {near' : Set (ComplexSpace n)} {order : ℕ} (Y : FrameTrials Z near' order A), Y.box ⊆ near →
          Y.box ⊆ R.ordinary.larger → (∀ i, (A.test i).path.anchor - R.backstep ≤ Y.start i) →
          ∃ (H : RateThreshold m) (c : ContourSettings m) (error : VanishingModulus) (thin M : ℝ),
            CommonFar A H ∧ c.weight = weight₀ ∧ c.power = basePower ∧ c.join = join ∧ c.least = least ∧
            0 < thin ∧ thin ≤ 1 ∧ thin ≤ Y.tests.width / 2 ∧ 0 < M ∧
            ∀ (κ : Type) (index : κ → ι) (time : κ → ℝ), (∀ a, Y.start (index a) < time a) →
              (∀ a, H.Ready (A.test (index a)).path (time a)) →
              ∃ (lower : κ → ℝ) (g : κ → ℝ → Space m) (smooth : ∀ a, ContDiff ℝ ∞ (g a))
                (Pm : ∀ a, ProvisionalMember c R (A.test (index a)).path (A.free_rules (index a))
                  ((Y.tests.reindex index).test R.jetOrder a) (g a) (smooth a) N e M p₂ p₁ thin error (lower a)
                  (time a))
                (B : ControlledPacketTests F b R κ),
                B.test = (fun a => (Pm a).test) ∧ G.RoomFamily σ B ∧
                (∀ a, Y.start (index a) < lower a ∧ lower a < time a) ∧
                (∀ a (t : ℝ), lower a ≤ t → g a t = Z.realBackgroundFunction
                  (freePathInput (A.test (index a)).path (Y.tests.reference (index a)) t)) ∧
                ∀ a (t : ℝ), lower a < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun s => g a s l) t| ≤ M

/-- The provisional tests over the trials of a chart with slow backgrounds up to the order in a neighbourhood.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
theorem exists_roomTrialProvisional_at (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (R : PacketRequest m n k b) {N : ℕ} (one : 1 ≤ N) (deep : R.jetOrder + R.taylorOrder ≤ N) {e : ℝ} (e0 : 0 ≤ e)
    {weight₀ least basePower p₂ p₁ : ℝ} {join : Fin m → ℝ}
    (weightLarge : 2 ≤ weight₀) (requested : R.minimumSideWeight ≤ weight₀)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight₀)
    (baseLower : 2 ≤ basePower) (lower₂ : basePower < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4) (outer : p₁ ≤ G.outer)
    (least0 : 0 < least) (leastSmall : least ≤ 1 / 2)
    (joins : ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1) (ceiling : ∀ j, 4 * join j ≤ R.maximumJoinEpsilon j) 
    {near : Set (ComplexSpace n)} (slowIn : JointGrowth.SlowBackgroundsIn Z near (N + 1)) :
    G.TrialProvisionalIn σ Z R N e weight₀ least basePower p₂ p₁ join near (max slowIn.jets 2) := by
  classical
  intro n₁ b₁ R₁ ι A hj ht second orders tuned near' order Y held box early
  obtain ⟨M, Hs, M0, commonS, slowJets⟩ := slowIn.trialJets A (le_of_max_le_left hj) (le_of_max_le_left ht) tuned Y held
  obtain ⟨Ks, commonK, slack⟩ := commonS.ready_with_left_slack
  obtain ⟨Hp, c, error, thin, commonP, cW, cP, cJ, cL, thin0, thinOne, thinWidth, serve⟩ :=
    controlledFamily_provisionalFamily anchors A R second tuned one orders deep M0 e0 weightLarge requested
      dominance baseLower lower₂ lower₁ top least0 leastSmall joins ceiling Y.tests.width_positive
  refine ⟨⟨Hp.comparisons ++ Ks.comparisons⟩, c, error, thin, M, commonP.append commonK, cW, cP, cJ, cL, thin0,
    thinOne, thinWidth, M0, fun κ index time late ready => ?_⟩
  have both (a : κ) := (RateThreshold.ready_append Hp Ks).mp (ready a)
  -- a start just before each time, beyond which the jets of the real backgrounds are bounded
  have starts (a : κ) := slack (index a) (Y.start (index a)) (time a)
    ((Y.start_after _).trans_lt (late a)) (late a) (both a).2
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
  obtain ⟨Pm, B, tests, angular, taylor⟩ := serve κ index time lower g smooth
    (Y.tests.reindex index) rfl (fun a => (Y.range (index a)).mono_right box)
    (fun a => (Y.tests_started (index a)).trans (afterStart a).le)
    (((Y.slow.reindex index).later fun a => (afterStart a).le).slowAbout _) (fun a => (both a).1) beforePoint
    (fun a => (cutLower a).le) (fun a => (early (index a)).trans (afterStart a).le) jetsG
  have testAt (a : κ) : B.test a = (Pm a).test := congrFun tests a
  have input (a : κ) (t : ℝ) : packetRealSourcePath (Pm a).test t =
      freePathInput (A.test (index a)).path (Y.tests.reference (index a)) t := by
    have ref : ((Pm a).test.ordinary).real_reference = Y.tests.reference (index a) :=
      (Y.tests.reindex index).test_reference R.jetOrder a
    simp only [packetRealSourcePath, freePathInput, ref]
    rfl
  have family : G.RoomFamily σ B := by
    refine G.family_of_room slot B (fun a => ?_) (fun a t cut => ?_) angular taylor (fun a => ?_)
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

/-- The provisional tests over the trials of a chart over a sheet room with slow backgrounds, at the real backgrounds of the
chart along the trials. One threshold and all constants are chosen before the selection.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
theorem exists_roomTrialProvisional (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) (slowZ : SlowBackgrounds Z)
    (R : PacketRequest m n k b) {N : ℕ} (one : 1 ≤ N) (deep : R.jetOrder + R.taylorOrder ≤ N) {e : ℝ} (e0 : 0 ≤ e)
    {weight₀ least basePower p₂ p₁ : ℝ} {join : Fin m → ℝ}
    (weightLarge : 2 ≤ weight₀) (requested : R.minimumSideWeight ≤ weight₀)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight₀)
    (baseLower : 2 ≤ basePower) (lower₂ : basePower < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4) (outer : p₁ ≤ G.outer)
    (least0 : 0 < least) (leastSmall : least ≤ 1 / 2)
    (joins : ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1) (ceiling : ∀ j, 4 * join j ≤ R.maximumJoinEpsilon j) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), RealNeighbourhood Z near ∧
      G.TrialProvisionalIn σ Z R N e weight₀ least basePower p₂ p₁ join near jets := by
  classical
  obtain ⟨near, jets₀, realN, bound⟩ := slowZ (N + 1)
  exact ⟨near, _, realN,
    (G.exists_roomTrialProvisional_at anchors σ slot R one deep e0 weightLarge requested dominance baseLower lower₂ lower₁ top outer least0 leastSmall joins ceiling ⟨jets₀, bound⟩)⟩
end SheetGraph

#print axioms SheetGraph.wideChartCore_roomSlot
#print axioms JointGrowth.SlowBackgroundsIn.trialJets
#print axioms SheetGraph.exists_roomTrialProvisional_at
#print axioms SheetGraph.exists_roomTrialProvisional

end Hilbert16.CleanRoom
